// SkateItMod v2
// Simulates a complete phone toss (pop -> free-fall with spin/flip -> catch jolt -> rest)
// by feeding consistent fake data to the CoreMotion calls Skate-It! actually uses:
//   CMDeviceMotion: rotationRate, userAcceleration, gravity, attitude(quaternion)
#import <UIKit/UIKit.h>
#import <CoreMotion/CoreMotion.h>
#import <QuartzCore/QuartzCore.h>
#import <objc/runtime.h>
#import <string.h>
#import <math.h>

#pragma mark - tiny 3D math
typedef struct { double m[3][3]; } M3;
typedef struct { double x, y, z; } V3;
static M3 M3Id(void) { M3 r = {{{1,0,0},{0,1,0},{0,0,1}}}; return r; }
static M3 M3Mul(M3 a, M3 b) { M3 r; for (int i=0;i<3;i++) for (int j=0;j<3;j++) { r.m[i][j]=0; for (int k=0;k<3;k++) r.m[i][j]+=a.m[i][k]*b.m[k][j]; } return r; }
static M3 M3T(M3 a) { M3 r; for (int i=0;i<3;i++) for (int j=0;j<3;j++) r.m[i][j]=a.m[j][i]; return r; }
static V3 M3V(M3 a, V3 v) { V3 r = { a.m[0][0]*v.x+a.m[0][1]*v.y+a.m[0][2]*v.z, a.m[1][0]*v.x+a.m[1][1]*v.y+a.m[1][2]*v.z, a.m[2][0]*v.x+a.m[2][1]*v.y+a.m[2][2]*v.z }; return r; }
static M3 RotX(double a) { double c=cos(a), s=sin(a); M3 r = {{{1,0,0},{0,c,-s},{0,s,c}}}; return r; }
static M3 RotY(double a) { double c=cos(a), s=sin(a); M3 r = {{{c,0,s},{0,1,0},{-s,0,c}}}; return r; }
static M3 RotZ(double a) { double c=cos(a), s=sin(a); M3 r = {{{c,-s,0},{s,c,0},{0,0,1}}}; return r; }

static M3 M3FromQ(CMQuaternion q) {
  double x=q.x,y=q.y,z=q.z,w=q.w, n=sqrt(x*x+y*y+z*z+w*w);
  if (n < 1e-9) return M3Id();
  x/=n; y/=n; z/=n; w/=n;
  M3 r = {{{1-2*(y*y+z*z), 2*(x*y-z*w),   2*(x*z+y*w)},
           {2*(x*y+z*w),   1-2*(x*x+z*z), 2*(y*z-x*w)},
           {2*(x*z-y*w),   2*(y*z+x*w),   1-2*(x*x+y*y)}}};
  return r;
}
static CMQuaternion QFromM3(M3 R) {
  CMQuaternion q; double t = R.m[0][0]+R.m[1][1]+R.m[2][2];
  if (t > 0) { double s = sqrt(t+1.0)*2; q.w=0.25*s; q.x=(R.m[2][1]-R.m[1][2])/s; q.y=(R.m[0][2]-R.m[2][0])/s; q.z=(R.m[1][0]-R.m[0][1])/s; }
  else if (R.m[0][0]>R.m[1][1] && R.m[0][0]>R.m[2][2]) { double s = sqrt(1.0+R.m[0][0]-R.m[1][1]-R.m[2][2])*2; q.w=(R.m[2][1]-R.m[1][2])/s; q.x=0.25*s; q.y=(R.m[0][1]+R.m[1][0])/s; q.z=(R.m[0][2]+R.m[2][0])/s; }
  else if (R.m[1][1]>R.m[2][2]) { double s = sqrt(1.0+R.m[1][1]-R.m[0][0]-R.m[2][2])*2; q.w=(R.m[0][2]-R.m[2][0])/s; q.x=(R.m[0][1]+R.m[1][0])/s; q.y=0.25*s; q.z=(R.m[1][2]+R.m[2][1])/s; }
  else { double s = sqrt(1.0+R.m[2][2]-R.m[0][0]-R.m[1][1])*2; q.w=(R.m[1][0]-R.m[0][1])/s; q.x=(R.m[0][2]+R.m[2][0])/s; q.y=(R.m[1][2]+R.m[2][1])/s; q.z=0.25*s; }
  return q;
}

#pragma mark - toss simulation
// Axes: x = pitch (impossible / dolphin), y = flip axis (long axis), z = vertical spin.
static const double kPop = 0.10, kCatch = 0.09, kRest = 0.30;
static int    gFlips = 0;          // + kickflip, - heelflip (logical)
static int    gSpinHalf = 0;       // half-turns; + backside, - frontside
static int    gPitch = 0;          // + impossible-style, - dolphin-style (turns)
static BOOL   gLate = NO;
static int    gSketch = 0;         // 0 clean .. 10 barely landed
static BOOL   gMirror = NO, gFlipMirror = NO, gPitchMirror = NO;  // direction fixes
static BOOL   gKickLeft = YES, gBSLeft = YES;                     // slider sides
static double gMaxRate = 35.0, gAirScale = 1.0;

static BOOL   gRunning = NO;
static double gT0 = 0, gAir = 0, gPeak = 0;
static int    gRunFlips = 0, gRunSpinHalf = 0, gRunPitch = 0; static BOOL gRunLate = NO;
static double gRunSketch = 0, gSignF = 1, gSignS = 1, gTiltX = 0, gTiltY = 0;
static M3     gR0; static BOOL gHaveBase = NO;
static int    gReads[10];
enum { R_DMROT, R_DMUSER, R_DMGRAV, R_QUAT, R_MAT, R_EULER, R_GYRO, R_ACC, R_COUNT };

typedef struct { BOOL on; M3 R; V3 w; V3 user; V3 grav; } Frame;

static double Noise(double t, double k) {
  return 0.5*sin(t*37.1 + k*1.7) + 0.3*sin(t*61.3 + k*4.2) + 0.2*sin(t*97.7 + k*2.9);
}
static double Rnd(void) { return ((double)arc4random_uniform(2001) / 1000.0) - 1.0; } // -1..1

static void StartTrick(void) {
  gRunFlips = gFlipMirror ? -gFlips : gFlips;
  gRunSpinHalf = gMirror ? -gSpinHalf : gSpinHalf;
  gRunPitch = gPitchMirror ? -gPitch : gPitch;
  gRunLate = gLate;
  gRunSketch = gSketch / 10.0;
  gSignF = Rnd() >= 0 ? 1 : -1; gSignS = Rnd() >= 0 ? 1 : -1;
  gTiltX = Rnd(); if (fabs(gTiltX) < 0.4) gTiltX = gTiltX < 0 ? -0.4 : 0.4;
  gTiltY = Rnd();
  double flipWin = gRunLate ? 0.45 : 0.90, spinWin = 0.90;
  double air = 0.60 * gAirScale;
  double needFlip = fabs((double)gRunFlips) * 2*M_PI / (gMaxRate * flipWin);
  double needSpin = fabs((double)gRunSpinHalf) * M_PI / (gMaxRate * spinWin);
  double needPitch = fabs((double)gRunPitch) * 2*M_PI / (gMaxRate * flipWin);
  air = fmax(air, fmax(needFlip, fmax(needSpin, needPitch)));
  gAir = air;
  gPeak = fmax(fmax(fabs((double)gRunFlips), fabs((double)gRunPitch))*2*M_PI/(flipWin*air), fabs((double)gRunSpinHalf)*M_PI/(spinWin*air));
  if (!gHaveBase) gR0 = M3Id();
  gT0 = CACurrentMediaTime();
  gRunning = YES;
}

static Frame Sample(void) {
  Frame f; memset(&f, 0, sizeof f);
  if (!gRunning) return f;
  double t = CACurrentMediaTime() - gT0;
  double total = kPop + gAir + kCatch + kRest;
  if (t >= total) { gRunning = NO; return f; }
  f.on = YES;
  double s = gRunSketch;
  double flipTurns = gRunFlips, spinTurns = gRunSpinHalf / 2.0, pitchTurns = gRunPitch;
  double flipA = gRunLate ? 0.50 : 0.05, flipB = 0.95, spinA = 0.05, spinB = 0.95;
  double u = (t - kPop) / gAir;
  double userZ = 0, userX = 0, userY = 0;
  double landT = kPop + gAir + kCatch;
  double rest = t - landT;                      // time since catch ended
  if (t < kPop) { userZ = -(gAir / (2*kPop)) * (1 + 0.15*s*Noise(t,3)); u = 0; }
  else if (t < kPop + gAir) { userZ = 1.0 + 0.08*s*Noise(t,5); }
  else if (t < landT) { userZ = -(gAir / (2*kCatch)) * (1 + 0.5*s); u = 1; }
  else { u = 1; userZ = (rest < 0.07) ? (gAir / (2*kCatch)) * 0.35 * s : 0; }
  if (t >= kPop + gAir) {                        // catch + rest shake
    double decay = exp(-10.0 * fmax(t - (kPop + gAir), 0));
    userX = 0.45*s*decay*Noise(t,7); userY = 0.45*s*decay*Noise(t,8); userZ += 0.25*s*decay*Noise(t,9);
  }
  double cu = fmin(fmax(u, 0), 1);
  double fp = fmin(fmax((cu - flipA)/(flipB - flipA), 0), 1);
  double sp = fmin(fmax((cu - spinA)/(spinB - spinA), 0), 1);
  double deg = M_PI / 180.0;
  double ph = flipTurns * 2*M_PI * fp + (flipTurns != 0 ? gSignF * s * 10*deg * fp : 0);
  double th = spinTurns * 2*M_PI * sp + (spinTurns != 0 ? gSignS * s * 14*deg * sp : 0);
  double ps = pitchTurns * 2*M_PI * fp;
  double thd = 0, phd = 0, psd = 0;
  if (u > 0 && u < 1) {
    if (cu > flipA && cu < flipB) { phd = flipTurns * 2*M_PI / ((flipB-flipA)*gAir); psd = pitchTurns * 2*M_PI / ((flipB-flipA)*gAir); }
    if (cu > spinA && cu < spinB) thd = spinTurns * 2*M_PI / ((spinB-spinA)*gAir);
  }
  double ramp = fmin(fmax((cu - 0.85)/0.15, 0), 1);   // landing tilt grows into the catch
  double tx = gTiltX * s * 20*deg * ramp, ty = gTiltY * s * 12*deg * ramp;
  M3 T = M3Mul(RotX(tx), RotY(ty));
  M3 Rxy = M3Mul(M3Mul(RotY(ph), RotX(ps)), T);
  M3 R = M3Mul(M3Mul(RotZ(th), gR0), Rxy);
  M3 Rt = M3T(R);
  V3 w1 = M3V(Rt, (V3){0,0,thd});
  V3 w2a = M3V(RotX(-ps), (V3){0, phd, 0});
  V3 w2b = M3V(M3T(T), (V3){w2a.x + psd, w2a.y, w2a.z});
  f.w = (V3){w1.x+w2b.x, w1.y+w2b.y, w1.z+w2b.z};
  if (u > 0 && u < 1) { double wob = 3.0*s; f.w.x += wob*Noise(t,11); f.w.y += wob*Noise(t,12); f.w.z += wob*Noise(t,13); }
  else if (rest > 0) { double d = exp(-12.0*rest); double wob = 2.0*s*d; f.w.x += wob*Noise(t,14); f.w.y += wob*Noise(t,15); f.w.z += wob*Noise(t,16); }
  f.R = R;
  f.user = M3V(Rt, (V3){userX, userY, userZ});
  f.grav = M3V(Rt, (V3){0,0,-1});
  return f;
}

#pragma mark - hooks
static void Hook(Class c, SEL s, id block) {
  Method m = class_getInstanceMethod(c, s);
  if (m) method_setImplementation(m, imp_implementationWithBlock(block));
}
#define ORIG(c, s, T) T (*orig)(id, SEL) = (T (*)(id, SEL))method_getImplementation(class_getInstanceMethod(c, s))

static void InstallHooks(void) {
  Class DM = CMDeviceMotion.class, AT = CMAttitude.class, GY = CMGyroData.class, AC = CMAccelerometerData.class;
  if (class_getInstanceMethod(DM, @selector(rotationRate))) {
    ORIG(DM, @selector(rotationRate), CMRotationRate);
    Hook(DM, @selector(rotationRate), ^CMRotationRate(id s) { gReads[R_DMROT]++; Frame f = Sample();
      if (f.on) { CMRotationRate r = {f.w.x, f.w.y, f.w.z}; return r; } return orig(s, @selector(rotationRate)); });
  }
  if (class_getInstanceMethod(DM, @selector(userAcceleration))) {
    ORIG(DM, @selector(userAcceleration), CMAcceleration);
    Hook(DM, @selector(userAcceleration), ^CMAcceleration(id s) { gReads[R_DMUSER]++; Frame f = Sample();
      if (f.on) { CMAcceleration a = {f.user.x, f.user.y, f.user.z}; return a; } return orig(s, @selector(userAcceleration)); });
  }
  if (class_getInstanceMethod(DM, @selector(gravity))) {
    ORIG(DM, @selector(gravity), CMAcceleration);
    Hook(DM, @selector(gravity), ^CMAcceleration(id s) { gReads[R_DMGRAV]++; Frame f = Sample();
      if (f.on) { CMAcceleration a = {f.grav.x, f.grav.y, f.grav.z}; return a; } return orig(s, @selector(gravity)); });
  }
  if (class_getInstanceMethod(AT, @selector(quaternion))) {
    ORIG(AT, @selector(quaternion), CMQuaternion);
    Hook(AT, @selector(quaternion), ^CMQuaternion(id s) { gReads[R_QUAT]++; Frame f = Sample();
      if (f.on) return QFromM3(f.R);
      CMQuaternion q = orig(s, @selector(quaternion)); gR0 = M3FromQ(q); gHaveBase = YES; return q; });
  }
  if (class_getInstanceMethod(AT, @selector(rotationMatrix))) {
    ORIG(AT, @selector(rotationMatrix), CMRotationMatrix);
    Hook(AT, @selector(rotationMatrix), ^CMRotationMatrix(id s) { gReads[R_MAT]++; Frame f = Sample();
      if (f.on) { CMRotationMatrix r = {f.R.m[0][0],f.R.m[0][1],f.R.m[0][2],f.R.m[1][0],f.R.m[1][1],f.R.m[1][2],f.R.m[2][0],f.R.m[2][1],f.R.m[2][2]}; return r; }
      return orig(s, @selector(rotationMatrix)); });
  }
  SEL eul[3] = { @selector(roll), @selector(pitch), @selector(yaw) };   // count only (diagnostics)
  for (int i = 0; i < 3; i++) {
    SEL sel = eul[i]; Method m = class_getInstanceMethod(AT, sel); if (!m) continue;
    double (*o)(id, SEL) = (double (*)(id, SEL))method_getImplementation(m);
    method_setImplementation(m, imp_implementationWithBlock(^double(id s) { gReads[R_EULER]++; return o(s, sel); }));
  }
  if (class_getInstanceMethod(GY, @selector(rotationRate))) {
    ORIG(GY, @selector(rotationRate), CMRotationRate);
    Hook(GY, @selector(rotationRate), ^CMRotationRate(id s) { gReads[R_GYRO]++; Frame f = Sample();
      if (f.on) { CMRotationRate r = {f.w.x, f.w.y, f.w.z}; return r; } return orig(s, @selector(rotationRate)); });
  }
  if (class_getInstanceMethod(AC, @selector(acceleration))) {
    ORIG(AC, @selector(acceleration), CMAcceleration);
    Hook(AC, @selector(acceleration), ^CMAcceleration(id s) { gReads[R_ACC]++; Frame f = Sample();
      if (f.on) { CMAcceleration a = {f.grav.x+f.user.x, f.grav.y+f.user.y, f.grav.z+f.user.z}; return a; }
      return orig(s, @selector(acceleration)); });
  }
}

#pragma mark - menu
typedef struct { const char *n; int cat; int f; int s; int p; BOOL l; } TrickDef; // flips(+kick), spin half-turns(+BS), pitch(+impossible,-dolphin), late
static const TrickDef kTricks[] = {
  // 0 Flips
  {"Kickflip",0,1,0,0,0}, {"Heelflip",0,-1,0,0,0}, {"Double Kickflip",0,2,0,0,0}, {"Double Heelflip",0,-2,0,0,0},
  {"Triple Kickflip",0,3,0,0,0}, {"Triple Heelflip",0,-3,0,0,0}, {"4x Kickflip",0,4,0,0,0}, {"4x Heelflip",0,-4,0,0,0},
  {"5x Kickflip",0,5,0,0,0}, {"5x Heelflip",0,-5,0,0,0},
  // 1 Shuvits & Varials
  {"Shuvit (BS)",1,0,1,0,0}, {"FS Shuvit",1,0,-1,0,0}, {"Varial Kickflip",1,1,1,0,0}, {"Hardflip",1,1,-1,0,0},
  {"Varial Heelflip",1,-1,-1,0,0}, {"Inward Heelflip",1,-1,1,0,0}, {"Double Varial Kickflip",1,2,1,0,0},
  {"Double Varial Heelflip",1,-2,-1,0,0}, {"Double Hardflip",1,2,-1,0,0}, {"Double Inward Heelflip",1,-2,1,0,0},
  // 2 Impossibles
  {"Impossible",2,0,0,1,0}, {"Double Impossible",2,0,0,2,0}, {"Impossible Kickflip",2,1,0,1,0},
  {"Impossible Heelflip",2,-1,0,1,0}, {"Impossible + BS Shuvit",2,0,1,1,0}, {"Impossible + FS Shuvit",2,0,-1,1,0},
  {"Impossible + 360 BS",2,0,2,1,0}, {"Impossible + 360 FS",2,0,-2,1,0},
  // 3 Dolphins & Dragons
  {"Dolphin Flip",3,0,0,-1,0}, {"Dolphin Heelflip",3,-1,0,-1,0}, {"Dolphin Kickflip",3,1,0,-1,0}, {"Double Dolphin Flip",3,0,0,-2,0},
  {"Dragon Flip (360 BS)",3,0,2,-1,0}, {"Dragon Flip (360 FS)",3,0,-2,-1,0},
  {"Dragon Heelflip (360 BS)",3,-1,2,-1,0}, {"Dragon Heelflip (360 FS)",3,-1,-2,-1,0},
  {"Dragon Kickflip (360 BS)",3,1,2,-1,0}, {"Dragon Kickflip (360 FS)",3,1,-2,-1,0},
  {"720 Dragon Flip",3,0,4,-1,0}, {"Late Dragon Flip (360 BS)",3,0,2,-1,1},
  // 4 360s & Big Spins
  {"360 Flip (Tre)",4,1,2,0,0}, {"Laser Flip",4,-1,-2,0,0}, {"360 Shuvit BS",4,0,2,0,0}, {"360 Shuvit FS",4,0,-2,0,0},
  {"360 Heelflip BS",4,-1,2,0,0}, {"360 Kickflip FS",4,1,-2,0,0}, {"540 Shuvit BS",4,0,3,0,0}, {"540 Shuvit FS",4,0,-3,0,0},
  {"720 Shuvit",4,0,4,0,0}, {"720 Kickflip",4,1,4,0,0}, {"720 Heelflip",4,-1,4,0,0}, {"900 Shuvit",4,0,5,0,0},
  {"1080 Shuvit",4,0,6,0,0}, {"1080 Kickflip",4,1,6,0,0}, {"1080 + 5x Flip",4,5,6,0,0},
  // 5 Late flips
  {"Late Kickflip",5,1,0,0,1}, {"Late Heelflip",5,-1,0,0,1}, {"Late Double Kickflip",5,2,0,0,1}, {"Late Triple Kickflip",5,3,0,0,1},
  {"Late 5x Flip",5,5,0,0,1}, {"360 Late Flip",5,1,2,0,1}, {"360 Late Heelflip",5,-1,2,0,1}, {"Late Hardflip",5,1,-1,0,1},
  {"Late Impossible",5,0,0,1,1}, {"720 Late Flip",5,1,4,0,1},
};
static const int kTrickCount = sizeof(kTricks)/sizeof(kTricks[0]);
static NSString *const kCats[] = {@"Flips", @"Shuvits & Varials", @"Impossibles", @"Dolphins & Dragons", @"360s & Big Spins", @"Late Flips"};
static const int kCatCount = 6;

static NSString *FlipText(void) { return gFlips == 0 ? @"none" : (gFlips > 0 ? [NSString stringWithFormat:@"Kickflip x%d", gFlips] : [NSString stringWithFormat:@"Heelflip x%d", -gFlips]); }
static NSString *SpinText(void) { return gSpinHalf == 0 ? @"none" : [NSString stringWithFormat:@"%@ %d°", gSpinHalf > 0 ? @"Backside" : @"Frontside", abs(gSpinHalf)*180]; }
static NSString *PitchText(void) {
  switch (gPitch) { case 1: return @"Impossible"; case 2: return @"Double Impossible"; case -1: return @"Dolphin"; case -2: return @"Double Dolphin"; default: return @"none"; }
}
static NSString *SketchText(void) {
  if (gSketch == 0) return @"0 - perfect, super clean";
  if (gSketch <= 3) return [NSString stringWithFormat:@"%d - pretty clean", gSketch];
  if (gSketch <= 6) return [NSString stringWithFormat:@"%d - a bit sketchy", gSketch];
  if (gSketch <= 9) return [NSString stringWithFormat:@"%d - very sketchy", gSketch];
  return @"10 - barely got it off";
}

static UIWindow *FrontWindow(void) {
  for (UIScene *sc in UIApplication.sharedApplication.connectedScenes) {
    if (![sc isKindOfClass:UIWindowScene.class]) continue;
    for (UIWindow *w in ((UIWindowScene *)sc).windows) if (w.isKeyWindow) return w;
    UIWindow *f = ((UIWindowScene *)sc).windows.firstObject; if (f) return f;
  }
  return nil;
}

static UILabel *Lbl(CGRect fr, NSString *t, CGFloat sz, BOOL bold, UIColor *c, NSTextAlignment al) {
  UILabel *l = [[UILabel alloc] initWithFrame:fr]; l.text = t; l.textColor = c; l.textAlignment = al;
  l.font = bold ? [UIFont boldSystemFontOfSize:sz] : [UIFont systemFontOfSize:sz]; l.adjustsFontSizeToFitWidth = YES; l.minimumScaleFactor = 0.7;
  return l;
}
static UIButton *Btn(CGRect fr, NSString *t, UIColor *bg, UIColor *fg, id target, SEL a) {
  UIButton *b = [UIButton buttonWithType:UIButtonTypeSystem]; b.frame = fr; b.backgroundColor = bg;
  [b setTitle:t forState:UIControlStateNormal]; [b setTitleColor:fg forState:UIControlStateNormal];
  b.titleLabel.font = [UIFont boldSystemFontOfSize:15]; b.layer.cornerRadius = 10;
  [b addTarget:target action:a forControlEvents:UIControlEventTouchUpInside]; return b;
}
static UISlider *Sld(CGRect fr, float mn, float mx, id target, SEL a) {
  UISlider *s = [[UISlider alloc] initWithFrame:fr]; s.minimumValue = mn; s.maximumValue = mx; s.continuous = YES;
  s.thumbTintColor = UIColor.greenColor;
  s.minimumTrackTintColor = [UIColor colorWithWhite:0.35 alpha:1]; s.maximumTrackTintColor = [UIColor colorWithWhite:0.35 alpha:1];
  [s addTarget:target action:a forControlEvents:UIControlEventValueChanged]; return s;
}

@interface SIMTickView : UIView
@property (nonatomic) int count;
@property (nonatomic) BOOL centerMark;
@end
@implementation SIMTickView
- (instancetype)initWithFrame:(CGRect)f { self = [super initWithFrame:f]; self.backgroundColor = UIColor.clearColor; self.userInteractionEnabled = NO; return self; }
- (void)drawRect:(CGRect)r {
  CGContextRef c = UIGraphicsGetCurrentContext();
  [[UIColor colorWithWhite:1 alpha:0.55] setStroke]; CGContextSetLineWidth(c, 1.5);
  CGFloat inset = 15, w = self.bounds.size.width - 2*inset;
  for (int i = 0; i <= self.count; i++) {
    CGFloat x = inset + w * i / self.count; CGFloat h = (self.centerMark && i == self.count/2) ? 13 : 7;
    CGContextMoveToPoint(c, x, 0); CGContextAddLineToPoint(c, x, h);
  }
  CGContextStrokePath(c);
}
@end

@interface SIMMenu : NSObject
+ (void)install; + (void)togglePanel; + (void)showPanel; + (void)hidePanel; + (void)fire; + (void)presets; + (void)settings;
@end

@interface SIMPanel : UIView
@property (nonatomic, strong) UILabel *flipL, *spinL, *sketchL, *flipCapL, *flipCapR, *spinCapL, *spinCapR;
@property (nonatomic, strong) UISlider *flipS, *spinS, *sketchS;
@property (nonatomic, strong) UIButton *pitchB;
@property (nonatomic, strong) UISwitch *lateSw;
- (instancetype)initWithWidth:(CGFloat)w;
- (void)sync;
@end

@implementation SIMPanel
- (instancetype)initWithWidth:(CGFloat)W {
  self = [super initWithFrame:CGRectMake(0, 0, W, 560)];
  self.backgroundColor = [UIColor colorWithWhite:0.07 alpha:0.97];
  self.layer.cornerRadius = 16; self.layer.borderWidth = 1; self.layer.borderColor = UIColor.greenColor.CGColor;
  CGFloat m = 16, cw = W - 2*m;
  UIColor *white = UIColor.whiteColor, *grey = [UIColor colorWithWhite:0.7 alpha:1], *green = UIColor.greenColor;
  [self addSubview:Lbl(CGRectMake(m, 10, cw - 40, 26), @"Skate-It Mod v3", 18, YES, white, NSTextAlignmentLeft)];
  [self addSubview:Btn(CGRectMake(W - 46, 8, 34, 30), @"X", UIColor.clearColor, green, SIMMenu.class, @selector(hidePanel))];

  // Flips
  self.flipL = Lbl(CGRectMake(m, 44, cw, 22), @"", 15, YES, green, NSTextAlignmentLeft); [self addSubview:self.flipL];
  self.flipS = Sld(CGRectMake(m, 68, cw, 30), -5, 5, self, @selector(flipChanged:)); [self addSubview:self.flipS];
  SIMTickView *t1 = [[SIMTickView alloc] initWithFrame:CGRectMake(m, 98, cw, 14)]; t1.count = 10; t1.centerMark = YES; [self addSubview:t1];
  self.flipCapL = Lbl(CGRectMake(m, 112, cw/2, 16), @"", 11, NO, grey, NSTextAlignmentLeft); [self addSubview:self.flipCapL];
  self.flipCapR = Lbl(CGRectMake(m + cw/2, 112, cw/2, 16), @"", 11, NO, grey, NSTextAlignmentRight); [self addSubview:self.flipCapR];

  // Spin
  self.spinL = Lbl(CGRectMake(m, 140, cw, 22), @"", 15, YES, green, NSTextAlignmentLeft); [self addSubview:self.spinL];
  self.spinS = Sld(CGRectMake(m, 164, cw, 30), -6, 6, self, @selector(spinChanged:)); [self addSubview:self.spinS];
  SIMTickView *t2 = [[SIMTickView alloc] initWithFrame:CGRectMake(m, 194, cw, 14)]; t2.count = 12; t2.centerMark = YES; [self addSubview:t2];
  self.spinCapL = Lbl(CGRectMake(m, 208, cw/2, 16), @"", 11, NO, grey, NSTextAlignmentLeft); [self addSubview:self.spinCapL];
  self.spinCapR = Lbl(CGRectMake(m + cw/2, 208, cw/2, 16), @"", 11, NO, grey, NSTextAlignmentRight); [self addSubview:self.spinCapR];

  // Sketchiness
  self.sketchL = Lbl(CGRectMake(m, 236, cw, 22), @"", 15, YES, green, NSTextAlignmentLeft); [self addSubview:self.sketchL];
  self.sketchS = Sld(CGRectMake(m, 260, cw, 30), 0, 10, self, @selector(sketchChanged:)); [self addSubview:self.sketchS];
  SIMTickView *t3 = [[SIMTickView alloc] initWithFrame:CGRectMake(m, 290, cw, 14)]; t3.count = 10; t3.centerMark = NO; [self addSubview:t3];
  [self addSubview:Lbl(CGRectMake(m, 304, cw/2, 16), @"0 CLEAN", 11, NO, grey, NSTextAlignmentLeft)];
  [self addSubview:Lbl(CGRectMake(m + cw/2, 304, cw/2, 16), @"SKETCHY 10", 11, NO, grey, NSTextAlignmentRight)];

  // Late toggle + pitch
  [self addSubview:Lbl(CGRectMake(m, 334, cw - 70, 30), @"Late flip", 16, YES, white, NSTextAlignmentLeft)];
  self.lateSw = [[UISwitch alloc] initWithFrame:CGRectMake(W - m - 51, 334, 51, 31)];
  self.lateSw.onTintColor = green; [self.lateSw addTarget:self action:@selector(lateChanged:) forControlEvents:UIControlEventValueChanged];
  [self addSubview:self.lateSw];
  self.pitchB = Btn(CGRectMake(m, 376, cw, 34), @"", [UIColor colorWithWhite:0.2 alpha:1], white, self, @selector(pitchTap)); [self addSubview:self.pitchB];

  // Buttons
  [self addSubview:Btn(CGRectMake(m, 424, cw, 46), @"GO  (starts in 1 sec)", green, UIColor.blackColor, self, @selector(goTap))];
  [self addSubview:Btn(CGRectMake(m, 482, cw, 40), @"Presets  (tons of tricks)", [UIColor colorWithWhite:0.22 alpha:1], white, self, @selector(presetsTap))];
  [self addSubview:Btn(CGRectMake(m, 528, cw, 24), @"Settings / fix wrong direction", UIColor.clearColor, grey, self, @selector(settingsTap))];
  [self sync];
  return self;
}
- (void)sync {
  self.flipS.value = gKickLeft ? -gFlips : gFlips;
  self.spinS.value = gBSLeft ? -gSpinHalf : gSpinHalf;
  self.sketchS.value = gSketch; self.lateSw.on = gLate;
  self.flipL.text = [NSString stringWithFormat:@"Flips: %@", FlipText()];
  self.spinL.text = [NSString stringWithFormat:@"Spin: %@", SpinText()];
  self.sketchL.text = [NSString stringWithFormat:@"Sketchiness: %@", SketchText()];
  self.flipCapL.text = gKickLeft ? @"< KICKFLIP" : @"< HEELFLIP";
  self.flipCapR.text = gKickLeft ? @"HEELFLIP >" : @"KICKFLIP >";
  self.spinCapL.text = gBSLeft ? @"< BACKSIDE" : @"< FRONTSIDE";
  self.spinCapR.text = gBSLeft ? @"FRONTSIDE >" : @"BACKSIDE >";
  [self.pitchB setTitle:[NSString stringWithFormat:@"Pitch move: %@  (tap to change)", PitchText()] forState:UIControlStateNormal];
}
- (void)flipChanged:(UISlider *)s { int v = (int)lroundf(s.value); s.value = v; gFlips = gKickLeft ? -v : v; [self sync]; }
- (void)spinChanged:(UISlider *)s { int v = (int)lroundf(s.value); s.value = v; gSpinHalf = gBSLeft ? -v : v; [self sync]; }
- (void)sketchChanged:(UISlider *)s { int v = (int)lroundf(s.value); s.value = v; gSketch = v; [self sync]; }
- (void)lateChanged:(UISwitch *)s { gLate = s.on; }
- (void)pitchTap { int o[] = {0,1,-1,2,-2}; int n = 0; for (int i = 0; i < 5; i++) if (o[i] == gPitch) n = (i+1) % 5; gPitch = o[n]; [self sync]; }
- (void)goTap { [SIMMenu fire]; }
- (void)presetsTap { [SIMMenu presets]; }
- (void)settingsTap { [SIMMenu settings]; }
@end

static SIMPanel *gPanel = nil;
static UIButton *gModBtn = nil;

@implementation SIMMenu
+ (void)install {
  dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 3 * NSEC_PER_SEC), dispatch_get_main_queue(), ^{
    UIWindow *w = FrontWindow();
    if (!w) { [self install]; return; }
    UIButton *b = [UIButton buttonWithType:UIButtonTypeSystem];
    b.frame = CGRectMake(16, 90, 70, 32);
    b.backgroundColor = [UIColor colorWithWhite:0 alpha:0.75];
    [b setTitle:@"MOD" forState:UIControlStateNormal];
    [b setTitleColor:UIColor.greenColor forState:UIControlStateNormal];
    b.layer.cornerRadius = 9; b.layer.borderWidth = 1; b.layer.borderColor = UIColor.greenColor.CGColor;
    [b addTarget:self action:@selector(togglePanel) forControlEvents:UIControlEventTouchUpInside];
    [b addGestureRecognizer:[[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(drag:)]];
    [w addSubview:b]; gModBtn = b;
  });
}
+ (void)drag:(UIPanGestureRecognizer *)g {
  UIView *v = g.view; CGPoint t = [g translationInView:v.superview];
  v.center = CGPointMake(v.center.x + t.x, v.center.y + t.y); [g setTranslation:CGPointZero inView:v.superview];
}
+ (void)togglePanel { if (gPanel.superview) [self hidePanel]; else [self showPanel]; }
+ (void)showPanel {
  [gPanel removeFromSuperview];
  UIWindow *w = FrontWindow(); if (!w) return;
  CGFloat W = MIN(330, w.bounds.size.width - 24);
  gPanel = [[SIMPanel alloc] initWithWidth:W];
  CGFloat avail = w.bounds.size.height - 110, h = gPanel.bounds.size.height;
  if (h > avail) { CGFloat k = avail / h; gPanel.transform = CGAffineTransformMakeScale(k, k); }
  gPanel.center = CGPointMake(w.bounds.size.width / 2, 60 + MIN(h, avail) / 2 + 10);
  [w addSubview:gPanel]; if (gModBtn) [w bringSubviewToFront:gModBtn];
}
+ (void)hidePanel { [gPanel removeFromSuperview]; gPanel = nil; }
+ (void)fire {
  [self hidePanel];
  dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(1.0 * NSEC_PER_SEC)), dispatch_get_main_queue(), ^{ StartTrick(); });
}
+ (UIViewController *)topVC { UIViewController *vc = FrontWindow().rootViewController; while (vc.presentedViewController) vc = vc.presentedViewController; return vc; }
+ (void)present:(UIAlertController *)a {
  UIView *srcV = gModBtn ? (UIView *)gModBtn : (UIView *)FrontWindow();
  a.popoverPresentationController.sourceView = srcV; a.popoverPresentationController.sourceRect = srcV.bounds;
  [[self topVC] presentViewController:a animated:YES completion:nil];
}

+ (void)presets {
  [self hidePanel];
  UIAlertController *a = [UIAlertController alertControllerWithTitle:@"Presets" message:@"Pick a category. A preset fills in the sliders, then you can still change sketchiness and hit GO." preferredStyle:UIAlertControllerStyleActionSheet];
  for (int c = 0; c < kCatCount; c++) {
    [a addAction:[UIAlertAction actionWithTitle:kCats[c] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { [self category:c]; }]];
  }
  [a addAction:[UIAlertAction actionWithTitle:@"Back" style:UIAlertActionStyleCancel handler:^(UIAlertAction *x) { [self showPanel]; }]];
  [self present:a];
}
+ (void)category:(int)c {
  UIAlertController *a = [UIAlertController alertControllerWithTitle:kCats[c] message:@"Tap a trick to load it." preferredStyle:UIAlertControllerStyleActionSheet];
  for (int i = 0; i < kTrickCount; i++) {
    if (kTricks[i].cat != c) continue;
    const TrickDef *t = &kTricks[i];
    [a addAction:[UIAlertAction actionWithTitle:@(t->n) style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) {
      gFlips = t->f; gSpinHalf = t->s; gPitch = t->p; gLate = t->l; [self showPanel]; }]];
  }
  [a addAction:[UIAlertAction actionWithTitle:@"Back" style:UIAlertActionStyleCancel handler:^(UIAlertAction *x) { [self presets]; }]];
  [self present:a];
}

+ (void)settings {
  [self hidePanel];
  NSString *msg = [NSString stringWithFormat:
    @"Game shows the WRONG trick name?\n• Hardflip came out as Varial Kickflip (or shuvits reversed) → swap spin\n• Kickflip came out as Heelflip → swap flip\n• Impossible/Dolphin goes the wrong way → swap pitch\n\nSensor reads: rot %d user %d grav %d quat %d | last air %.2fs peak %.1f rad/s",
    gReads[R_DMROT], gReads[R_DMUSER], gReads[R_DMGRAV], gReads[R_QUAT], gAir, gPeak];
  UIAlertController *a = [UIAlertController alertControllerWithTitle:@"Settings" message:msg preferredStyle:UIAlertControllerStyleActionSheet];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Swap spin direction: %@", gMirror ? @"ON" : @"OFF"] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { gMirror = !gMirror; [self settings]; }]];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Swap flip direction: %@", gFlipMirror ? @"ON" : @"OFF"] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { gFlipMirror = !gFlipMirror; [self settings]; }]];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Swap pitch direction: %@", gPitchMirror ? @"ON" : @"OFF"] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { gPitchMirror = !gPitchMirror; [self settings]; }]];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Flip slider: kickflip on the %@ (tap to swap)", gKickLeft ? @"LEFT" : @"RIGHT"] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { gKickLeft = !gKickLeft; [self settings]; }]];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Spin slider: backside on the %@ (tap to swap)", gBSLeft ? @"LEFT" : @"RIGHT"] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { gBSLeft = !gBSLeft; [self settings]; }]];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Air time: x%.2f (tap to change)", gAirScale] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) {
    double o[] = {0.8,1.0,1.25,1.5,2.0}; int n = 0; for (int i=0;i<5;i++) if (fabs(o[i]-gAirScale)<0.01) n = (i+1)%5; gAirScale = o[n]; [self settings]; }]];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Max spin rate: %.0f rad/s (tap to change)", gMaxRate] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) {
    double o[] = {20,28,35,45}; int n = 0; for (int i=0;i<4;i++) if (fabs(o[i]-gMaxRate)<0.01) n = (i+1)%4; gMaxRate = o[n]; [self settings]; }]];
  [a addAction:[UIAlertAction actionWithTitle:@"Back" style:UIAlertActionStyleCancel handler:^(UIAlertAction *x) { [self showPanel]; }]];
  [self present:a];
}
@end

__attribute__((constructor)) static void SkateItModInit(void) {
  gR0 = M3Id();
  InstallHooks();
  [SIMMenu install];
}
