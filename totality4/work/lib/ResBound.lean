/-
  lib/ResBound.lean — T46 shared library (G2121, for agent2 G289f-4h-8, third step of the 4-descent): a common divisor of
  the values of two binary quadratic forms at coprime (s, r) divides their resultant.

  g₁ = as² + bsr + cr²,  g₂ = ds² + esr + fr²,
  Res = c²d² − bcde + b²df + ace² − 2acdf − abef + a²f²  (the 4×4 Sylvester determinant)
    res_s        (λ₀s + λ₁r)g₁ + (λ₂s + λ₃r)g₂ = Res·s³
    res_r        (μ₀s + μ₁r)g₁ + (μ₂s + μ₃r)g₂ = Res·r³          (λ, μ cofactors of the Sylvester matrix)
    pow5_split   (us + vr)⁵ = s³·P + r³·Q
    res_dvd      us + vr = 1, g₁ = m·k₁, g₂ = m·k₂  ⇒  Res = m·t           (gcd(g₁, g₂) ∣ Res)
  With LibSqDistrib.sq_distrib this bounds the 4-coverings D_e (e ∣ d₃·Res).  Lean 4 core only (lib_int), no axioms.
-/
import lib.IntRing

namespace LibResBound

def g (a b c s r : Int) : Int := a * s * s + b * s * r + c * r * r

def Res (a b c d e f : Int) : Int :=
  c * c * d * d - b * c * d * e + b * b * d * f + a * c * e * e - 2 * a * c * d * f - a * b * e * f + a * a * f * f

def lA (a b c d e f s r : Int) : Int := (c * e * e - c * d * f - b * e * f + a * f * f) * s + (c * e * f - b * f * f) * r
def lB (a b c d e f s r : Int) : Int := (c * c * d - b * c * e + b * b * f - a * c * f) * s + (b * c * f - c * c * e) * r
def mA (a b c d e f s r : Int) : Int := (a * d * e - b * d * d) * s + (c * d * d - b * d * e + a * e * e - a * d * f) * r
def mB (a b c d e f s r : Int) : Int := (a * b * d - a * a * e) * s + (b * b * d - a * c * d - a * b * e + a * a * f) * r

theorem res_s (a b c d e f s r : Int) :
    lA a b c d e f s r * g a b c s r + lB a b c d e f s r * g d e f s r = Res a b c d e f * (s * s * s) := by
  unfold lA lB g Res; lib_int

theorem res_r (a b c d e f s r : Int) :
    mA a b c d e f s r * g a b c s r + mB a b c d e f s r * g d e f s r = Res a b c d e f * (r * r * r) := by
  unfold mA mB g Res; lib_int

def P5 (s r u v : Int) : Int := u * u * u * (u * u * s * s + 5 * u * v * s * r + 10 * v * v * r * r)
def Q5 (s r u v : Int) : Int := v * v * v * (10 * u * u * s * s + 5 * u * v * s * r + v * v * r * r)

theorem pow5_split (s r u v : Int) :
    (s * s * s) * P5 s r u v + (r * r * r) * Q5 s r u v
      = (u * s + v * r) * (u * s + v * r) * (u * s + v * r) * (u * s + v * r) * (u * s + v * r) := by
  unfold P5 Q5; lib_int

/-- **gcd(g₁(s, r), g₂(s, r)) divides the resultant** when (s, r) is primitive (us + vr = 1). -/
theorem res_dvd (a b c d e f s r u v m k1 k2 : Int) (huv : u * s + v * r = 1)
    (h1 : g a b c s r = m * k1) (h2 : g d e f s r = m * k2) :
    ∃ t, Res a b c d e f = m * t := by
  refine ⟨(lA a b c d e f s r * k1 + lB a b c d e f s r * k2) * P5 s r u v
      + (mA a b c d e f s r * k1 + mB a b c d e f s r * k2) * Q5 s r u v, ?_⟩
  have e1 : m * ((lA a b c d e f s r * k1 + lB a b c d e f s r * k2) * P5 s r u v
      + (mA a b c d e f s r * k1 + mB a b c d e f s r * k2) * Q5 s r u v)
      = (lA a b c d e f s r * (m * k1) + lB a b c d e f s r * (m * k2)) * P5 s r u v
        + (mA a b c d e f s r * (m * k1) + mB a b c d e f s r * (m * k2)) * Q5 s r u v := by
    generalize lA a b c d e f s r = A1; generalize lB a b c d e f s r = B1
    generalize mA a b c d e f s r = A2; generalize mB a b c d e f s r = B2
    generalize P5 s r u v = P; generalize Q5 s r u v = Q
    lib_int
  rw [e1, ← h1, ← h2, res_s, res_r]
  have e2 : Res a b c d e f * (s * s * s) * P5 s r u v + Res a b c d e f * (r * r * r) * Q5 s r u v
      = Res a b c d e f * ((s * s * s) * P5 s r u v + (r * r * r) * Q5 s r u v) := by
    generalize Res a b c d e f = D; generalize P5 s r u v = P; generalize Q5 s r u v = Q; lib_int
  rw [e2, pow5_split, huv]
  generalize Res a b c d e f = D; lib_int

end LibResBound

#print axioms LibResBound.res_s
#print axioms LibResBound.res_r
#print axioms LibResBound.pow5_split
#print axioms LibResBound.res_dvd
