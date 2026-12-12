/-
  lib/CurveNorm.lean — T46 shared library (G911–G914): norm of functions on a curve and the "zeros only at the twist points" criterion.

  Curve y² + s·y = f (general Weierstrass: s = a₁x + a₃, f = x³ + a₂x² + a₄x + a₆), function a + b·y on the curve.
    curve_norm      (a + by)(a − by − sb) = a² − s·a·b − f·b²          (norm N = product with the conjugate)
    norm_zero_of    a + by = 0 ⇒ N = 0
    prodX_zero_mem  in an integral domain, Π_{r∈rs}(x − r) = 0 ⇒ x is an element of rs
    nonvan          N = c·Π_{r∈rs}(x − r), c ≠ 0, x ∉ rs ⇒ a + by ≠ 0       (turns agent1 Z82Comp's nonvanishing hypothesis into x ∉ S)
    reduce2         a + by + e·y² = (a + ef) + (b − es)·y  (reduce the y² term using the curve)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyFactor
import lib.Vieta3

namespace LibCurveNorm
open DetChain LibRing LibPolyFactor

variable {R : Type} (K : CRing R)

/-- **Norm on the curve.** -/
theorem curve_norm (a b s f y : R) (hc : K.add (K.mul y y) (K.mul s y) = f) :
    K.mul (K.add a (K.mul b y)) (K.add (K.add a (K.neg (K.mul b y))) (K.neg (K.mul s b)))
      = K.add (K.add (K.mul a a) (K.neg (K.mul (K.mul s a) b))) (K.neg (K.mul f (K.mul b b))) := by
  have e : K.mul (K.add a (K.mul b y)) (K.add (K.add a (K.neg (K.mul b y))) (K.neg (K.mul s b)))
      = K.add (K.add (K.mul a a) (K.neg (K.mul (K.mul s a) b)))
          (K.neg (K.mul (K.add (K.mul y y) (K.mul s y)) (K.mul b b))) := by lib_ring
  rw [e, hc]

theorem norm_zero_of (a b s f y : R) (hc : K.add (K.mul y y) (K.mul s y) = f) (h : K.add a (K.mul b y) = K.zero) :
    K.add (K.add (K.mul a a) (K.neg (K.mul (K.mul s a) b))) (K.neg (K.mul f (K.mul b b))) = K.zero := by
  rw [← curve_norm K a b s f y hc, h, zero_mul' K]

/-- In an integral domain, if a product of linear factors is 0 then x is in the root list. -/
theorem prodX_zero_mem (hK : NoZD K) (h10 : K.one ≠ K.zero) (x : R) :
    ∀ rs : List R, prodX K x rs = K.zero → ∃ r, r ∈ rs ∧ x = r
  | [], h => absurd h h10
  | r :: rs, h => by
    rcases hK _ _ h with h1 | h2
    · exact ⟨r, List.Mem.head rs, LibVieta.sub_zero_eq K x r h1⟩
    · obtain ⟨r', hr', e⟩ := prodX_zero_mem hK h10 x rs h2
      exact ⟨r', List.Mem.tail r hr', e⟩

/-- **Zeros only at the root list.** norm = c·Π(x − r), c ≠ 0, x ∉ rs ⇒ a + by ≠ 0. -/
theorem nonvan (hK : NoZD K) (h10 : K.one ≠ K.zero) (a b s f x y c : R) (rs : List R)
    (hc : K.add (K.mul y y) (K.mul s y) = f)
    (hN : K.add (K.add (K.mul a a) (K.neg (K.mul (K.mul s a) b))) (K.neg (K.mul f (K.mul b b))) = K.mul c (prodX K x rs))
    (hc0 : c ≠ K.zero) (hx : ∀ r, r ∈ rs → x ≠ r) : K.add a (K.mul b y) ≠ K.zero := by
  intro h
  have h0 := norm_zero_of K a b s f y hc h
  rw [hN] at h0
  rcases hK _ _ h0 with h1 | h2
  · exact hc0 h1
  · obtain ⟨r, hr, e⟩ := prodX_zero_mem K hK h10 x rs h2
    exact hx r hr e

/-- Functions of x alone: a = c·Π(x − r), c ≠ 0, x ∉ rs ⇒ a ≠ 0. -/
theorem nonvan_x (hK : NoZD K) (h10 : K.one ≠ K.zero) (a x c : R) (rs : List R) (ha : a = K.mul c (prodX K x rs))
    (hc0 : c ≠ K.zero) (hx : ∀ r, r ∈ rs → x ≠ r) : a ≠ K.zero := by
  intro h
  rw [ha] at h
  rcases hK _ _ h with h1 | h2
  · exact hc0 h1
  · obtain ⟨r, hr, e⟩ := prodX_zero_mem K hK h10 x rs h2
    exact hx r hr e

/-- **Reducing the y² term.** a + by + ey² = (a + ef) + (b − es)y. -/
theorem reduce2 (a b e s f y : R) (hc : K.add (K.mul y y) (K.mul s y) = f) :
    K.add (K.add a (K.mul b y)) (K.mul e (K.mul y y))
      = K.add (K.add a (K.mul e f)) (K.mul (K.add b (K.neg (K.mul e s))) y) := by
  have h : K.add (K.add a (K.mul b y)) (K.mul e (K.mul y y))
      = K.add (K.add a (K.mul e (K.add (K.mul y y) (K.mul s y)))) (K.mul (K.add b (K.neg (K.mul e s))) y) := by lib_ring
  rw [h, hc]

end LibCurveNorm

#print axioms LibCurveNorm.curve_norm
#print axioms LibCurveNorm.norm_zero_of
#print axioms LibCurveNorm.prodX_zero_mem
#print axioms LibCurveNorm.nonvan
#print axioms LibCurveNorm.nonvan_x
#print axioms LibCurveNorm.reduce2
