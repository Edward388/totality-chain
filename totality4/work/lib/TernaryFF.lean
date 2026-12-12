/-
  lib/TernaryFF.lean — T46 shared library, cycle 258: number of solutions of a ternary quadratic form ≡ 0 (mod p).

  finite field data (LibFFSum), q − 1 = 2h, a, b ≠ 0 (b·ib = 1), all c, d:
    ternary_zero   Σ_z #{(x, y) : a x² + b y² = d − c z²} = 0,  i.e. #{a x² + b y² + c z² = d} ≡ 0 (mod p)
  (quadratic-form version of Chevalley–Warning (degree 2 < 3 variables); TwoSqFF.form_count is a constant independent of z, so adding it q times gives 0.)
  Lean 4 core only, no axioms.
-/
import lib.TwoSqFF

namespace LibTernaryFF
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibFFPoly LibPoly LibLegSum

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

omit [DecidableEq R] in
theorem sum_const_zero {A : Type} (c : R) (l : List A) (hl : sum (toSemi K) (fun _ => K.one) l = K.zero) :
    sum (toSemi K) (fun _ => c) l = K.zero := by
  rw [show sum (toSemi K) (fun _ => c) l = K.mul c (sum (toSemi K) (fun _ => K.one) l) by
    rw [LibLegHasse.mulS]; apply sum_ext (toSemi K); intro _; lib_ring, hl]; lib_ring

include hK h10 hd hall hlen hfer hq in
/-- **#{a x² + b y² + c z² = d} ≡ 0 (mod p).** -/
theorem ternary_zero (h : Nat) (hn : n + 1 = 2 * h) (a b c d ib : R) (ha : a ≠ K.zero) (hib : K.mul b ib = K.one) :
    sum (toSemi K) (fun z => sum (toSemi K) (fun x => sum (toSemi K)
      (fun y => indK (toSemi K) (decide (K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y)) = sub K d (K.mul c (K.mul z z))))) els) els) els
      = K.zero := by
  rw [sum_ext (toSemi K) _ _ (fun z => LibTwoSqFF.form_count K hK h10 els hd hall n hlen hfer hq h hn a b _ ib ha hib)]
  exact sum_const_zero K _ els (powsum_zero_k K els n hlen hq)

end LibTernaryFF

#print axioms LibTernaryFF.sum_const_zero
#print axioms LibTernaryFF.ternary_zero
