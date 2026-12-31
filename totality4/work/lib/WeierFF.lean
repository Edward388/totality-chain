/-
  lib/WeierFF.lean — T46 shared library, cycle 789 (G723): point count over a finite field for general Weierstrass form (mod p).

  Finite-field data (as in SqrtCountFF: els contains every element once, x^{n+1} = 1 (x ≠ 0), q·1 = 0, q = n + 2, n + 1 = 2h).
    inv2          inverse of 2 = 2^n
    count_ff      Σ_x Σ_y [(x, y) ∈ E] = Σ_x (4x³ + b₂x² + 2b₄x + b₆)^h        (in K, i.e. #E_aff mod p)
  Lean 4 core only, no axioms.
-/
import lib.WeierCount
import lib.SqrtCountFF

namespace LibWeierFF
open DetChain LibRing LibSum LibLegSum LibWeierChord LibWeierSquare

variable {R : Type} [DecidableEq R] (K : CRing R) (a1 a2 a3 a4 a6 : R)
  (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : LibPoly.Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include h10 hfer hq hn in
theorem inv2 : K.mul (pw K (castN K 2) n) (castN K 2) = K.one :=
  hfer _ (LibSqrtFF.two_ne K h10 n hq h hn)

include hK h10 hd hall hlen hfer hq hn in
/-- **#E_aff ≡ Σ_x quartic(x)^h (mod p).** -/
theorem count_ff :
    sum (toSemi K) (fun x => sum (toSemi K) (fun y => indK (toSemi K) (decide (onW K a1 a2 a3 a4 a6 x y))) els) els
      = sum (toSemi K) (fun x => pw K (quartic K a1 a2 a3 a4 a6 x) h) els := by
  rw [sum_ext (toSemi K) _ _ (fun x => LibWeierCount.count_eta K a1 a2 a3 a4 a6 _ (inv2 K h10 n hfer hq h hn) els hd hall x)]
  exact LibSqrtFF.point_count K hK h10 els hd hall n hlen hfer hq h hn _

end LibWeierFF

#print axioms LibWeierFF.count_ff

#print axioms LibWeierFF.inv2
