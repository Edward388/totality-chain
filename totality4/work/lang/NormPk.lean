/-
  lang/NormPk — T49 (O3') (v3): **exactly one factor divisible by p in ℤ/p^n** (M + 1 = p·k', (p·1)^n = 0, p < M + 1).
    red_P_k        red(p·1) = 0 in 𝔽_p
    red_neg_k      red(−v) = −red(v)
    P_nunit_k      p·1 is not a unit in ℤ/M
    one_sub_unit   1 − p·t is a unit in ℤ/M                      (UnitPk.unit_pk)
    exact_one_pk   Π xs = p·1 ⇒ exactly one x ∈ xs has red(x) = 0  (ExactOneK)
    flagged_unit   for Π (x :: xs) = p·1 with red(x) = 0: x = p·U, U a unit
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ExactOneK
import lang.UnitPk

namespace NormPk

open FTAChain ZMod YMChain FiniteRecChain Frobenius

variable (J M k' n : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
  (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero)

include hk in
theorem red_P_k : RedP2.red J M (ExactP2.P J M) = (ring (J + 1)).zero := Subtype.ext (by
  show md (J + 1) (nsm (ring M) (J + 1 + 1) (ring M).one).val = md (J + 1) 0
  rw [nsm_one_val, RedP2.mdmd J M k' hk (J + 1 + 1), md_self]
  rfl)

include hk in
theorem red_neg_k (v : Zp M) : RedP2.red J M ((ring M).neg v) = (ring (J + 1)).neg (RedP2.red J M v) := by
  have h0 := RedP2.red_add J M k' hk v ((ring M).neg v)
  rw [show (ring M).add v ((ring M).neg v) = (ring M).zero by lib_ring, RedP2.red_zero J M k' hk] at h0
  calc RedP2.red J M ((ring M).neg v)
      = (ring (J + 1)).add (ring (J + 1)).zero ((ring (J + 1)).neg (RedP2.red J M v)) := by rw [h0]; lib_ring
    _ = _ := by lib_ring

include hk in
theorem P_nunit_k (w : Zp M) : (ring M).mul (ExactP2.P J M) w ≠ (ring M).one := fun h => by
  have h1 := congrArg (RedP2.red J M) h
  rw [RedP2.red_mul J M k' hk, red_P_k J M k' hk, RedP2.red_one J M k' hk] at h1
  exact PowerSum.one_ne_zero' J (h1.symm.trans
    (show (ring (J + 1)).mul (ring (J + 1)).zero (RedP2.red J M w) = (ring (J + 1)).zero by lib_ring))

include hpr hk hPn in
theorem one_sub_unit (t : Zp M) :
    ∃ v, (ring M).mul ((ring M).add (ring M).one ((ring M).neg ((ring M).mul (ExactP2.P J M) t))) v = (ring M).one := by
  apply UnitPk.unit_pk J M k' n hpr hk hPn
  rw [RedP2.red_add J M k' hk, red_neg_k J M k' hk, RedP2.red_mul J M k' hk, red_P_k J M k' hk, RedP2.red_one J M k' hk]
  intro h
  exact PowerSum.one_ne_zero' J ((show (ring (J + 1)).one = (ring (J + 1)).add (ring (J + 1)).one
    ((ring (J + 1)).neg ((ring (J + 1)).mul (ring (J + 1)).zero (RedP2.red J M t))) by lib_ring).trans h)

include hpr hk hPn in
/-- **exactly one factor is divisible by p** when the product in ℤ/p^n is p. -/
theorem exact_one_pk (hlt : J + 1 + 1 < M + 1) (xs : List (Zp M)) (hx : ExactOne.pr (ring M) xs = ExactP2.P J M) :
    ExactOne.cnt (ExactP2.d J M) xs = 1 :=
  ExactOneK.exact_one_k (ring M) (ExactP2.P J M) (ExactP2.d J M)
    (fun x h => RedP2.red_ker J M x (of_decide_eq_true h))
    (fun x h => UnitPk.unit_pk J M k' n hpr hk hPn x (of_decide_eq_false h))
    (one_sub_unit J M k' n hpr hk hPn) (StickVal.small_ne_zero M (J + 1) hlt) (P_nunit_k J M k' hk) xs hx

include hpr hk hPn in
/-- **the factor divisible by p is p times a unit** when the product is p. -/
theorem flagged_unit (hlt : J + 1 + 1 < M + 1) (x : Zp M) (xs : List (Zp M))
    (hx : ExactOne.pr (ring M) (x :: xs) = ExactP2.P J M) (h0 : RedP2.red J M x = (ring (J + 1)).zero) :
    ∃ U w, x = (ring M).mul (ExactP2.P J M) U ∧ (ring M).mul U w = (ring M).one :=
  ExactOneK.others_unit (ring M) (ExactP2.P J M) (ExactP2.d J M)
    (fun x h => UnitPk.unit_pk J M k' n hpr hk hPn x (of_decide_eq_false h)) x xs hx (decide_eq_true h0)
    (exact_one_pk J M k' n hpr hk hPn hlt (x :: xs) hx)

end NormPk

#print axioms NormPk.red_P_k
#print axioms NormPk.red_neg_k
#print axioms NormPk.P_nunit_k
#print axioms NormPk.one_sub_unit
#print axioms NormPk.exact_one_pk
#print axioms NormPk.flagged_unit
