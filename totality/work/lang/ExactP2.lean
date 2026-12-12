/-
  lang/ExactP2 — T49 (general primary α, step (O1')): **in ℤ/p², a product of factors equal to p has exactly one
  factor divisible by p** (lang/ExactOne over R = ℤ/p², P = p·1). M + 1 = p², p = J + 2 prime.
    red_P        red(p·1) = 0 in 𝔽_p
    unit_p2      red(x) ≠ 0 ⇒ x is a unit in ℤ/p²    (x·y = 1 + P t with y a lift of red(x)^(−1); then (1 + Pt)(1 − Pt) = 1)
    P_ne         p·1 ≠ 0 in ℤ/p²
    P_nunit      p·w ≠ 1 in ℤ/p²
    exact_one_p2 Π xs = p ⇒ #{x ∈ xs : red(x) = 0} = 1
  With xs = (ι_c(α))_c and Π_c ι_c(α) = ι(N(α)) = p: exactly one P_c divides α (test: work/data/t49/normp_test.py).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ExactOne
import lang.RedKer
import lang.TeichChar2
import lang.StickVal

namespace ExactP2

open FTAChain ZMod YMChain FiniteRecChain Frobenius

variable (J M : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
  (hM : M + 1 = (J + 1 + 1) * (J + 1 + 1))

/-- P = p·1 in ℤ/p². -/
def P : Zp M := nsm (ring M) (J + 1 + 1) (ring M).one

include hM in
theorem red_P : RedP2.red J M (P J M) = (ring (J + 1)).zero := Subtype.ext (by
  show md (J + 1) (nsm (ring M) (J + 1 + 1) (ring M).one).val = md (J + 1) 0
  rw [nsm_one_val, RedP2.mdmd J M (J + 1 + 1) hM, md_self]
  rfl)

include hpr hM in
/-- **red(x) ≠ 0 ⇒ x is a unit in ℤ/p²**. -/
theorem unit_p2 (x : Zp M) (hx : RedP2.red J M x ≠ (ring (J + 1)).zero) :
    ∃ w, (ring M).mul x w = (ring M).one := by
  have hinv := inv_exists J hpr (RedP2.red J M x) hx
  let y := TeichChar.lift J M (pw (ring (J + 1)) (RedP2.red J M x) J)
  have hy : RedP2.red J M y = pw (ring (J + 1)) (RedP2.red J M x) J := TeichChar.red_lift J M hM _
  have h0 : RedP2.red J M ((ring M).add ((ring M).mul x y) ((ring M).neg (ring M).one)) = (ring (J + 1)).zero := by
    rw [RedP2.red_add J M (J + 1 + 1) hM, RedP2.red_mul J M (J + 1 + 1) hM, TeichChar.red_neg J M hM,
      RedP2.red_one J M (J + 1 + 1) hM, hy]
    calc (ring (J + 1)).add ((ring (J + 1)).mul (RedP2.red J M x) (pw (ring (J + 1)) (RedP2.red J M x) J))
          ((ring (J + 1)).neg (ring (J + 1)).one)
        = (ring (J + 1)).add ((ring (J + 1)).mul (pw (ring (J + 1)) (RedP2.red J M x) J) (RedP2.red J M x))
          ((ring (J + 1)).neg (ring (J + 1)).one) := by lib_ring
      _ = (ring (J + 1)).zero := by rw [hinv]; lib_ring
  obtain ⟨t, ht⟩ := RedP2.red_ker J M _ h0
  have hPP := RedP2.P_sq J M hM
  refine ⟨(ring M).mul y ((ring M).add (ring M).one ((ring M).neg ((ring M).mul (P J M) t))), ?_⟩
  calc (ring M).mul x ((ring M).mul y ((ring M).add (ring M).one ((ring M).neg ((ring M).mul (P J M) t))))
      = (ring M).mul ((ring M).add ((ring M).add ((ring M).mul x y) ((ring M).neg (ring M).one)) (ring M).one)
          ((ring M).add (ring M).one ((ring M).neg ((ring M).mul (P J M) t))) := by lib_ring
    _ = (ring M).mul ((ring M).add ((ring M).mul (P J M) t) (ring M).one)
          ((ring M).add (ring M).one ((ring M).neg ((ring M).mul (P J M) t))) :=
          congrArg (fun z => (ring M).mul ((ring M).add z (ring M).one)
            ((ring M).add (ring M).one ((ring M).neg ((ring M).mul (P J M) t)))) ht
    _ = (ring M).add (ring M).one ((ring M).neg ((ring M).mul ((ring M).mul (P J M) (P J M)) ((ring M).mul t t))) := by
          lib_ring
    _ = (ring M).one := by
          show (ring M).add (ring M).one ((ring M).neg ((ring M).mul
            ((ring M).mul (nsm (ring M) (J + 1 + 1) (ring M).one) (nsm (ring M) (J + 1 + 1) (ring M).one))
            ((ring M).mul t t))) = (ring M).one
          rw [hPP]; lib_ring

include hM in
theorem P_ne : P J M ≠ (ring M).zero :=
  StickVal.small_ne_zero M (J + 1) (by
    have e : (J + 1 + 1) * (J + 1 + 1) = (J + 1 + 1 + 1) + (J * J + 3 * J + 1) := by lib_nat
    have h3 : J + 1 + 1 + 1 ≤ (J + 1 + 1) * (J + 1 + 1) := by rw [e]; exact Nat.le_add_right _ _
    rw [hM]; exact h3)

include hM in
theorem P_nunit (w : Zp M) : (ring M).mul (P J M) w ≠ (ring M).one := fun h => by
  have h1 := congrArg (RedP2.red J M) h
  rw [RedP2.red_mul J M (J + 1 + 1) hM, red_P J M hM, RedP2.red_one J M (J + 1 + 1) hM] at h1
  exact PowerSum.one_ne_zero' J (h1.symm.trans
    (show (ring (J + 1)).mul (ring (J + 1)).zero (RedP2.red J M w) = (ring (J + 1)).zero by lib_ring))

/-- the flag: red(x) = 0. -/
def d (x : Zp M) : Bool := decide (RedP2.red J M x = (ring (J + 1)).zero)

include hpr hM in
/-- **exactly one factor is divisible by p** when the product in ℤ/p² is p. -/
theorem exact_one_p2 (xs : List (Zp M)) (hx : ExactOne.pr (ring M) xs = P J M) : ExactOne.cnt (d J M) xs = 1 :=
  ExactOne.exact_one (ring M) (P J M) (d J M)
    (fun x h => RedP2.red_ker J M x (of_decide_eq_true h))
    (fun x h => unit_p2 J M hpr hM x (of_decide_eq_false h))
    (RedP2.P_sq J M hM) (P_ne J M hM) (P_nunit J M hM) xs hx

end ExactP2

#print axioms ExactP2.red_P
#print axioms ExactP2.unit_p2
#print axioms ExactP2.P_ne
#print axioms ExactP2.P_nunit
#print axioms ExactP2.exact_one_p2
