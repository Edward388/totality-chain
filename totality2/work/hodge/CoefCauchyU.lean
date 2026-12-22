/-
  hodge/CoefCauchyU.lean — HODGE goal HC-T3f-2 (the coefficient factor of pullTerm, from ContCoef): if a coefficient
  satisfies the continuity clause ContCoef of stmt/hodgef/Simplex (entries bounded by R, no lower bound) and zs is a
  list of N + 1 complex Cauchy numbers, then n => coef(zs evaluated at n) is a complex Cauchy number. The radius R is
  B + 1 for a common bound B of the entries (hodge/CauchyBnd.cauchy_bnd, entry by entry).
    bnd4                 one Cauchy number: |z(n)|^2 <= B^2 for all n
    sq_left, sq_right    (B1 + B2)^2 bounds what B1^2 or B2^2 bounds
    bnd_all              a common bound for a finite list
    coef_cauchy_u        the statement
  Lean 4 core plus hodge/CoefCauchy, hodge/CauchyBnd, hodge/CoefClose. Proofs by hand.
-/
import hodge.CoefCauchy
import hodge.CauchyBnd
import hodge.CoefClose

namespace CoefCauchyU
open Open.HodgeF LibRat Open.RQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **A Cauchy number is bounded: |z(n)|^2 <= B^2.** -/
theorem bnd4 (z : CR) (hz : CauchyC z) : ∃ B : Q, ratPos.nn B ∧ ∀ n, ratPos.nn (A (M B B) (N (gnorm2 (z n)))) := by
  obtain ⟨B, hB, hb⟩ := CauchyBnd.cauchy_bnd z hz
  refine ⟨A B B, ratPos.nn_add _ _ hB hB, fun n => ?_⟩
  have h := hb n
  generalize gnorm2 (z n) = x at h ⊢
  exact GNormBd.nn_eq _ (A (A (A (M B B) (M B B)) (N x)) (A (M B B) (M B B))) (by lib_ring)
    (ratPos.nn_add _ _ h (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hB hB) (ratPos.nn_mul _ _ hB hB)))

/-- **(B1 + B2)^2 >= x when B1^2 >= x.** -/
theorem sq_left (B1 B2 x : Q) (h1 : ratPos.nn B1) (h2 : ratPos.nn B2) (t : ratPos.nn (A (M B1 B1) (N x))) :
    ratPos.nn (A (M (A B1 B2) (A B1 B2)) (N x)) :=
  GNormBd.nn_eq _ (A (A (M B1 B1) (N x)) (A (A (M B1 B2) (M B1 B2)) (M B2 B2))) (by lib_ring)
    (ratPos.nn_add _ _ t (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h1 h2) (ratPos.nn_mul _ _ h1 h2))
      (ratPos.nn_mul _ _ h2 h2)))

/-- **(B1 + B2)^2 >= x when B2^2 >= x.** -/
theorem sq_right (B1 B2 x : Q) (h1 : ratPos.nn B1) (h2 : ratPos.nn B2) (t : ratPos.nn (A (M B2 B2) (N x))) :
    ratPos.nn (A (M (A B1 B2) (A B1 B2)) (N x)) :=
  GNormBd.nn_eq _ (A (A (M B2 B2) (N x)) (A (A (M B1 B2) (M B1 B2)) (M B1 B1))) (by lib_ring)
    (ratPos.nn_add _ _ t (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h1 h2) (ratPos.nn_mul _ _ h1 h2))
      (ratPos.nn_mul _ _ h1 h1)))

/-- **A common bound for finitely many Cauchy numbers.** -/
theorem bnd_all : ∀ zs : List CR, (∀ c, c ∈ zs → CauchyC c) →
    ∃ B : Q, ratPos.nn B ∧ ∀ c, c ∈ zs → ∀ n, ratPos.nn (A (M B B) (N (gnorm2 (c n))))
  | [], _ => ⟨ratR.zero, ratPos.nn_zero, fun _ h => nomatch h⟩
  | c :: zs, h => by
    obtain ⟨B1, h1, b1⟩ := bnd4 c (h c (List.Mem.head _))
    obtain ⟨B2, h2, b2⟩ := bnd_all zs (fun d hd => h d (List.Mem.tail _ hd))
    refine ⟨A B1 B2, ratPos.nn_add _ _ h1 h2, fun d hd n => ?_⟩
    cases hd with
    | head _ => exact sq_left B1 B2 _ h1 h2 (b1 n)
    | tail _ hd' => exact sq_right B1 B2 _ h1 h2 (b2 _ hd' n)

/-- **The coefficient of a form satisfying ContCoef at a Cauchy point is Cauchy.** -/
theorem coef_cauchy_u (Nn : Nat) (ω : Form) (hc : ContCoef Nn ω) (τ : FTerm) (hτ : τ ∈ ω) (zs : List CR)
    (hl : zs.length = Nn + 1) (hz : ∀ c, c ∈ zs → CauchyC c) :
    CauchyC (fun n => τ.coef (zs.map (fun c => c n))) := fun e he => by
  obtain ⟨B, hB, hb⟩ := bnd_all zs hz
  obtain ⟨δ, hδ, hδc⟩ := hc τ hτ (A B ratR.one) e (CoefClose.pos_add1 B hB) he
  obtain ⟨N2, h2⟩ := CoefCauchy.common_n δ hδ zs hz
  refine ⟨N2, fun m n hm hn => ?_⟩
  refine hδc _ _ ((CoefCauchy.len_ev zs m).trans hl) ((CoefCauchy.len_ev zs n).trans hl) (fun i hi => ?_) (fun i hi => ?_)
  · rw [CoefCauchy.nth_ev zs i m]
    exact CoefClose.le_sq1 B _ hB (hb _ (CoefCauchy.nth_mem zs i (by rw [hl]; exact Nat.lt_succ_of_le hi)) m)
  · rw [CoefCauchy.nth_ev zs i m, CoefCauchy.nth_ev zs i n]
    exact h2 _ (CoefCauchy.nth_mem zs i (by rw [hl]; exact Nat.lt_succ_of_le hi)) m n hm hn

end CoefCauchyU

#print axioms CoefCauchyU.bnd4
#print axioms CoefCauchyU.sq_left
#print axioms CoefCauchyU.sq_right
#print axioms CoefCauchyU.bnd_all
#print axioms CoefCauchyU.coef_cauchy_u
