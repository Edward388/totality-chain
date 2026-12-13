/-
  ym/FamRP — T45C-g5 step 9 (route (1)): reflection positivity for finite families at every truncation order.  For a
  family A whose members live on the plane and lower links and a certified bound |lin A · θ(lin A)| ≤ C,
      Σ_i Σ_j c_i c_j Z_N(F_i · θF_j) ≥ −C T_N            (ym/LatLimU.rp_wilsonU on lin A, expanded by ym/FamLin).
  Applied to the centred family [(z c_i, F_i)] ++ [(−Z_N(lin A), 1)] this is the centred form for families.
    vars_C, vars_linF   the variables of constants and of lin A
    peq_mulθ            lin A · θ(lin A) ≡ lin A · lin (θA)
    rp_fam              the statement above
  Lean 4 core only, no axioms.
-/
import ym.FamShift
import ym.LatLimU

namespace FamRP

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP FamLin FamShift
  Open.YangMillsC.RatORing ThetaDep LatVars LatLim

theorem vars_C (P : Nat → Prop) (c : Q) : VarsIn P (mpC c) := fun t ht u hu => by
  cases ht with
  | head => exact nomatch hu
  | tail _ h => exact nomatch h

theorem vars_linF (P : Nat → Prop) : ∀ A : List (Q × MP), (∀ u, u ∈ A → VarsIn P u.2) → VarsIn P (linF A)
  | [], _ => vars_mul P _ _ (vars_C P zeroQ) (vars_C P oneQ)
  | u :: t, hA => vars_app P _ _ (vars_mul P _ _ (vars_C P u.1) (hA u (List.Mem.head _)))
      (vars_linF P t (fun w hw => hA w (List.Mem.tail _ hw)))

theorem peq_mulθ (s : Nat → MP) (A : List (Q × MP)) :
    PEq (mpMul (linF A) (subst s (linF A))) (mpMul (linF A) (linF (substF s A))) := fun ρ => by
  rw [evP_mul, evP_mul, peq_subst s A ρ]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **reflection positivity for families** -/
theorem rp_fam (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (H : Nat) (β : Q)
    (hβ : ratPos.nn β) (A : List (Q × MP)) (hA : ∀ u, u ∈ A → VarsIn (PL G.N H) u.2) (C : Q)
    (hC : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) C (mpMul (linF A) (subst (sθL G.N H) (linF A))))
    (N : Nat) :
    ratO.le (ratR.neg (ratR.mul C (LatLimU.TN H β N))) (sumZ G h H β N (pairF A (substF (sθL G.N H) A))) := by
  have r := LatLimU.rp_wilsonU G h hh hgrp hOX hN H β hβ (linF A) (vars_linF _ A hA) C hC N
  rw [PlaqShift.zng_peq G h hh H β _ _ (peq_mulθ (sθL G.N H) A) N, zng_pair G h hh] at r
  exact r

end

end FamRP

#print axioms FamRP.vars_C
#print axioms FamRP.vars_linF
#print axioms FamRP.peq_mulθ
#print axioms FamRP.rp_fam
