/-
  ym/FamShift — T45C-g5 step 9 (route (1)): substitutions (time shift, reflection) act on finite families member by
  member, and the time shift leaves the family sums unchanged.
    substF      [(c_i, F_i[s])]
    sumE_subst  Σ c_i evP ρ (F_i[s]) = Σ c_i evP (ρ ∘ s) F_i
    peq_subst   (lin A)[s] ≡ lin (substF s A)
    zng_shiftF  Z_N((lin A)[τ]) = Z_N(lin A) for the time shift τ = sS (ZShift.zng_shift)
  Lean 4 core only, no axioms.
-/
import ym.FamLin
import ym.ZShift

namespace FamShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP FamLin

/-- the family with every member substituted -/
def substF (s : Nat → MP) : List (Q × MP) → List (Q × MP)
  | [] => []
  | u :: t => (u.1, subst s u.2) :: substF s t

theorem sumE_subst (ρ : Nat → Q) (s : Nat → MP) : ∀ A,
    sumE ρ (substF s A) = sumE (fun v => evP ρ (s v)) A
  | [] => rfl
  | u :: t => by
    show addQ (mulQ u.1 (evP ρ (subst s u.2))) (sumE ρ (substF s t)) =
      addQ (mulQ u.1 (evP (fun v => evP ρ (s v)) u.2)) (sumE (fun v => evP ρ (s v)) t)
    rw [evP_subst, sumE_subst ρ s t]

/-- (lin A)[s] and lin (substF s A) have the same values -/
theorem peq_subst (s : Nat → MP) (A : List (Q × MP)) : PEq (subst s (linF A)) (linF (substF s A)) := fun ρ => by
  rw [evP_subst, evP_linF, evP_linF, sumE_subst]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the time shift leaves family sums unchanged** -/
theorem zng_shiftF (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (A : List (Q × MP))
    (N : Nat) : ZNG G h (K + 1) β (linF (substF (ZShift.sS G.N K) A)) N = ZNG G h (K + 1) β (linF A) N := by
  rw [← PlaqShift.zng_peq G h hh (K + 1) β _ _ (peq_subst (ZShift.sS G.N K) A) N]
  exact ZShift.zng_shift G h hh hgrp hOX K β (linF A) N

end

end FamShift

#print axioms FamShift.sumE_subst
#print axioms FamShift.peq_subst
#print axioms FamShift.zng_shiftF
