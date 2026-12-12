/-
  ym/ZShift — T45C-g5 step b7: the truncated Wilson integrals Z_N of stmt/clay/WilsonG (every gauge group G with a
  Haar integral h, periodic box H = K + 1) are invariant under the time translation of an observable:
      Z_N(F[τ]) = Z_N(F),   τ = the substitution sθ G.N (cyc (SL H) (2K + 1)) [] (link exchanges, no conjugation).
  Proof: F[τ] · W^j ≡ (F · W^j)[τ] because W[τ] has the value of W (TransW.W_sh), and the exchange substitution
  preserves the product Haar integral (ThetaDep.integN_sθ).
    pow_congr      evP ρ W = evP ρ' W ⇒ evP ρ (W^j) = evP ρ' (W^j)
    nl_cyc         the box has (2K + 2) · SL H links
    integ_shift    ∫ F[τ] · W^j = ∫ F · W^j
    zng_shift      the statement above
  Lean 4 core only, no axioms.
-/
import ym.TransW
import ym.LatSides
import ym.WilsonMatch

namespace ZShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP TimeShift MirrorLink TransW ThetaDep

theorem pow_congr (ρ ρ' : Nat → Q) (W : MP) (hW : evP ρ W = evP ρ' W) :
    ∀ j, evP ρ (mpPow W j) = evP ρ' (mpPow W j)
  | 0 => by show evP ρ (mpC oneQ) = evP ρ' (mpC oneQ); rw [evP_C, evP_C]
  | j + 1 => by
    show evP ρ (mpMul (mpPow W j) W) = evP ρ' (mpMul (mpPow W j) W)
    rw [evP_mul, evP_mul, pow_congr ρ ρ' W hW j, hW]

theorem nl_cyc (K : Nat) : nLinks (K + 1) = (2 * K + 1 + 1) * SL (K + 1) := by
  rw [LatSides.nLinks_eq]; rfl

/-- the time translation as a substitution -/
def sS (N K : Nat) : Nat → MP := sθ N (cyc (SL (K + 1)) (2 * K + 1)) []

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem integ_shift (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (F : MP) (j : Nat) :
    integG G h (K + 1) (mpMul (subst (sS G.N K) F) (mpPow (wilsonSumG G (K + 1)) j)) =
      integG G h (K + 1) (mpMul F (mpPow (wilsonSumG G (K + 1)) j)) := by
  rw [integG_eq, integG_eq]
  have pe : PEq (mpMul (subst (sS G.N K) F) (mpPow (wilsonSumG G (K + 1)) j))
      (subst (sS G.N K) (mpMul F (mpPow (wilsonSumG G (K + 1)) j))) := fun ρ => by
    rw [evP_mul, evP_subst, evP_subst, evP_mul]
    rw [pow_congr ρ (ρS G.N K ρ) _ (W_sh G K ρ).symm j]
    all_goals rfl
  rw [integN_peq G h hh _ _ _ pe]
  refine integN_sθ G h hh hgrp hOX (nLinks (K + 1)) _ (fun p hp => ?_) [] (fun b hb => nomatch hb) _
  rw [nl_cyc]
  exact cyc_ok (SL (K + 1)) (2 * K + 1) (2 * K + 1) (Nat.le_refl _) p hp

include hh in
/-- **Z_N is invariant under the time translation** -/
theorem zng_shift (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (F : MP) (N : Nat) :
    ZNG G h (K + 1) β (subst (sS G.N K) F) N = ZNG G h (K + 1) β F N := by
  unfold ZNG
  rw [WilsonMatch.sumTo_sumR, WilsonMatch.sumTo_sumR]
  refine ExpProdE.sumR_ext ratR _ _ (fun j => ?_) (N + 1)
  show mulQ _ (integG G h (K + 1) (mpMul (subst (sS G.N K) F) (mpPow (wilsonSumG G (K + 1)) j))) =
    mulQ _ (integG G h (K + 1) (mpMul F (mpPow (wilsonSumG G (K + 1)) j)))
  rw [integ_shift G h hh hgrp hOX K F j]

end

end ZShift

#print axioms ZShift.pow_congr
#print axioms ZShift.nl_cyc
#print axioms ZShift.integ_shift
#print axioms ZShift.zng_shift
