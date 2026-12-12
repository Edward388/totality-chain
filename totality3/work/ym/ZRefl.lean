/-
  ym/ZRefl — T45C-g5 step 6a-5: the truncated Wilson integrals Z_N of stmt/clay/WilsonG (every gauge group G with a
  Haar integral h, periodic box of height 2H) are invariant under the two-sided torus time reflection of an observable:
      Z_N(F[θ']) = Z_N(F),   θ' = the substitution sθ G.N (mirrorPairs H) (bsT2 H) (ThetaInv).
  Proof: F[θ'] · W^j ≡ (F · W^j)[θ'] because W[θ'] has the value of W (WRefl2.W_refl2), and the substitution preserves
  the product Haar integral (ThetaDep.integN_sθ).
    bsT2_lt      the conjugated links lie in the box
    integ_refl   ∫ F[θ'] · W^j = ∫ F · W^j
    zng_refl     the statement above
  Lean 4 core only, no axioms.
-/
import ym.WRefl2
import ym.LatSides
import ym.WilsonMatch

namespace ZRefl

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP ThetaDep ThetaInv MirrorBsL

theorem pow_congr2 (ρ ρ' : Nat → Q) (W : MP) (hW : evP ρ W = evP ρ' W) :
    ∀ j, evP ρ (mpPow W j) = evP ρ' (mpPow W j)
  | 0 => by show evP ρ (mpC oneQ) = evP ρ' (mpC oneQ); rw [evP_C, evP_C]
  | j + 1 => by
    show evP ρ (mpMul (mpPow W j) W) = evP ρ' (mpMul (mpPow W j) W)
    rw [evP_mul, evP_mul, pow_congr2 ρ ρ' W hW j, hW]

theorem bsTL_lt (H : Nat) : ∀ x, x ∈ bsTL H → x < LatSides.nL H := fun x hx => by
  obtain ⟨a, c1, c2, c3, ha, h1, h2, h3, e⟩ := bsTL_rep H x hx
  rw [e]
  exact LatSides.idx_lt H a c1 c2 c3 0 (Nat.lt_of_lt_of_le ha (Nat.le_of_lt (LatPlaq.H_lt H a ha)))
    h1 h2 h3 MirrorBs.four_pos

theorem bsT2_lt (H : Nat) : ∀ x, x ∈ bsT2 H → x < LatSides.nL H := fun x hx => by
  cases TorusRefl.mem_app_or x (MirrorBs.bsT H) (bsTL H) hx with
  | inl h => exact LatSides.bsT_lt H x h
  | inr h => exact bsTL_lt H x h

/-- the two-sided reflection as a substitution -/
def sR2 (N H : Nat) : Nat → MP := sθ N (TorusRefl.mirrorPairs H) (bsT2 H)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem integ_refl (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (H : Nat) (F : MP) (j : Nat) :
    integG G h H (mpMul (subst (sR2 G.N H) F) (mpPow (wilsonSumG G H) j)) =
      integG G h H (mpMul F (mpPow (wilsonSumG G H) j)) := by
  rw [integG_eq, integG_eq]
  have pe : PEq (mpMul (subst (sR2 G.N H) F) (mpPow (wilsonSumG G H) j))
      (subst (sR2 G.N H) (mpMul F (mpPow (wilsonSumG G H) j))) := fun ρ => by
    rw [evP_mul, evP_subst, evP_subst, evP_mul]
    rw [pow_congr2 ρ (ρL2 G.N H ρ) _ (WRefl2.W_refl2 G H ρ).symm j]
    all_goals rfl
  rw [integN_peq G h hh _ _ _ pe]
  refine integN_sθ G h hh hgrp hOX (nLinks H) _ (fun p hp => ?_) _ (fun b hb => ?_) _
  · have := TorusRefl.pairs_ok H p hp
    rw [LatSides.nLinks_eq]; exact ⟨this.1, this.2⟩
  · rw [LatSides.nLinks_eq]; exact bsT2_lt H b hb

include hh in
/-- **Z_N is invariant under the two-sided reflection** -/
theorem zng_refl (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (H : Nat) (β : Q) (F : MP) (N : Nat) :
    ZNG G h H β (subst (sR2 G.N H) F) N = ZNG G h H β F N := by
  unfold ZNG
  rw [WilsonMatch.sumTo_sumR, WilsonMatch.sumTo_sumR]
  refine ExpProdE.sumR_ext ratR _ _ (fun j => ?_) (N + 1)
  show mulQ _ (integG G h H (mpMul (subst (sR2 G.N H) F) (mpPow (wilsonSumG G H) j))) =
    mulQ _ (integG G h H (mpMul F (mpPow (wilsonSumG G H) j)))
  rw [integ_refl G h hh hgrp hOX H F j]

end

end ZRefl

#print axioms ZRefl.pow_congr2
#print axioms ZRefl.bsTL_lt
#print axioms ZRefl.bsT2_lt
#print axioms ZRefl.integ_refl
#print axioms ZRefl.zng_refl
