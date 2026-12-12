/-
  T194 (classifying topos), part 81. found/Gt81 — the inverse image of a
  flat continuous F preserves binary products: the paired element is
  natural, and its images under f*(π₁), f*(π₂) are the given elements
  (compare on the pairing cover in the sheaf (P ⊗ F)⁺).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt80

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (J : GTop C) (K : GTop D) (F : EFun C (ShCat K)) (hF : FlatF K F)
  (Kc : CP.Classical') (P Q : Psh.{0, 0, 0} C)

def prodN : PNat (prodP (Plus K (TensP K F P hF)) (Plus K (TensP K F Q hF))) (Plus K (TensP K F (prodP P Q) hF)) where
  app _ ab := prElt K F hF Kc P Q ab.1 ab.2
  app_eqv _ {ab ab'} h := match h.1, h.2 with
    | ⟨R1, hR1, _, e1⟩, ⟨R2, hR2, _, e2⟩ =>
      ⟨meetS (meetS R1 R2) (meetS (PrS K F hF P Q ab.1 ab.2) (PrS K F hF P Q ab'.1 ab'.2)),
       cov_meet K (cov_meet K hR1 hR2) (cov_meet K (prS_cov K F hF P Q _ _) (prS_cov K F hF P Q _ _)),
       fun _ _ r => ⟨r.2.1, r.2.2⟩, fun _ f h1 h2 r => locEq_pair K F hF P Q _ _
        (locEq_trans K F P hF (pickPr_spec K F hF Kc P Q _ _ h1).1 (locEq_trans K F P hF
          (e1 _ f _ (prS_a K F hF P Q _ _ h2) r.1.1) (locEq_symm K F P (pickPr_spec K F hF Kc P Q _ _ h2).1)))
        (locEq_trans K F Q hF (pickPr_spec K F hF Kc P Q _ _ h1).2 (locEq_trans K F Q hF
          (e2 _ f _ (prS_b K F hF P Q _ _ h2) r.1.2) (locEq_symm K F Q (pickPr_spec K F hF Kc P Q _ _ h2).2)))⟩
  nat {_ _} f ab :=
    ⟨meetS (PrS K F hF P Q (resE K _ f ab.1) (resE K _ f ab.2)) (pullS f (PrS K F hF P Q ab.1 ab.2)),
     cov_meet K (prS_cov K F hF P Q _ _) (K.pull f (prS_cov K F hF P Q _ _)),
     fun _ _ r => ⟨r.1, r.2⟩, fun _ _ h1 h2 _ => locEq_pair K F hF P Q _ _
      (locEq_trans K F P hF (pickPr_spec K F hF Kc P Q _ _ h1).1 (locEq_symm K F P
        (locEq_trans K F P hF (pickPr_spec K F hF Kc P Q _ _ h2).1 (ab.1.m.resp _ _ (D.hrefl _)))))
      (locEq_trans K F Q hF (pickPr_spec K F hF Kc P Q _ _ h1).2 (locEq_symm K F Q
        (locEq_trans K F Q hF (pickPr_spec K F hF Kc P Q _ _ h2).2 (ab.2.m.resp _ _ (D.hrefl _)))))⟩

/-- the projections of the paired element -/
theorem inv_prod (P Q : (ShCat J).Ob) :
    ∃ g : (ShCat K).Hom (shProduct K ((InvF J K F hF Kc).obj P) ((InvF J K F hF Kc).obj Q)).P
      ((InvF J K F hF Kc).obj (shProduct J P Q).P),
      (ShCat K).heq ((ShCat K).comp g ((shProduct K ((InvF J K F hF Kc).obj P) ((InvF J K F hF Kc).obj Q)).pair
        ((InvF J K F hF Kc).map (shProduct J P Q).p1) ((InvF J K F hF Kc).map (shProduct J P Q).p2))) ((ShCat K).id _) := by
  refine ⟨prodN K F hF Kc P.1 Q.1, fun c ab => ⟨?_, ?_⟩⟩
  · let X := Plus K (TensP K F P.1 hF)
    refine sheaf_sep K X (plus_sheaf K (TensP K F P.1 hF) Kc (tensP_sep K F P.1 hF)) c _
      (prS_cov K F hF P.1 Q.1 ab.1 ab.2) _ _ (fun d f hf => ?_)
    exact peq_trans K _ (extA_spec K (TensP K F (prodP P.1 Q.1) hF) X (plus_sheaf K (TensP K F P.1 hF) Kc (tensP_sep K F P.1 hF))
      (compN (tensMap K F hF (shProduct J P Q).p1) (eta K (TensP K F P.1 hF))) Kc _ d f hf)
      (peq_trans K _ ((eta K (TensP K F P.1 hF)).app_eqv d (pickPr_spec K F hF Kc P.1 Q.1 ab.1 ab.2 hf).1)
        (peq_symm K _ (res_eta K ab.1 f _)))
  · let X := Plus K (TensP K F Q.1 hF)
    refine sheaf_sep K X (plus_sheaf K (TensP K F Q.1 hF) Kc (tensP_sep K F Q.1 hF)) c _
      (prS_cov K F hF P.1 Q.1 ab.1 ab.2) _ _ (fun d f hf => ?_)
    exact peq_trans K _ (extA_spec K (TensP K F (prodP P.1 Q.1) hF) X (plus_sheaf K (TensP K F Q.1 hF) Kc (tensP_sep K F Q.1 hF))
      (compN (tensMap K F hF (shProduct J P Q).p2) (eta K (TensP K F Q.1 hF))) Kc _ d f hf)
      (peq_trans K _ ((eta K (TensP K F Q.1 hF)).app_eqv d (pickPr_spec K F hF Kc P.1 Q.1 ab.1 ab.2 hf).2)
        (peq_symm K _ (res_eta K ab.2 f _)))

end Gt

end Found

#print axioms Found.Gt.prodN
#print axioms Found.Gt.inv_prod
