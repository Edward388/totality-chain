/-
  ym/WilsonVol — T45, G11 step 1: positivity inputs of Lad5.vol_step for weights m ≤ w ≤ 1.
    Z_ge     m^{#M} ≤ Z_M = ⟨1⟩ unnormalised, so Z_M > 0
    Ew_ge    m ≤ ⟨w_y⟩_M = Z_M(w_y)/Z_M
  Lean 4 core only, no axioms.
-/
import ym.Lad5
import ym.GapConeK

namespace WilsonVol

open YMChain LinkIntegral Seeds PosRatio HaarStr HaarPoly DupAlgH OField Volume Signed Indep Closure

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

theorem Z_ge (h1 : O.le K.zero K.one) (w : Nat → List G → R) (hwa : ∀ i, H.adm (w i)) (m : R) (hm : O.le K.zero m)
    (hm1 : O.le m K.one) (hw : ∀ k c, O.le m (w k c)) (M : List Bool) :
    O.le (pwR K m (cnt M)) (ZxH K O H w M (fun _ => K.one)) := by
  have := I_mono K O H (fun _ => pwR K m (cnt M)) (fun x => K.mul K.one (prodW K w 0 M x)) (H.adm_const _)
    (H.adm_mul _ _ (H.adm_const _) (adm_prodW K O H w hwa 0 M))
    (fun x => by rw [K.one_mul]; exact prodW_ge K O w m hm h1 hm1 hw x 0 M)
  rw [I_const] at this; exact this

theorem Z_pos (h1 : O.le K.zero K.one) (w : Nat → List G → R) (hwa : ∀ i, H.adm (w i)) (m : R)
    (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hm1 : O.le m K.one) (hw : ∀ k c, O.le m (w k c)) (M : List Bool) :
    O.le K.zero (ZxH K O H w M (fun _ => K.one)) ∧ ZxH K O H w M (fun _ => K.one) ≠ K.zero := by
  have g := Z_ge K O H h1 w hwa m hm hm1 hw M
  have pm : O.le K.zero (pwR K m (cnt M)) := AreaLower.pw_nn K O m hm h1 _
  have pne : pwR K m (cnt M) ≠ K.zero := SpecGap.pw_ne K O h1 m hm hmne (cnt M)
  refine ⟨O.le_trans _ _ _ pm g, fun e => pne (O.le_antisymm _ _ (by rw [e] at g; exact g) pm)⟩

theorem Ew_ge (h1 : O.le K.zero K.one) (w : Nat → List G → R) (hwa : ∀ i, H.adm (w i)) (m : R)
    (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hm1 : O.le m K.one) (hw : ∀ k c, O.le m (w k c)) (M : List Bool) (y : Nat) :
    O.le m (E K O F (ZxH K O H w M (w y)) (ZxH K O H w M (fun _ => K.one))) := by
  have zp := Z_pos K O H h1 w hwa m hm hmne hm1 hw M
  have hw0 : ∀ k c, O.le K.zero (w k c) := fun k c => O.le_trans _ _ _ hm (hw k c)
  have a := I_mono K O H (fun x => K.mul m (K.mul K.one (prodW K w 0 M x))) (fun x => K.mul (w y x) (prodW K w 0 M x))
    (H.adm_mul _ _ (H.adm_const _) (H.adm_mul _ _ (H.adm_const _) (adm_prodW K O H w hwa 0 M)))
    (H.adm_mul _ _ (hwa y) (adm_prodW K O H w hwa 0 M))
    (fun x => by rw [K.one_mul]; exact O.mul_le_mul_right _ _ _ (hw y x) (prodW_nn K O w h1 hw0 x 0 M))
  rw [H.I_smul _ _ (H.adm_mul _ _ (H.adm_const _) (adm_prodW K O H w hwa 0 M))] at a
  have b := O.mul_le_mul_right _ _ _ a (F.inv_pos _ zp.1 zp.2)
  have zdef : H.I (fun c => K.mul K.one (prodW K w 0 M c)) = ZxH K O H w M (fun _ => K.one) := rfl
  rw [zdef, K.mul_assoc, F.mul_inv _ zp.2, K.mul_comm m K.one, K.one_mul] at b
  exact b

end WilsonVol

#print axioms WilsonVol.Z_pos
#print axioms WilsonVol.Ew_ge
