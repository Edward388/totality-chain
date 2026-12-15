/-
  lang/SCBMixed — SC_MAP step S11-B4c-2c-2: operators of the two factors commute on X × Y (the hypothesis "mixed
  pairs commute" of lang/SCBProd.sl2_sum, on the product data of lang/SCBProdC). For matrices acting on the
  Kronecker product, the composite of two Kronecker actions is computed on the pure tensors e_a ⊗ row_a v:
      (A ⊗ B)(C ⊗ D) v = Σ_a (A C e_a) ⊗ (B D row_a v)                                         (act_comp)
  so if κ_X acts as f, κ_Y as g and κ_Δ as the identity on each factor, both composites (f ⊗ 1)(1 ⊗ g) and
  (1 ⊗ g)(f ⊗ 1) act as f ⊗ g (comp_lr, comp_rl), hence they commute (mixed_comm); in particular L_X ⊗ 1 commutes
  with 1 ⊗ L_Y and with 1 ⊗ Λ_Y.
    act_inner, act_comp, comp_lr, comp_rl, mixed_comm
  Lean 4 core plus lang/SCBTensor; proofs by hand, no axioms.
-/
import lang.SCBTensor

namespace SCBMixed

open LibSemi LibSum SCKun SCBDef SCKron SCKronSpan SCBTensor

section
variable {R : Type} (K : CSemi R)

/-- a Kronecker action, on the pure tensors of the vector. -/
theorem act_inner (nX m : Nat) (PX PY C D : Nat → Nat → R) (v : Nat → R) (j : Nat) :
    act K (nX * (m + 1)) (km K m PX PY) (km K m C D) v j
      = sum K (fun a => tv K m (act K nX PX C (delta K a)) (act K (m + 1) PY D (row m v a)) j) (rng nX) :=
  (act_span K nX m _ _ v j).trans
    (sum_ext K _ _ (fun a => act_tensor K nX m PX PY C D (delta K a) (row m v a) j) (rng nX))

/-- **the composite of two Kronecker actions.** -/
theorem act_comp (nX m : Nat) (PX PY A B C D : Nat → Nat → R) (v : Nat → R) (k : Nat) :
    act K (nX * (m + 1)) (km K m PX PY) (km K m A B) (act K (nX * (m + 1)) (km K m PX PY) (km K m C D) v) k
      = sum K (fun a => tv K m (act K nX PX A (act K nX PX C (delta K a)))
          (act K (m + 1) PY B (act K (m + 1) PY D (row m v a))) k) (rng nX) :=
  (act_ext_lt K (nX * (m + 1)) (km K m PX PY) (km K m A B) _
      (fun j => sum K (fun a => tv K m (act K nX PX C (delta K a)) (act K (m + 1) PY D (row m v a)) j) (rng nX))
      (fun j _ => act_inner K nX m PX PY C D v j) k).trans
    ((act_sum K (nX * (m + 1)) (km K m PX PY) (km K m A B)
      (fun a => tv K m (act K nX PX C (delta K a)) (act K (m + 1) PY D (row m v a))) (rng nX) k).trans
      (sum_ext K _ _ (fun _ => act_tensor K nX m PX PY A B _ _ k) (rng nX)))

/-- **(f ⊗ 1)(1 ⊗ g) acts as f ⊗ g.** -/
theorem comp_lr (nX m : Nat) (PX PY κX κY κD1 κD2 : Nat → Nat → R) (f g : (Nat → R) → Nat → R)
    (hX : ∀ v k, k < nX → act K nX PX κX v k = f v k) (hY : ∀ w k, k < m + 1 → act K (m + 1) PY κY w k = g w k)
    (hD1 : ∀ v k, k < nX → act K nX PX κD1 v k = v k) (hD2 : ∀ w k, k < m + 1 → act K (m + 1) PY κD2 w k = w k)
    (v : Nat → R) (k : Nat) (hk : k < nX * (m + 1)) :
    act K (nX * (m + 1)) (km K m PX PY) (km K m κX κD2) (act K (nX * (m + 1)) (km K m PX PY) (km K m κD1 κY) v) k
      = tensorOp K nX m f g v k := by
  rw [act_comp]
  refine sum_ext K _ _ (fun a => ?_) (rng nX)
  have h1 : (dec m k).1 < nX := fst_lt nX m k hk
  have h2 : (dec m k).2 < m + 1 := Nat.lt_succ_of_le (dec_snd_le m k)
  show K.mul (act K nX PX κX (act K nX PX κD1 (delta K a)) (dec m k).1)
      (act K (m + 1) PY κD2 (act K (m + 1) PY κY (row m v a)) (dec m k).2)
    = K.mul (f (delta K a) (dec m k).1) (g (row m v a) (dec m k).2)
  rw [act_ext_lt K nX PX κX (act K nX PX κD1 (delta K a)) (delta K a) (fun j hj => hD1 (delta K a) j hj),
    hX _ _ h1, hD2 _ _ h2, hY _ _ h2]

/-- **(1 ⊗ g)(f ⊗ 1) acts as f ⊗ g.** -/
theorem comp_rl (nX m : Nat) (PX PY κX κY κD1 κD2 : Nat → Nat → R) (f g : (Nat → R) → Nat → R)
    (hX : ∀ v k, k < nX → act K nX PX κX v k = f v k) (hY : ∀ w k, k < m + 1 → act K (m + 1) PY κY w k = g w k)
    (hD1 : ∀ v k, k < nX → act K nX PX κD1 v k = v k) (hD2 : ∀ w k, k < m + 1 → act K (m + 1) PY κD2 w k = w k)
    (v : Nat → R) (k : Nat) (hk : k < nX * (m + 1)) :
    act K (nX * (m + 1)) (km K m PX PY) (km K m κD1 κY) (act K (nX * (m + 1)) (km K m PX PY) (km K m κX κD2) v) k
      = tensorOp K nX m f g v k := by
  rw [act_comp]
  refine sum_ext K _ _ (fun a => ?_) (rng nX)
  have h1 : (dec m k).1 < nX := fst_lt nX m k hk
  have h2 : (dec m k).2 < m + 1 := Nat.lt_succ_of_le (dec_snd_le m k)
  show K.mul (act K nX PX κD1 (act K nX PX κX (delta K a)) (dec m k).1)
      (act K (m + 1) PY κY (act K (m + 1) PY κD2 (row m v a)) (dec m k).2)
    = K.mul (f (delta K a) (dec m k).1) (g (row m v a) (dec m k).2)
  rw [hD1 _ _ h1, hX _ _ h1,
    act_ext_lt K (m + 1) PY κY (act K (m + 1) PY κD2 (row m v a)) (row m v a) (fun j hj => hD2 (row m v a) j hj),
    hY _ _ h2]

/-- **the operators of the two factors commute on X × Y.** -/
theorem mixed_comm (nX m : Nat) (PX PY κX κY κD1 κD2 : Nat → Nat → R) (f g : (Nat → R) → Nat → R)
    (hX : ∀ v k, k < nX → act K nX PX κX v k = f v k) (hY : ∀ w k, k < m + 1 → act K (m + 1) PY κY w k = g w k)
    (hD1 : ∀ v k, k < nX → act K nX PX κD1 v k = v k) (hD2 : ∀ w k, k < m + 1 → act K (m + 1) PY κD2 w k = w k)
    (v : Nat → R) (k : Nat) (hk : k < nX * (m + 1)) :
    act K (nX * (m + 1)) (km K m PX PY) (km K m κX κD2) (act K (nX * (m + 1)) (km K m PX PY) (km K m κD1 κY) v) k
      = act K (nX * (m + 1)) (km K m PX PY) (km K m κD1 κY) (act K (nX * (m + 1)) (km K m PX PY) (km K m κX κD2) v) k :=
  (comp_lr K nX m PX PY κX κY κD1 κD2 f g hX hY hD1 hD2 v k hk).trans
    (comp_rl K nX m PX PY κX κY κD1 κD2 f g hX hY hD1 hD2 v k hk).symm

end

end SCBMixed

#print axioms SCBMixed.act_inner
#print axioms SCBMixed.act_comp
#print axioms SCBMixed.comp_lr
#print axioms SCBMixed.comp_rl
#print axioms SCBMixed.mixed_comm
