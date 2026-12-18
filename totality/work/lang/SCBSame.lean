/-
  lang/SCBSame — SC_MAP step S11-B4c-2c-3: operators of the same factor compose on X × Y as on the factor (toward
  the sl2 triples (L_X ⊗ 1, h_X ⊗ 1, Λ_X ⊗ 1) on the product data of lang/SCBProdC). With the composite of two
  Kronecker actions of lang/SCBMixed.act_comp: if κ_X acts as f, κ_X′ as f′ and κ_Δ as the identity on Y, then
      (κ_X ⊗ κ_Δ)(κ_X′ ⊗ κ_Δ)  acts as  (f ∘ f′) ⊗ 1                                              (comp_ll)
  and symmetrically on the Y side (comp_rr): composites of operators of one factor are the operators of the
  composite, so relations among L_X, h_X, Λ_X carry over to the product.
    comp_ll, comp_rr
  Lean 4 core plus lang/SCBMixed; proofs by hand, no axioms.
-/
import lang.SCBMixed

namespace SCBSame

open LibSemi LibSum SCKun SCBDef SCKron SCKronSpan SCBTensor

section
variable {R : Type} (K : CSemi R)

/-- **(f ⊗ 1)(f′ ⊗ 1) acts as (f ∘ f′) ⊗ 1.** -/
theorem comp_ll (nX m : Nat) (PX PY κX κX' κD1 κD2 : Nat → Nat → R) (f f' : (Nat → R) → Nat → R)
    (hX : ∀ v k, k < nX → act K nX PX κX v k = f v k) (hX' : ∀ v k, k < nX → act K nX PX κX' v k = f' v k)
    (hD1 : ∀ w k, k < m + 1 → act K (m + 1) PY κD1 w k = w k) (hD2 : ∀ w k, k < m + 1 → act K (m + 1) PY κD2 w k = w k)
    (v : Nat → R) (k : Nat) (hk : k < nX * (m + 1)) :
    act K (nX * (m + 1)) (km K m PX PY) (km K m κX κD1) (act K (nX * (m + 1)) (km K m PX PY) (km K m κX' κD2) v) k
      = tensorOp K nX m (fun u => f (f' u)) (fun w => w) v k := by
  rw [SCBMixed.act_comp]
  refine sum_ext K _ _ (fun a => ?_) (rng nX)
  have h1 : (dec m k).1 < nX := fst_lt nX m k hk
  have h2 : (dec m k).2 < m + 1 := Nat.lt_succ_of_le (dec_snd_le m k)
  show K.mul (act K nX PX κX (act K nX PX κX' (delta K a)) (dec m k).1)
      (act K (m + 1) PY κD1 (act K (m + 1) PY κD2 (row m v a)) (dec m k).2)
    = K.mul (f (f' (delta K a)) (dec m k).1) (row m v a (dec m k).2)
  rw [act_ext_lt K nX PX κX (act K nX PX κX' (delta K a)) (f' (delta K a)) (fun j hj => hX' (delta K a) j hj),
    hX _ _ h1,
    act_ext_lt K (m + 1) PY κD1 (act K (m + 1) PY κD2 (row m v a)) (row m v a) (fun j hj => hD2 (row m v a) j hj),
    hD1 _ _ h2]

/-- **(1 ⊗ g)(1 ⊗ g′) acts as 1 ⊗ (g ∘ g′).** -/
theorem comp_rr (nX m : Nat) (PX PY κY κY' κD1 κD2 : Nat → Nat → R) (g g' : (Nat → R) → Nat → R)
    (hY : ∀ w k, k < m + 1 → act K (m + 1) PY κY w k = g w k) (hY' : ∀ w k, k < m + 1 → act K (m + 1) PY κY' w k = g' w k)
    (hD1 : ∀ v k, k < nX → act K nX PX κD1 v k = v k) (hD2 : ∀ v k, k < nX → act K nX PX κD2 v k = v k)
    (v : Nat → R) (k : Nat) (hk : k < nX * (m + 1)) :
    act K (nX * (m + 1)) (km K m PX PY) (km K m κD1 κY) (act K (nX * (m + 1)) (km K m PX PY) (km K m κD2 κY') v) k
      = tensorOp K nX m (fun u => u) (fun w => g (g' w)) v k := by
  rw [SCBMixed.act_comp]
  refine sum_ext K _ _ (fun a => ?_) (rng nX)
  have h1 : (dec m k).1 < nX := fst_lt nX m k hk
  have h2 : (dec m k).2 < m + 1 := Nat.lt_succ_of_le (dec_snd_le m k)
  show K.mul (act K nX PX κD1 (act K nX PX κD2 (delta K a)) (dec m k).1)
      (act K (m + 1) PY κY (act K (m + 1) PY κY' (row m v a)) (dec m k).2)
    = K.mul (delta K a (dec m k).1) (g (g' (row m v a)) (dec m k).2)
  rw [act_ext_lt K nX PX κD1 (act K nX PX κD2 (delta K a)) (delta K a) (fun j hj => hD2 (delta K a) j hj),
    hD1 _ _ h1,
    act_ext_lt K (m + 1) PY κY (act K (m + 1) PY κY' (row m v a)) (g' (row m v a)) (fun j hj => hY' (row m v a) j hj),
    hY _ _ h2]

end

end SCBSame

#print axioms SCBSame.comp_ll
#print axioms SCBSame.comp_rr
