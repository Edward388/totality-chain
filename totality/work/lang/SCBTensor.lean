/-
  lang/SCBTensor — SC_MAP step S11-B4c-2c-1: operators of the factors acting on X × Y (the algebraicity half of
  Λ_(X×Y) = Λ_X ⊗ 1 + 1 ⊗ Λ_Y in B(X) ∧ B(Y) ⇒ B(X × Y)). On the product data prodC C D m (lang/SCBProdC) the
  tensor product of two operators f on H^*(X), g on H^*(Y) acts on the pure tensors e_a ⊗ row_a v that span the
  product (lang/SCKronSpan.act_span):
      (f ⊗ g) v = Σ_a f e_a ⊗ g (row_a v)                                                         (tensorOp)
  If κ_X acts as f and κ_Y as g then κ_X ⊗ κ_Y acts as f ⊗ g (act_kron), so f ⊗ g is algebraic on X × Y when f
  and g are algebraic on X and Y (alg_tensor), and f ⊗ 1 + 1 ⊗ g is algebraic when f, g and the diagonals are
  (alg_lsum, through lang/SCBProdC.act_kron_L) — for f = Λ_X, g = Λ_Y this is the operator that the uniqueness of
  Λ on Lefschetz strings (lang/SCLamSum) identifies with Λ_(X×Y).
    tensorOp, lsumOp, act_kron, alg_tensor, alg_lsum
  Lean 4 core plus lang/SCBProdC; proofs by hand, no axioms.
-/
import lang.SCBProdC

namespace SCBTensor

open LibSemi LibSum SCKun SCBDef SCKron SCKronSpan SCBProdC

section
variable {R : Type} (K : CSemi R)

/-- the tensor product f ⊗ g of operators on the two factors. -/
def tensorOp (nX m : Nat) (f g : (Nat → R) → Nat → R) : (Nat → R) → Nat → R :=
  fun v i => sum K (fun a => tv K m (f (delta K a)) (g (row m v a)) i) (rng nX)

/-- the operator f ⊗ 1 + 1 ⊗ g. -/
def lsumOp (nX m : Nat) (f g : (Nat → R) → Nat → R) : (Nat → R) → Nat → R :=
  fun v i => sum K (fun a => K.add (tv K m (f (delta K a)) (row m v a) i) (tv K m (delta K a) (g (row m v a)) i))
    (rng nX)

/-- **κ_X ⊗ κ_Y acts as f ⊗ g.** -/
theorem act_kron (nX m : Nat) (PX PY κX κY : Nat → Nat → R) (f g : (Nat → R) → Nat → R)
    (hX : ∀ v k, k < nX → act K nX PX κX v k = f v k) (hY : ∀ w k, k < m + 1 → act K (m + 1) PY κY w k = g w k)
    (v : Nat → R) (k : Nat) (hk : k < nX * (m + 1)) :
    act K (nX * (m + 1)) (km K m PX PY) (km K m κX κY) v k = tensorOp K nX m f g v k := by
  rw [act_span K nX m _ _ v k]
  refine sum_ext K _ _ (fun a => ?_) (rng nX)
  rw [act_tensor]
  show K.mul (act K nX PX κX (delta K a) (dec m k).1) (act K (m + 1) PY κY (row m v a) (dec m k).2)
    = K.mul (f (delta K a) (dec m k).1) (g (row m v a) (dec m k).2)
  rw [hX _ _ (fst_lt nX m k hk), hY _ _ (Nat.lt_succ_of_le (dec_snd_le m k))]

/-- **the tensor product of algebraic operators is algebraic on X × Y.** -/
theorem alg_tensor (C D : CorrData R) (m : Nat) (hm : D.n = m + 1) (f g : (Nat → R) → Nat → R)
    (hf : AlgOp K C f) (hg : AlgOp K D g) : AlgOp K (prodC K C D m) (tensorOp K C.n m f g) := by
  obtain ⟨κX, hXa, hX⟩ := hf
  obtain ⟨κY, hYa, hY⟩ := hg
  rw [hm] at hY
  refine ⟨km K m κX κY, ⟨[(κX, κY)], fun p hp => ?_, fun v k _ => (sum_one K (fun p : (Nat → Nat → R) × (Nat → Nat → R) =>
    act K (C.n * (m + 1)) (km K m C.P D.P) (km K m p.1 p.2) v k) (κX, κY)).symm⟩, ?_⟩
  · cases hp with
    | head => exact ⟨hXa, hYa⟩
    | tail _ h => exact nomatch h
  · intro v k hk
    exact act_kron K C.n m C.P D.P κX κY f g hX hY v k hk

/-- **f ⊗ 1 + 1 ⊗ g is algebraic on X × Y** (f, g and the two diagonals algebraic). -/
theorem alg_lsum (C D : CorrData R) (m : Nat) (hm : D.n = m + 1) (f g : (Nat → R) → Nat → R)
    (hf : AlgOp K C f) (hg : AlgOp K D g) (hC : DiagAx K C) (hD : DiagAx K D) :
    AlgOp K (prodC K C D m) (lsumOp K C.n m f g) := by
  obtain ⟨κL1, hL1a, hL1⟩ := hf
  obtain ⟨κL2, hL2a, hL2⟩ := hg
  obtain ⟨κD1, hD1a, hD1⟩ := hC
  obtain ⟨κD2, hD2a, hD2⟩ := hD
  rw [hm] at hL2 hD2
  refine ⟨addM K (km K m κL1 κD2) (km K m κD1 κL2), ⟨[(κL1, κD2), (κD1, κL2)], fun p hp => ?_, fun v k _ => ?_⟩, ?_⟩
  · cases hp with
    | head => exact ⟨hL1a, hD2a⟩
    | tail _ h =>
      cases h with
      | head => exact ⟨hD1a, hL2a⟩
      | tail _ h' => exact nomatch h'
  · rw [act_add]
    exact (sum_two K (fun p : (Nat → Nat → R) × (Nat → Nat → R) =>
      act K (C.n * (m + 1)) (km K m C.P D.P) (km K m p.1 p.2) v k) (κL1, κD2) (κD1, κL2)).symm
  · intro v k hk
    exact act_kron_L K C.n m C.P D.P κL1 κD1 κD2 κL2 f g hL1 hD1 hD2 hL2 v k hk

end

end SCBTensor

#print axioms SCBTensor.tensorOp
#print axioms SCBTensor.lsumOp
#print axioms SCBTensor.act_kron
#print axioms SCBTensor.alg_tensor
#print axioms SCBTensor.alg_lsum
