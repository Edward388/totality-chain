/-
  lang/SCBProdC — SC_MAP step S11-B4c-2b: the correspondence data of a product X × Y (for B(X) ∧ B(Y) ⇒ B(X × Y)).
  For data C of X and D of Y with D.n = m + 1 (lang/SCBDef.CorrData), prodC C D m has
      n = n_X (m + 1),  P = P_X ⊗ P_Y,  d = d_X + d_Y,
      Alg κ : κ acts on the product basis as a finite sum of Kronecker products κ_X ⊗ κ_Y of algebraic factors,
      L v   = Σ_a (L_X e_a ⊗ row_a v + e_a ⊗ L_Y row_a v)          (L ⊗ 1 + 1 ⊗ L on the pure tensors of v),
      Deg i v : v is, on the basis, a finite sum of pure tensors x ⊗ y with x ∈ H^j(X), y ∈ H^j′(Y), j + j′ = i.
  The diagonal and the Lefschetz operator of the product are algebraic when they are on the factors:
      DiagAx C, DiagAx D ⇒ DiagAx (prodC C D m)     (κ_Δ ⊗ κ_Δ acts as the identity: act_kron_id)        (diag_prod)
      LAx C, LAx D, DiagAx C, DiagAx D ⇒ LAx (prodC C D m)   (κ_L ⊗ κ_Δ + κ_Δ ⊗ κ_L, lang/SCKron.act_lsum)  (lax_prod)
  Every action is computed on the pure tensors e_a ⊗ row_a v that span the product (lang/SCKronSpan.act_span).
    prodC, sum_one, sum_two, act_kron_id, diag_prod, act_kron_L, lax_prod
  Lean 4 core plus lang/SCKronSpan; proofs by hand, no axioms.
-/
import lang.SCKronSpan

namespace SCBProdC

open LibSemi LibSum SCKun SCBDef SCKron SCKronSpan

section
variable {R : Type} (K : CSemi R)

/-- **the correspondence data of X × Y** (D.n = m + 1). -/
abbrev prodC (C D : CorrData R) (m : Nat) : CorrData R where
  n := C.n * (m + 1)
  P := km K m C.P D.P
  Alg := fun κ => Exists fun l : List ((Nat → Nat → R) × (Nat → Nat → R)) =>
    (∀ p, p ∈ l → C.Alg p.1 ∧ D.Alg p.2) ∧
    ∀ v k, k < C.n * (m + 1) → act K (C.n * (m + 1)) (km K m C.P D.P) κ v k
      = sum K (fun p => act K (C.n * (m + 1)) (km K m C.P D.P) (km K m p.1 p.2) v k) l
  L := fun v i => sum K (fun a => K.add (tv K m (C.L (delta K a)) (row m v a) i) (tv K m (delta K a) (D.L (row m v a)) i))
    (rng C.n)
  Deg := fun i v => Exists fun l : List ((Nat × Nat) × ((Nat → R) × (Nat → R))) =>
    (∀ q, q ∈ l → q.1.1 + q.1.2 = i ∧ C.Deg q.1.1 q.2.1 ∧ D.Deg q.1.2 q.2.2) ∧
    ∀ k, k < C.n * (m + 1) → v k = sum K (fun q => tv K m q.2.1 q.2.2 k) l
  d := C.d + D.d

theorem add_zero' (a : R) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem sum_one {A : Type} (f : A → R) (p : A) : sum K f [p] = f p := add_zero' K (f p)

theorem sum_two {A : Type} (f : A → R) (p q : A) : sum K f [p, q] = K.add (f p) (f q) := by
  show K.add (f p) (K.add (f q) K.zero) = K.add (f p) (f q)
  rw [add_zero' K (f q)]

/-- **κ_X ⊗ κ_Y acts as the identity when κ_X and κ_Y do.** -/
theorem act_kron_id (nX m : Nat) (PX PY κX κY : Nat → Nat → R)
    (hX : ∀ v k, k < nX → act K nX PX κX v k = v k) (hY : ∀ w k, k < m + 1 → act K (m + 1) PY κY w k = w k)
    (v : Nat → R) (k : Nat) (hk : k < nX * (m + 1)) :
    act K (nX * (m + 1)) (km K m PX PY) (km K m κX κY) v k = v k := by
  rw [act_span K nX m _ _ v k, tensor_span K nX m v k hk]
  refine sum_ext K _ _ (fun a => ?_) (rng nX)
  rw [act_tensor]
  show K.mul (act K nX PX κX (delta K a) (dec m k).1) (act K (m + 1) PY κY (row m v a) (dec m k).2)
    = K.mul (delta K a (dec m k).1) (row m v a (dec m k).2)
  rw [hX _ _ (fst_lt nX m k hk), hY _ _ (Nat.lt_succ_of_le (dec_snd_le m k))]

/-- **the diagonal of X × Y is algebraic and acts as the identity.** -/
theorem diag_prod (C D : CorrData R) (m : Nat) (hm : D.n = m + 1) (hC : DiagAx K C) (hD : DiagAx K D) :
    DiagAx K (prodC K C D m) := by
  obtain ⟨κX, hXa, hX⟩ := hC
  obtain ⟨κY, hYa, hY⟩ := hD
  rw [hm] at hY
  refine ⟨km K m κX κY, ⟨[(κX, κY)], fun p hp => ?_, fun v k _ => (sum_one K (fun p : (Nat → Nat → R) × (Nat → Nat → R) =>
    act K (C.n * (m + 1)) (km K m C.P D.P) (km K m p.1 p.2) v k) (κX, κY)).symm⟩, ?_⟩
  · cases hp with
    | head => exact ⟨hXa, hYa⟩
    | tail _ h => exact nomatch h
  · intro v k hk
    exact act_kron_id K C.n m C.P D.P κX κY hX hY v k hk

/-- **L ⊗ 1 + 1 ⊗ L acts as the product Lefschetz operator.** -/
theorem act_kron_L (nX m : Nat) (PX PY κL1 κD1 κD2 κL2 : Nat → Nat → R) (L1 L2 : (Nat → R) → Nat → R)
    (hL1 : ∀ v k, k < nX → act K nX PX κL1 v k = L1 v k) (hD1 : ∀ v k, k < nX → act K nX PX κD1 v k = v k)
    (hD2 : ∀ w k, k < m + 1 → act K (m + 1) PY κD2 w k = w k)
    (hL2 : ∀ w k, k < m + 1 → act K (m + 1) PY κL2 w k = L2 w k)
    (v : Nat → R) (k : Nat) (hk : k < nX * (m + 1)) :
    act K (nX * (m + 1)) (km K m PX PY) (addM K (km K m κL1 κD2) (km K m κD1 κL2)) v k
      = sum K (fun a => K.add (tv K m (L1 (delta K a)) (row m v a) k) (tv K m (delta K a) (L2 (row m v a)) k))
          (rng nX) := by
  rw [act_span K nX m _ _ v k]
  exact sum_ext K _ _ (fun a => act_lsum K nX m PX PY κL1 κD1 κD2 κL2 L1 L2 hL1 hD1 hD2 hL2 (delta K a) (row m v a) k
    (fst_lt nX m k hk) (Nat.lt_succ_of_le (dec_snd_le m k))) (rng nX)

/-- **the Lefschetz operator of X × Y is algebraic.** -/
theorem lax_prod (C D : CorrData R) (m : Nat) (hm : D.n = m + 1) (hLC : LAx K C) (hLD : LAx K D)
    (hC : DiagAx K C) (hD : DiagAx K D) : LAx K (prodC K C D m) := by
  obtain ⟨κL1, hL1a, hL1⟩ := hLC
  obtain ⟨κL2, hL2a, hL2⟩ := hLD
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
    exact act_kron_L K C.n m C.P D.P κL1 κD1 κD2 κL2 C.L D.L hL1 hD1 hD2 hL2 v k hk

end

end SCBProdC

#print axioms SCBProdC.prodC
#print axioms SCBProdC.add_zero'
#print axioms SCBProdC.sum_one
#print axioms SCBProdC.sum_two
#print axioms SCBProdC.act_kron_id
#print axioms SCBProdC.diag_prod
#print axioms SCBProdC.act_kron_L
#print axioms SCBProdC.lax_prod
