/-
  lang/SCBLamXY — SC_MAP step S11-B4c-2h: the Lefschetz Λ of X × Y is algebraic when Λ_X and Λ_Y are (hard
  Lefschetz for X × Y a hypothesis, no sorry). On the product data prodC C D m (lang/SCBProdC) the algebraic
  correspondences are closed under sums without any hypothesis: the Kronecker lists of two sums are concatenated
  (prod_add, through lib/Sum.sum_append and lang/SCKronSpan.mem_app). So the sum step of lang/SCBLamRes needs only this closure
  (algOp_add', algRes_add'). With the diagonals of X and Y acting as the identity, Λ_X ⊗ 1 and 1 ⊗ Λ_Y are
  algebraic on X × Y (alg_left, alg_right; lang/SCBTensor.alg_tensor), and by lang/SCBLamProd.lam_prod_alg the
  Lefschetz Λ of L_X ⊗ 1 + 1 ⊗ L_Y is algebraic (lam_alg_xy).
    prod_add, algOp_add', algRes_add', alg_left, alg_right, lam_alg_xy
  Lean 4 core plus lang/SCBLamRes, lang/SCBTensor; proofs by hand, no axioms.
-/
import lang.SCBLamRes
import lang.SCBTensor

namespace SCBLamXY

open LibSemi LibSum SCKun SCBDef SCKron SCKronSpan SCBProdC SCBTensor SCBLamHL SCBLamAll SCBLamProd SCBLamRes

section
variable {R : Type} (K : CSemi R)

/-- **on X × Y the algebraic correspondences are closed under sums.** -/
theorem prod_add (C D : CorrData R) (m : Nat) (A B : Nat → Nat → R) (hA : (prodC K C D m).Alg A)
    (hB : (prodC K C D m).Alg B) : (prodC K C D m).Alg (addM K A B) := by
  obtain ⟨la, ha, ea⟩ := hA
  obtain ⟨lb, hb, eb⟩ := hB
  refine ⟨la ++ lb, fun p hp => (SCKronSpan.mem_app p la lb hp).elim (ha p) (hb p), fun v k hk => ?_⟩
  rw [act_add, ea v k hk, eb v k hk, sum_append]

/-- sums of algebraic operators, from the closure under sums alone. -/
theorem algOp_add' (C : CorrData R) (hcl : ∀ A B, C.Alg A → C.Alg B → C.Alg (addM K A B))
    (f g : (Nat → R) → Nat → R) (hf : AlgOp K C f) (hg : AlgOp K C g) :
    AlgOp K C (fun v k => K.add (f v k) (g v k)) := by
  obtain ⟨A, hA, eA⟩ := hf
  obtain ⟨B, hB, eB⟩ := hg
  refine ⟨addM K A B, hcl A B hA hB, fun v k hk => ?_⟩
  rw [act_add, eA v k hk, eB v k hk]

end

section
variable (K : CSemi Int)

theorem algRes_add' (C : CorrData Int) (hcl : ∀ A B, C.Alg A → C.Alg B → C.Alg (addM K A B))
    (hadd : ∀ a b : Int, K.add a b = a + b)
    (F G : ({k : Nat // k < C.n} → Int) → {k : Nat // k < C.n} → Int) (hF : AlgRes K C F) (hG : AlgRes K C G) :
    AlgRes K C (addOp F G) := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨g, hg, eg⟩ := hG
  refine ⟨fun v k => K.add (f v k) (g v k), algOp_add' K C hcl f g hf hg, fun v i => ?_⟩
  show F v i + G v i = K.add (f (ext0 C.n v) i.1) (g (ext0 C.n v) i.1)
  rw [hadd, ef v i, eg v i]
  rfl

/-- **Λ_X ⊗ 1 is algebraic on X × Y.** -/
theorem alg_left (C D : CorrData Int) (m : Nat) (hm : D.n = m + 1) (f : (Nat → Int) → Nat → Int)
    (hf : AlgOp K C f) (hD : DiagAx K D) :
    AlgRes K (prodC K C D m) (res (C.n * (m + 1)) (tensorOp K C.n m f (fun w => w))) :=
  ⟨tensorOp K C.n m f (fun w => w), alg_tensor K C D m hm f (fun w => w) hf hD, fun _ _ => rfl⟩

/-- **1 ⊗ Λ_Y is algebraic on X × Y.** -/
theorem alg_right (C D : CorrData Int) (m : Nat) (hm : D.n = m + 1) (g : (Nat → Int) → Nat → Int)
    (hC : DiagAx K C) (hg : AlgOp K D g) :
    AlgRes K (prodC K C D m) (res (C.n * (m + 1)) (tensorOp K C.n m (fun w => w) g)) :=
  ⟨tensorOp K C.n m (fun w => w) g, alg_tensor K C D m hm (fun w => w) g hC hg, fun _ _ => rfl⟩

/-- **the Lefschetz Λ of X × Y is algebraic when Λ_X and Λ_Y are** (hard Lefschetz for X × Y a hypothesis). -/
theorem lam_alg_xy (C D : CorrData Int) (m : Nat) (hm : D.n = m + 1) (hadd : ∀ a b : Int, K.add a b = a + b)
    (hDC : DiagAx K C) (hDD : DiagAx K D) (ΛX ΛY : (Nat → Int) → Nat → Int) (aX : AlgOp K C ΛX)
    (aY : AlgOp K D ΛY)
    (wt : {k : Nat // k < (prodC K C D m).n} → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N)
    (L1 L2 Λ1 Λ2 H1 H2 Λ : ({k : Nat // k < (prodC K C D m).n} → Int) → {k : Nat // k < (prodC K C D m).n} → Int)
    (e1 : ∀ v i, res (C.n * (m + 1)) (tensorOp K C.n m ΛX (fun w => w)) v i = Λ1 v i)
    (e2 : ∀ v i, res (C.n * (m + 1)) (tensorOp K C.n m (fun w => w) ΛY) v i = Λ2 v i)
    (hL1 : Lin L1) (hL2 : Lin L2) (hΛ1 : Lin Λ1) (hΛ2 : Lin Λ2) (hΛ : Lin Λ)
    (hLw : ∀ e v, Hom wt e v → Hom wt (e + 2) (addOp L1 L2 v))
    (hw1 : ∀ e v, Hom wt (e + 2) v → Hom wt e (Λ1 v))
    (hw2 : ∀ e v, Hom wt (e + 2) v → Hom wt e (Λ2 v))
    (hw : ∀ e v, Hom wt (e + 2) v → Hom wt e (Λ v))
    (h01 : ∀ v, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ1 v))
    (h02 : ∀ v, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ2 v))
    (h0 : ∀ v, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ v))
    (hc1 : ∀ v i, L1 (Λ1 v) i - Λ1 (L1 v) i = H1 v i) (hc2 : ∀ v i, L2 (Λ2 v) i - Λ2 (L2 v) i = H2 v i)
    (m1 : ∀ v i, L1 (Λ2 v) i = Λ2 (L1 v) i) (m2 : ∀ v i, L2 (Λ1 v) i = Λ1 (L2 v) i)
    (hc : ∀ v i, addOp L1 L2 (Λ v) i - Λ (addOp L1 L2 v) i = addOp H1 H2 v i)
    (inj : ∀ a k, a + k = N → ∀ v, Hom wt a v → Z (it (addOp L1 L2) k v) → Z v)
    (surj : ∀ a k, a + k = N → ∀ y, Hom wt (a + k + k) y →
      Exists fun u => Hom wt a u ∧ PEq (it (addOp L1 L2) k u) y) :
    AlgRes K (prodC K C D m) Λ :=
  lam_prod_alg wt N hbd L1 L2 Λ1 Λ2 H1 H2 Λ hL1 hL2 hΛ1 hΛ2 hΛ hLw hw1 hw2 hw h01 h02 h0 hc1 hc2 m1 m2 hc inj surj
    (AlgRes K (prodC K C D m)) (algRes_ext K (prodC K C D m))
    (algRes_add' K (prodC K C D m) (prod_add K C D m) hadd Λ1 Λ2
      (algRes_ext K (prodC K C D m) _ _ e1 (alg_left K C D m hm ΛX aX hDD))
      (algRes_ext K (prodC K C D m) _ _ e2 (alg_right K C D m hm ΛY hDC aY)))

end

end SCBLamXY

#print axioms SCBLamXY.prod_add
#print axioms SCBLamXY.algOp_add'
#print axioms SCBLamXY.algRes_add'
#print axioms SCBLamXY.alg_left
#print axioms SCBLamXY.alg_right
#print axioms SCBLamXY.lam_alg_xy
