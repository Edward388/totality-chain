/-
  ym/BondTube — T45, G44 (bond-moving piece 1): the character product of two heat-tube weights stays in the product tube
  of the pure heat-kernel product: if A_j = H_j r_j, B_k = H_k r'_k with r ∈ [lo, hi], r' ∈ [lo', hi'] (lo, lo' ≥ 0), then
    lo lo' · c_n(H·H) ≤ c_n(A·B) ≤ hi hi' · c_n(H·H)   for every n.
  So bond moving moves the tube only through the pure heat-kernel product c_n(H·H). Lean 4 core only, no axioms.
-/
import ym.HeatTube

namespace BondTube

open YMChain LinkIntegral SU2Char MigdalCone HeatDec HeatTube

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem ones_tube (h1 : O.le K.zero K.one) : ∀ L, inTube K O K.one K.one (ones K L)
  | 0 => True.intro
  | L + 1 => ⟨⟨O.le_refl _, O.le_refl _⟩, ones_tube h1 L⟩

theorem len_ones : ∀ L, (ones K L).length = L
  | 0 => rfl
  | L + 1 => congrArg Nat.succ (len_ones L)

theorem hw_nn (h1 : O.le K.zero K.one) (q : R) (hq : O.le K.zero q) (m : Nat) :
    O.le K.zero (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O q hq h1 _)

theorem heatR_nn (h1 : O.le K.zero K.one) (q lo hi : R) (hq : O.le K.zero q) (hlo : O.le K.zero lo) :
    ∀ m rs, inTube K O lo hi rs → ∀ x, memL x (heatR K q m rs) → O.le K.zero x
  | _, [], _, _, hx => False.elim hx
  | m, r :: rs, h, x, hx => by
    cases hx with
    | inl e => rw [e]; exact O.mul_nonneg _ _ (hw_nn K O h1 q hq m) (O.le_trans _ _ _ hlo h.1.1)
    | inr hx => exact heatR_nn h1 q lo hi hq hlo (m + 1) rs h.2 x hx

/-- lower tube bound for a weighted sum -/
theorem dot_lo (h1 : O.le K.zero K.one) (q lo hi : R) (hq : O.le K.zero q) (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) :
    ∀ m rs, inTube K O lo hi rs →
      O.le (K.mul lo (dot K m (heatR K q m (ones K rs.length)) f)) (dot K m (heatR K q m rs) f)
  | _, [], _ => by show O.le (K.mul lo K.zero) K.zero; rw [DetChain.mul_zero]; exact O.le_refl _
  | m, r :: rs, h => by
    show O.le (K.mul lo (K.add (K.mul (K.mul (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) K.one) (f m))
        (dot K (m + 1) (heatR K q (m + 1) (ones K rs.length)) f)))
      (K.add (K.mul (K.mul (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) r) (f m)) (dot K (m + 1) (heatR K q (m + 1) rs) f))
    have ih := dot_lo h1 q lo hi hq f hf (m + 1) rs h.2
    generalize dot K (m + 1) (heatR K q (m + 1) (ones K rs.length)) f = D1 at ih ⊢
    generalize dot K (m + 1) (heatR K q (m + 1) rs) f = D2 at ih ⊢
    have hH := O.mul_nonneg _ _ (hw_nn K O h1 q hq m) (hf m)
    have s := O.mul_le_mul_right _ _ _ h.1.1 hH
    generalize K.mul (cN K (m + 1)) (pwR K q (m * (m + 2))) = H at s hH ⊢
    have e1 : K.mul lo (K.add (K.mul (K.mul H K.one) (f m)) D1) = K.add (K.mul lo (K.mul H (f m))) (K.mul lo D1) := by lib_ring
    have e2 : K.mul (K.mul H r) (f m) = K.mul r (K.mul H (f m)) := by lib_ring
    rw [e1, e2]
    exact O.add_le_add _ _ _ _ s ih

/-- upper tube bound for a weighted sum -/
theorem dot_hi (h1 : O.le K.zero K.one) (q lo hi : R) (hq : O.le K.zero q) (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) :
    ∀ m rs, inTube K O lo hi rs →
      O.le (dot K m (heatR K q m rs) f) (K.mul hi (dot K m (heatR K q m (ones K rs.length)) f))
  | _, [], _ => by show O.le K.zero (K.mul hi K.zero); rw [DetChain.mul_zero]; exact O.le_refl _
  | m, r :: rs, h => by
    show O.le (K.add (K.mul (K.mul (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) r) (f m)) (dot K (m + 1) (heatR K q (m + 1) rs) f))
      (K.mul hi (K.add (K.mul (K.mul (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) K.one) (f m))
        (dot K (m + 1) (heatR K q (m + 1) (ones K rs.length)) f)))
    have ih := dot_hi h1 q lo hi hq f hf (m + 1) rs h.2
    generalize dot K (m + 1) (heatR K q (m + 1) (ones K rs.length)) f = D1 at ih ⊢
    generalize dot K (m + 1) (heatR K q (m + 1) rs) f = D2 at ih ⊢
    have hH := O.mul_nonneg _ _ (hw_nn K O h1 q hq m) (hf m)
    have s := O.mul_le_mul_right _ _ _ h.1.2 hH
    generalize K.mul (cN K (m + 1)) (pwR K q (m * (m + 2))) = H at s hH ⊢
    have e1 : K.mul hi (K.add (K.mul (K.mul H K.one) (f m)) D1) = K.add (K.mul hi (K.mul H (f m))) (K.mul hi D1) := by lib_ring
    have e2 : K.mul (K.mul H r) (f m) = K.mul r (K.mul H (f m)) := by lib_ring
    rw [e1, e2]
    exact O.add_le_add _ _ _ _ s ih

/-- **bond-moving product, lower tube bound**: lo lo' c_n(H·H) ≤ c_n(A·B) -/
theorem cgc_lo (h1 : O.le K.zero K.one) (q lo hi lo' hi' : R) (hq : O.le K.zero q) (hlo : O.le K.zero lo)
    (hlo' : O.le K.zero lo') (rs rs' : List R) (h : inTube K O lo hi rs) (h' : inTube K O lo' hi' rs') (n : Nat) :
    O.le (K.mul (K.mul lo lo') (cgc K (heatR K q 0 (ones K rs.length)) (heatR K q 0 (ones K rs'.length)) n))
      (cgc K (heatR K q 0 rs) (heatR K q 0 rs') n) := by
  have gnn : ∀ j k, O.le K.zero (cN K (Fusion.cg j k n)) := fun j k => SU2CharExp.cN_nn K O h1 _
  have nnX := heatR_nn K O h1 q lo hi hq hlo 0 rs h
  have nnY1 := heatR_nn K O h1 q K.one K.one hq h1 0 _ (ones_tube K O h1 rs'.length)
  show O.le (K.mul (K.mul lo lo') (dot K 0 (heatR K q 0 (ones K rs.length))
      (fun j => dot K 0 (heatR K q 0 (ones K rs'.length)) (fun k => cN K (Fusion.cg j k n)))))
    (dot K 0 (heatR K q 0 rs) (fun j => dot K 0 (heatR K q 0 rs') (fun k => cN K (Fusion.cg j k n))))
  have s2 := ConeBound.dot_mono K O _ _ (fun j => dot_lo K O h1 q lo' hi' hq _ (gnn j) 0 rs' h') 0 _ nnX
  have fnn : ∀ j, O.le K.zero (K.mul lo' (dot K 0 (heatR K q 0 (ones K rs'.length)) (fun k => cN K (Fusion.cg j k n)))) :=
    fun j => O.mul_nonneg _ _ hlo' (ConeBound.dot_nn K O _ (gnn j) 0 _ nnY1)
  have s3 := dot_lo K O h1 q lo hi hq _ fnn 0 rs h
  rw [dot_fsmul] at s3
  rw [show K.mul (K.mul lo lo') (dot K 0 (heatR K q 0 (ones K rs.length))
      (fun j => dot K 0 (heatR K q 0 (ones K rs'.length)) (fun k => cN K (Fusion.cg j k n))))
    = K.mul lo (K.mul lo' (dot K 0 (heatR K q 0 (ones K rs.length))
      (fun j => dot K 0 (heatR K q 0 (ones K rs'.length)) (fun k => cN K (Fusion.cg j k n))))) from by lib_ring]
  exact O.le_trans _ _ _ s3 s2

/-- **bond-moving product, upper tube bound**: c_n(A·B) ≤ hi hi' c_n(H·H) -/
theorem cgc_hi (h1 : O.le K.zero K.one) (q lo hi lo' hi' : R) (hq : O.le K.zero q) (hlo : O.le K.zero lo)
    (hhi' : O.le K.zero hi') (rs rs' : List R) (h : inTube K O lo hi rs) (h' : inTube K O lo' hi' rs') (n : Nat) :
    O.le (cgc K (heatR K q 0 rs) (heatR K q 0 rs') n)
      (K.mul (K.mul hi hi') (cgc K (heatR K q 0 (ones K rs.length)) (heatR K q 0 (ones K rs'.length)) n)) := by
  have gnn : ∀ j k, O.le K.zero (cN K (Fusion.cg j k n)) := fun j k => SU2CharExp.cN_nn K O h1 _
  have nnX := heatR_nn K O h1 q lo hi hq hlo 0 rs h
  have nnY1 := heatR_nn K O h1 q K.one K.one hq h1 0 _ (ones_tube K O h1 rs'.length)
  show O.le (dot K 0 (heatR K q 0 rs) (fun j => dot K 0 (heatR K q 0 rs') (fun k => cN K (Fusion.cg j k n))))
    (K.mul (K.mul hi hi') (dot K 0 (heatR K q 0 (ones K rs.length))
      (fun j => dot K 0 (heatR K q 0 (ones K rs'.length)) (fun k => cN K (Fusion.cg j k n)))))
  have s2 := ConeBound.dot_mono K O _ _ (fun j => dot_hi K O h1 q lo' hi' hq _ (gnn j) 0 rs' h') 0 _ nnX
  have fnn : ∀ j, O.le K.zero (K.mul hi' (dot K 0 (heatR K q 0 (ones K rs'.length)) (fun k => cN K (Fusion.cg j k n)))) :=
    fun j => O.mul_nonneg _ _ hhi' (ConeBound.dot_nn K O _ (gnn j) 0 _ nnY1)
  have s3 := dot_hi K O h1 q lo hi hq _ fnn 0 rs h
  rw [dot_fsmul K _ hi' 0 (heatR K q 0 (ones K rs.length))] at s3
  rw [show K.mul (K.mul hi hi') (dot K 0 (heatR K q 0 (ones K rs.length))
      (fun j => dot K 0 (heatR K q 0 (ones K rs'.length)) (fun k => cN K (Fusion.cg j k n))))
    = K.mul hi (K.mul hi' (dot K 0 (heatR K q 0 (ones K rs.length))
      (fun j => dot K 0 (heatR K q 0 (ones K rs'.length)) (fun k => cN K (Fusion.cg j k n))))) from by lib_ring]
  exact O.le_trans _ _ _ s2 s3

end BondTube

#print axioms BondTube.ones_tube
#print axioms BondTube.heatR_nn
#print axioms BondTube.dot_lo
#print axioms BondTube.dot_hi
#print axioms BondTube.cgc_lo
#print axioms BondTube.cgc_hi
