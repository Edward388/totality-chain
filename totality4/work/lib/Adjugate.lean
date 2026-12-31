/-
  lib/Adjugate.lean — T46 shared library, cycle 334 (G12): the adjugate matrix.

    adj A j k        det (A with row k replaced by the unit vector e_j)          (cofactor; no signs or minors needed)
    adj_right        i, k < n:  (A·adj A)_{ik} = [i = k]·det A
    inv_right        over a field, det A ≠ 0 ⇒ A·(det A)⁻¹ adj A = I
    adjL_left        adjL A · A = det A · I  (adjL = (adj Aᵀ)ᵀ, any ring)
    left_eq_right    L·A = I, A·R = I ⇒ L = R
    adj_left         det A invertible ⇒ adj A · A = det A · I
  (DetExpand.det_setRow_lin (linearity in row k) + DetRowOp.det_eq_rows' (two equal rows).)
  Lean 4 core only, no axioms.
-/
import lib.DetCol

namespace LibAdj
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibDetExpand LibCramerRow

variable {R : Type} (K : CRing R)

def adj (n : Nat) (A : Nat → Nat → R) : Nat → Nat → R := fun j k => det K n (setRow A k (idM K j))

/-- **(A·adj A)_{ik} = [i = k] det A.** -/
theorem adj_right (n : Nat) (A : Nat → Nat → R) (i k : Nat) (hi : i < n) (hk : k < n) :
    mmul (toSemi K) n A (adj K n A) i k = K.mul (idM K i k) (det K n A) := by
  show sum (toSemi K) (fun j => K.mul (A i j) (det K n (setRow A k (idM K j)))) (rng n) = _
  rw [← det_setRow_lin K n A (idM K) k hk (A i) n]
  have hrow : det K n (setRow A k (fun j => comb K (idM K) (A i) n j)) = det K n (setRow A k (A i)) :=
    det_ext K n _ _ (fun r c _ hc => by
      cases Nat.decEq r k with
      | isTrue e =>
        rw [e, setRow_k, setRow_k]
        show sum (toSemi K) (fun j => K.mul (A i j) (idM K j c)) (rng n) = A i c
        exact (sum_ext (toSemi K) (fun j => K.mul (A i j) (idM K j c)) (fun j => K.mul (indK (toSemi K) (decide (j = c))) (A i j))
          (fun j => K.mul_comm _ _) (rng n)).trans (pickK (toSemi K) (rng n) c (onehot_rng (toSemi K) c n hc) (fun j => A i j))
      | isFalse e => rw [setRow_o A k _ r c e, setRow_o A k _ r c e])
  rw [hrow]
  cases Nat.decEq i k with
  | isTrue e =>
    rw [e, det_ext K n (setRow A k (A k)) A (fun r c _ _ => by
      cases Nat.decEq r k with
      | isTrue e' => rw [e', setRow_k]
      | isFalse e' => rw [setRow_o A k _ r c e'])]
    show _ = K.mul (indK (toSemi K) (decide (k = k))) _
    rw [decide_eq_true rfl]; show _ = K.mul K.one _; lib_ring
  | isFalse e =>
    rw [LibDetRowOp.det_eq_rows' K n _ i k e hi hk (fun c => by rw [setRow_o A k _ i c e, setRow_k])]
    show _ = K.mul (indK (toSemi K) (decide (i = k))) _
    rw [decide_eq_false e]; show _ = K.mul K.zero _; lib_ring

/-- **Over a field: A·(d⁻¹ adj A) = I** (d = det A, d·d' = 1). -/
theorem inv_right (n : Nat) (A : Nat → Nat → R) (d' : R) (hd : K.mul (det K n A) d' = K.one) (i k : Nat) (hi : i < n) (hk : k < n) :
    mmul (toSemi K) n A (fun j k => K.mul d' (adj K n A j k)) i k = idM K i k := by
  have : mmul (toSemi K) n A (fun j k => K.mul d' (adj K n A j k)) i k = K.mul d' (mmul (toSemi K) n A (adj K n A) i k) := by
    show sum (toSemi K) (fun j => K.mul (A i j) (K.mul d' (adj K n A j k))) (rng n)
      = K.mul d' (sum (toSemi K) (fun j => K.mul (A i j) (adj K n A j k)) (rng n))
    rw [show K.mul d' (sum (toSemi K) (fun j => K.mul (A i j) (adj K n A j k)) (rng n))
      = sum (toSemi K) (fun j => K.mul d' (K.mul (A i j) (adj K n A j k))) (rng n) from mul_sum (toSemi K) _ _ _]
    apply sum_ext (toSemi K); intro j; lib_ring
  rw [this, adj_right K n A i k hi hk]
  have t : K.mul d' (K.mul (idM K i k) (det K n A)) = K.mul (idM K i k) (K.mul (det K n A) d') := by lib_ring
  rw [t, hd]; lib_ring

/-- Left adjugate: adjL A k j = adj Aᵀ j k. -/
def adjL (n : Nat) (A : Nat → Nat → R) : Nat → Nat → R := fun k j => adj K n (fun a b => A b a) j k

/-- **(adjL A · A)_{ki} = [i = k] det A.** -/
theorem adjL_left (n : Nat) (A : Nat → Nat → R) (k i : Nat) (hk : k < n) (hi : i < n) :
    mmul (toSemi K) n (adjL K n A) A k i = K.mul (idM K i k) (det K n A) := by
  have h := adj_right K n (fun a b => A b a) i k hi hk
  rw [LibDetCol.tr] at h
  rw [← h]
  show sum (toSemi K) (fun j => K.mul (adj K n (fun a b => A b a) j k) (A j i)) (rng n)
    = sum (toSemi K) (fun j => K.mul (A j i) (adj K n (fun a b => A b a) j k)) (rng n)
  exact sum_ext (toSemi K) _ _ (fun j => K.mul_comm _ _) _

theorem mmul_congr_r (n : Nat) (L X Y : Nat → Nat → R) (i k : Nat) (h : ∀ j, j < n → X j k = Y j k) :
    mmul (toSemi K) n L X i k = mmul (toSemi K) n L Y i k :=
  sum_ext_mem (toSemi K) _ _ (rng n) (fun j hj => by
    show K.mul (L i j) (X j k) = K.mul (L i j) (Y j k); rw [h j (LibBinom.mem_rng hj)])

theorem mmul_congr_l (n : Nat) (L M X : Nat → Nat → R) (i k : Nat) (h : ∀ j, j < n → L i j = M i j) :
    mmul (toSemi K) n L X i k = mmul (toSemi K) n M X i k :=
  sum_ext_mem (toSemi K) _ _ (rng n) (fun j hj => by
    show K.mul (L i j) (X j k) = K.mul (M i j) (X j k); rw [h j (LibBinom.mem_rng hj)])

/-- Left and right inverses agree: L·A = I, A·R = I ⇒ L = R (i, k < n). -/
theorem left_eq_right (n : Nat) (A L Rm : Nat → Nat → R)
    (hL : ∀ i k, i < n → k < n → mmul (toSemi K) n L A i k = idM K i k)
    (hR : ∀ i k, i < n → k < n → mmul (toSemi K) n A Rm i k = idM K i k) (i k : Nat) (hi : i < n) (hk : k < n) :
    L i k = Rm i k :=
  calc L i k = mmul (toSemi K) n L (idM K) i k := (mmul_ident_r (toSemi K) n L i hk).symm
    _ = mmul (toSemi K) n L (mmul (toSemi K) n A Rm) i k := mmul_congr_r K n L _ _ i k (fun j hj => (hR j k hj hk).symm)
    _ = mmul (toSemi K) n (mmul (toSemi K) n L A) Rm i k := (mmul_assoc (toSemi K) n L A Rm i k).symm
    _ = mmul (toSemi K) n (idM K) Rm i k := mmul_congr_l K n _ _ Rm i k (fun j hj => hL i j hi hj)
    _ = Rm i k := mmul_ident_l (toSemi K) n Rm hi k

/-- **Over a field (det A invertible): adj A · A = det A · I.** -/
theorem adj_left (n : Nat) (A : Nat → Nat → R) (d' : R) (hd : K.mul (det K n A) d' = K.one) (i k : Nat) (hi : i < n) (hk : k < n) :
    mmul (toSemi K) n (adj K n A) A i k = K.mul (idM K i k) (det K n A) := by
  have hL : ∀ i k, i < n → k < n → mmul (toSemi K) n (fun a b => K.mul d' (adjL K n A a b)) A i k = idM K i k := by
    intro i k hi hk
    have : mmul (toSemi K) n (fun a b => K.mul d' (adjL K n A a b)) A i k = K.mul d' (mmul (toSemi K) n (adjL K n A) A i k) := by
      show sum (toSemi K) (fun j => K.mul (K.mul d' (adjL K n A i j)) (A j k)) (rng n)
        = K.mul d' (sum (toSemi K) (fun j => K.mul (adjL K n A i j) (A j k)) (rng n))
      rw [show K.mul d' (sum (toSemi K) (fun j => K.mul (adjL K n A i j) (A j k)) (rng n))
        = sum (toSemi K) (fun j => K.mul d' (K.mul (adjL K n A i j) (A j k))) (rng n) from mul_sum (toSemi K) _ _ _]
      apply sum_ext (toSemi K); intro j; lib_ring
    rw [this, adjL_left K n A i k hi hk]
    have hs : idM K k i = idM K i k := by
      show indK (toSemi K) (decide (k = i)) = indK (toSemi K) (decide (i = k))
      cases Nat.decEq i k with
      | isTrue e => rw [e]
      | isFalse e => rw [decide_eq_false e, decide_eq_false (fun h => e h.symm)]
    rw [hs]
    have t : K.mul d' (K.mul (idM K i k) (det K n A)) = K.mul (idM K i k) (K.mul (det K n A) d') := by lib_ring
    rw [t, hd]; lib_ring
  have heq := left_eq_right K n A _ _ hL (fun i k hi hk => inv_right K n A d' hd i k hi hk)
  -- adj = det · (d' adj) = det · (d' adjL)
  have hadj : ∀ b, b < n → adj K n A i b = K.mul (det K n A) (K.mul d' (adjL K n A i b)) := by
    intro b hb
    rw [heq i b hi hb]
    have t : K.mul (det K n A) (K.mul d' (adj K n A i b)) = K.mul (K.mul (det K n A) d') (adj K n A i b) := by lib_ring
    rw [t, hd]; lib_ring
  rw [mmul_congr_l K n _ (fun a b => K.mul (det K n A) (K.mul d' (adjL K n A a b))) A i k hadj]
  have f : mmul (toSemi K) n (fun a b => K.mul (det K n A) (K.mul d' (adjL K n A a b))) A i k
      = K.mul (det K n A) (mmul (toSemi K) n (fun a b => K.mul d' (adjL K n A a b)) A i k) := by
    show sum (toSemi K) (fun j => K.mul (K.mul (det K n A) (K.mul d' (adjL K n A i j))) (A j k)) (rng n)
      = K.mul (det K n A) (sum (toSemi K) (fun j => K.mul (K.mul d' (adjL K n A i j)) (A j k)) (rng n))
    rw [show K.mul (det K n A) (sum (toSemi K) (fun j => K.mul (K.mul d' (adjL K n A i j)) (A j k)) (rng n))
      = sum (toSemi K) (fun j => K.mul (det K n A) (K.mul (K.mul d' (adjL K n A i j)) (A j k))) (rng n) from mul_sum (toSemi K) _ _ _]
    apply sum_ext (toSemi K); intro j; lib_ring
  rw [f, hL i k hi hk]; lib_ring

end LibAdj

#print axioms LibAdj.adj_right
#print axioms LibAdj.inv_right
#print axioms LibAdj.adjL_left
#print axioms LibAdj.left_eq_right
#print axioms LibAdj.adj_left

#print axioms LibAdj.mmul_congr_r
#print axioms LibAdj.mmul_congr_l
