/-
  lib/WeilInv.lean — T46 shared library: invertible list matrices (lang/WeilLin.IsInv, agent1's Weil cohomology ground).
    ofF n A                 the n × n list matrix of a function matrix; toF_ofF, dims_ofF (WeilLin.idM n = ofF n δ)
    list_ext, at_mem        lists of equal length with equal entries are equal
    mat_ext                 Dims r c A, Dims r c B, equal entries ⇒ A = B
    toF_mm                  entries of mm n A B are LibMat.mmul of the entries (A, B n × n)
    isInv_det               IsInv n A ⇒ det A · det B = 1 for its inverse B (so det A is a unit)
    isInv_det_ne            IsInv n A, 1 ≠ 0 ⇒ det A ≠ 0
    inv_of_det              det A · d' = 1, Dims n n A ⇒ IsInv n A   (inverse d' · adj A)
    isInv_iff_det           over a field (WeilLin.IsField): IsInv n A ↔ det A ≠ 0
    inv_unique              B A = I, A B' = I ⇒ B = B'   (inverses of list matrices are unique)
    fn_inv_mul, isInv_mm    IsInv n A, IsInv n B ⇒ IsInv n (mm n A B)   (inverse B⁻¹ A⁻¹)
  (det = LibDet.det of the entries toF; DetMul.det_mul, Adjugate.inv_right/adj_left, Matrix.mmul_assoc.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WeilBridge
import lib.Adjugate
import lib.DetMul

namespace LibWeilInv
open DetChain LibSemi LibSum LibLegSum LibMat LibWeilBridge LibDet LibAdj LibDetMul

section Gen
variable {α : Type}

theorem at_mem (d : α) : ∀ (l : List α) (i : Nat), i < l.length → atL d l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: xs, i + 1, h => List.Mem.tail _ (at_mem d xs i (Nat.lt_of_succ_lt_succ h))

theorem list_ext (d : α) : ∀ (l m : List α), l.length = m.length → (∀ j, j < l.length → atL d l j = atL d m j) → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: l, b :: m, h, he => by
    have h0 := he 0 (Nat.zero_lt_succ _)
    have hl : l.length = m.length := Nat.succ.inj h
    have t := list_ext d l m hl (fun j hj => he (j + 1) (Nat.succ_lt_succ hj))
    show a :: l = b :: m
    have h0' : a = b := h0
    rw [h0', t]

end Gen

variable {S : Type} (K : CRing S)

/-- The n × n list matrix of a function matrix. -/
def ofF (n : Nat) (A : Nat → Nat → S) : List (List S) :=
  (List.range n).map (fun i => (List.range n).map (fun j => A i j))

theorem toF_ofF (n : Nat) (A : Nat → Nat → S) (i j : Nat) (hi : i < n) (hj : j < n) :
    toF K (ofF n A) i j = A i j := by
  show WeilLin.nthD K (atL [] ((List.range n).map (fun i => (List.range n).map (fun j => A i j))) i) j = _
  rw [range_eq, at_rng_map [] _ n i hi, nthD_at, at_rng_map K.zero _ n j hj]

theorem dims_ofF (n : Nat) (A : Nat → Nat → S) : WeilLin.Dims n n (ofF n A) := by
  refine ⟨?_, ?_⟩
  · show ((List.range n).map _).length = n
    rw [len_map, range_eq, len_rng]
  · intro row hrow
    have : ∃ i, i ∈ List.range n ∧ (List.range n).map (fun j => A i j) = row := mem_map_ex _ _ row hrow
    obtain ⟨i, _, e⟩ := this
    rw [← e, len_map, range_eq, len_rng]

theorem idM_ofF (n : Nat) : WeilLin.idM K n = ofF n (fun i j => if i == j then K.one else K.zero) := rfl

theorem dims_idM (n : Nat) : WeilLin.Dims n n (WeilLin.idM K n) := dims_ofF n _

theorem mat_ext (r c : Nat) (A B : List (List S)) (hA : WeilLin.Dims r c A) (hB : WeilLin.Dims r c B)
    (h : ∀ i j, i < r → j < c → toF K A i j = toF K B i j) : A = B := by
  apply list_ext [] A B (hA.1.trans hB.1.symm)
  intro i hi
  have hiB : i < B.length := by rw [hB.1, ← hA.1]; exact hi
  have hir : i < r := by rw [← hA.1]; exact hi
  have la := hA.2 _ (at_mem [] A i hi)
  have lb := hB.2 _ (at_mem [] B i hiB)
  apply list_ext K.zero _ _ (la.trans lb.symm)
  intro j hj
  rw [← nthD_at, ← nthD_at]
  exact h i j hir (by rw [← la]; exact hj)

theorem toF_mm (n : Nat) (A B : List (List S)) (hA : WeilLin.Dims n n A) (hB : WeilLin.Dims n n B)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    toF K (WeilLin.mm K n A B) i j = mmul (toSemi K) n (toF K A) (toF K B) i j := by
  have hi' : i < A.length := by rw [hA.1]; exact hi
  exact mm_eq K n n A B i j hi' hj (hA.2 _ (at_mem [] A i hi')) hB.1

theorem toF_idM (n i j : Nat) (hi : i < n) (hj : j < n) : toF K (WeilLin.idM K n) i j = LibDet.idM K i j :=
  idM_eq K n i j hi hj

/-- A B = I (list matrices) gives the function identity on [0, n). -/
theorem fn_of_mm (n : Nat) (A B : List (List S)) (hA : WeilLin.Dims n n A) (hB : WeilLin.Dims n n B)
    (h : WeilLin.mm K n A B = WeilLin.idM K n) (i j : Nat) (hi : i < n) (hj : j < n) :
    mmul (toSemi K) n (toF K A) (toF K B) i j = LibDet.idM K i j := by
  rw [← toF_mm K n A B hA hB i j hi hj, h]; exact toF_idM K n i j hi hj

/-- **An invertible list matrix has unit determinant**: det A · det B = 1 for its inverse B. -/
theorem isInv_det (n : Nat) (A B : List (List S)) (hA : WeilLin.Dims n n A) (hB : WeilLin.Dims n n B)
    (h : WeilLin.mm K n A B = WeilLin.idM K n) : K.mul (det K n (toF K A)) (det K n (toF K B)) = K.one := by
  rw [← det_mul K n (toF K A) (toF K B), ← det_ident K n]
  exact det_ext K n _ _ (fun i j hi hj => fn_of_mm K n A B hA hB h i j hi hj)

theorem isInv_det_ne (h10 : K.one ≠ K.zero) (n : Nat) (A : List (List S)) (h : WeilLin.IsInv K n A) :
    det K n (toF K A) ≠ K.zero := fun e => by
  obtain ⟨hA, B, hB, h1, _⟩ := h
  have t := isInv_det K n A B hA hB h1
  rw [e] at t
  exact h10 (t.symm.trans (by lib_ring))

/-- **Inverse from a unit determinant**: det A · d' = 1 ⇒ A is invertible, with inverse d' · adj A. -/
theorem inv_of_det (n : Nat) (A : List (List S)) (hA : WeilLin.Dims n n A) (d' : S)
    (hd : K.mul (det K n (toF K A)) d' = K.one) : WeilLin.IsInv K n A := by
  let B := ofF n (fun j k => K.mul d' (adj K n (toF K A) j k))
  have hB : WeilLin.Dims n n B := dims_ofF n _
  refine ⟨hA, B, hB, ?_, ?_⟩
  · apply mat_ext K n n _ _ (dims_mm K n n n A B hA) (dims_idM K n)
    intro i k hi hk
    rw [toF_mm K n A B hA hB i k hi hk, toF_idM K n i k hi hk]
    rw [mmul_congr_r K n (toF K A) (toF K B) (fun j k => K.mul d' (adj K n (toF K A) j k)) i k
      (fun j hj => toF_ofF K n _ j k hj hk)]
    exact inv_right K n (toF K A) d' hd i k hi hk
  · apply mat_ext K n n _ _ (dims_mm K n n n B A hB) (dims_idM K n)
    intro i k hi hk
    rw [toF_mm K n B A hB hA i k hi hk, toF_idM K n i k hi hk]
    rw [mmul_congr_l K n (toF K B) (fun j k => K.mul d' (adj K n (toF K A) j k)) (toF K A) i k
      (fun j hj => toF_ofF K n _ i j hi hj)]
    have s : mmul (toSemi K) n (fun j k => K.mul d' (adj K n (toF K A) j k)) (toF K A) i k
        = K.mul d' (mmul (toSemi K) n (adj K n (toF K A)) (toF K A) i k) := by
      show sum (toSemi K) (fun j => K.mul (K.mul d' (adj K n (toF K A) i j)) (toF K A j k)) (rng n)
        = K.mul d' (sum (toSemi K) (fun j => K.mul (adj K n (toF K A) i j) (toF K A j k)) (rng n))
      rw [show K.mul d' (sum (toSemi K) (fun j => K.mul (adj K n (toF K A) i j) (toF K A j k)) (rng n))
        = sum (toSemi K) (fun j => K.mul d' (K.mul (adj K n (toF K A) i j) (toF K A j k))) (rng n) from mul_sum (toSemi K) _ _ _]
      apply sum_ext (toSemi K); intro j; lib_ring
    rw [s, adj_left K n (toF K A) d' hd i k hi hk]
    have t : K.mul d' (K.mul (LibDet.idM K i k) (det K n (toF K A))) = K.mul (LibDet.idM K i k) (K.mul (det K n (toF K A)) d') := by
      lib_ring
    rw [t, hd]; lib_ring

/-- **Over a field, a square list matrix is invertible iff its determinant is nonzero.** -/
theorem isInv_iff_det (hK : WeilLin.IsField K) (n : Nat) (A : List (List S)) (hA : WeilLin.Dims n n A) :
    WeilLin.IsInv K n A ↔ det K n (toF K A) ≠ K.zero := by
  refine ⟨isInv_det_ne K hK.1 n A, fun h => ?_⟩
  obtain ⟨d', hd⟩ := hK.2 _ h
  exact inv_of_det K n A hA d' hd

/-- **Inverses are unique**: B A = I and A B' = I ⇒ B = B'. -/
theorem inv_unique (n : Nat) (A B B' : List (List S)) (hA : WeilLin.Dims n n A) (hB : WeilLin.Dims n n B)
    (hB' : WeilLin.Dims n n B') (h1 : WeilLin.mm K n B A = WeilLin.idM K n) (h2 : WeilLin.mm K n A B' = WeilLin.idM K n) :
    B = B' :=
  mat_ext K n n B B' hB hB' (fun i k hi hk =>
    left_eq_right K n (toF K A) (toF K B) (toF K B')
      (fun i k hi hk => fn_of_mm K n B A hB hA h1 i k hi hk)
      (fun i k hi hk => fn_of_mm K n A B' hA hB' h2 i k hi hk) i k hi hk)

/-- Function-matrix form: A A' = I, B B' = I ⇒ (A B)(B' A') = I on [0, n). -/
theorem fn_inv_mul (n : Nat) (A A' B B' : Nat → Nat → S)
    (hA : ∀ i k, i < n → k < n → mmul (toSemi K) n A A' i k = LibDet.idM K i k)
    (hB : ∀ i k, i < n → k < n → mmul (toSemi K) n B B' i k = LibDet.idM K i k)
    (i k : Nat) (hi : i < n) (hk : k < n) :
    mmul (toSemi K) n (mmul (toSemi K) n A B) (mmul (toSemi K) n B' A') i k = LibDet.idM K i k := by
  rw [mmul_assoc (toSemi K) n A B (mmul (toSemi K) n B' A') i k]
  have inner : ∀ j, j < n → mmul (toSemi K) n B (mmul (toSemi K) n B' A') j k = A' j k := fun j hj => by
    rw [← mmul_assoc (toSemi K) n B B' A' j k,
      mmul_congr_l K n (mmul (toSemi K) n B B') (LibDet.idM K) A' j k (fun l hl => hB j l hj hl)]
    exact mmul_ident_l (toSemi K) n A' hj k
  rw [mmul_congr_r K n A _ A' i k inner]
  exact hA i k hi hk

/-- **Products of invertible list matrices are invertible** (inverse B⁻¹ A⁻¹). -/
theorem isInv_mm (n : Nat) (A B : List (List S)) (hA : WeilLin.IsInv K n A) (hB : WeilLin.IsInv K n B) :
    WeilLin.IsInv K n (WeilLin.mm K n A B) := by
  obtain ⟨dA, A', dA', a1, a2⟩ := hA
  obtain ⟨dB, B', dB', b1, b2⟩ := hB
  have dAB := dims_mm K n n n A B dA
  have dBA := dims_mm K n n n B' A' dB'
  refine ⟨dAB, WeilLin.mm K n B' A', dBA, ?_, ?_⟩
  · apply mat_ext K n n _ _ (dims_mm K n n n _ _ dAB) (dims_idM K n)
    intro i k hi hk
    rw [toF_mm K n _ _ dAB dBA i k hi hk, toF_idM K n i k hi hk]
    refine (mmul_congr_l K n _ (mmul (toSemi K) n (toF K A) (toF K B)) _ i k (fun j hj => toF_mm K n A B dA dB i j hi hj)).trans ?_
    refine (mmul_congr_r K n _ _ (mmul (toSemi K) n (toF K B') (toF K A')) i k (fun j hj => toF_mm K n B' A' dB' dA' j k hj hk)).trans ?_
    exact fn_inv_mul K n _ _ _ _ (fn_of_mm K n A A' dA dA' a1) (fn_of_mm K n B B' dB dB' b1) i k hi hk
  · apply mat_ext K n n _ _ (dims_mm K n n n _ _ dBA) (dims_idM K n)
    intro i k hi hk
    rw [toF_mm K n _ _ dBA dAB i k hi hk, toF_idM K n i k hi hk]
    refine (mmul_congr_l K n _ (mmul (toSemi K) n (toF K B') (toF K A')) _ i k (fun j hj => toF_mm K n B' A' dB' dA' i j hi hj)).trans ?_
    refine (mmul_congr_r K n _ _ (mmul (toSemi K) n (toF K A) (toF K B)) i k (fun j hj => toF_mm K n A B dA dB j k hj hk)).trans ?_
    exact fn_inv_mul K n _ _ _ _ (fn_of_mm K n B' B dB' dB b2) (fn_of_mm K n A' A dA' dA a2) i k hi hk

end LibWeilInv

#print axioms LibWeilInv.at_mem
#print axioms LibWeilInv.list_ext
#print axioms LibWeilInv.toF_ofF
#print axioms LibWeilInv.dims_ofF
#print axioms LibWeilInv.idM_ofF
#print axioms LibWeilInv.dims_idM
#print axioms LibWeilInv.mat_ext
#print axioms LibWeilInv.toF_mm
#print axioms LibWeilInv.toF_idM
#print axioms LibWeilInv.fn_of_mm
#print axioms LibWeilInv.isInv_det
#print axioms LibWeilInv.isInv_det_ne
#print axioms LibWeilInv.inv_of_det
#print axioms LibWeilInv.isInv_iff_det
#print axioms LibWeilInv.inv_unique
#print axioms LibWeilInv.fn_inv_mul
#print axioms LibWeilInv.isInv_mm
