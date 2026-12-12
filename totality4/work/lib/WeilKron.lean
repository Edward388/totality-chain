/-
  lib/WeilKron.lean — T46 shared library: the Kronecker product of list matrices (lang/WeilLin.kron, kronV)
  in coordinates, so the flattened Kronecker theorems of lib_shared (LibKronDetGen, LibKronPowFlat, …,
  index i·m + j) apply to agent1's Weil cohomology definitions (Kuenneth, tensor products of representations).
    at_flat        entry i·m + k of l.flatMap g = entry k of g (l_i)   (all g x of length m)
    kron_eq        toF (kron A B) (i·r' + k) (j·c' + l) = A_ij · B_kl   (A is r × c, B is r' × c')
    kronV_eq       entry (j·c' + l) of kronV x y = x_j · y_l
    dims_kron      kron A B is (r·r') × (c·c')
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WeilBridge

namespace LibWeilKron
open DetChain WeilLin LibWeilBridge

section Gen
variable {α β : Type}

theorem atL_mem (d : α) : ∀ (l : List α) (i : Nat), i < l.length → atL d l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | a :: l, i + 1, h => List.Mem.tail a (atL_mem d l i (Nat.lt_of_succ_lt_succ h))

theorem idx_succ (i m k : Nat) : (i + 1) * m + k = m + (i * m + k) := by
  rw [Nat.succ_mul, Nat.add_right_comm, Nat.add_comm]

theorem at_flat (d : β) (d0 : α) (g : α → List β) (m : Nat) :
    ∀ (l : List α), (∀ x, x ∈ l → (g x).length = m) → ∀ i k, i < l.length → k < m →
      atL d (l.flatMap g) (i * m + k) = atL d (g (atL d0 l i)) k
  | [], _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, hg, 0, k, _, hk => by
    show atL d (g a ++ l.flatMap g) (0 * m + k) = atL d (g a) k
    rw [Nat.zero_mul, Nat.zero_add]
    exact at_app_l d (g a) _ k (by rw [hg a (List.Mem.head _)]; exact hk)
  | a :: l, hg, i + 1, k, hi, hk => by
    show atL d (g a ++ l.flatMap g) ((i + 1) * m + k) = atL d (g (atL d0 l i)) k
    have e := at_app_r d (g a) (l.flatMap g) (i * m + k)
    rw [hg a (List.Mem.head _)] at e
    rw [idx_succ, e]
    exact at_flat d d0 g m l (fun x hx => hg x (List.Mem.tail a hx)) i k (Nat.lt_of_succ_lt_succ hi) hk

theorem len_flat (g : α → List β) (m : Nat) :
    ∀ (l : List α), (∀ x, x ∈ l → (g x).length = m) → (l.flatMap g).length = l.length * m
  | [], _ => (Nat.zero_mul m).symm
  | a :: l, hg => by
    show (g a ++ l.flatMap g).length = (l.length + 1) * m
    rw [len_app, hg a (List.Mem.head _), len_flat g m l (fun x hx => hg x (List.Mem.tail a hx)),
      Nat.succ_mul, Nat.add_comm]

theorem mem_flat_ex (g : α → List β) : ∀ (l : List α) (y : β), y ∈ l.flatMap g → ∃ x, x ∈ l ∧ y ∈ g x
  | [], _, h => nomatch h
  | a :: l, y, h => by
    cases mem_app_or (g a) (l.flatMap g) h with
    | inl h1 => exact ⟨a, List.Mem.head _, h1⟩
    | inr h2 =>
      obtain ⟨x, hx, hy⟩ := mem_flat_ex g l y h2
      exact ⟨x, List.Mem.tail a hx, hy⟩

end Gen

section Ring
variable {S : Type} (K : CRing S)

theorem kronV_eq (x y : List S) (c c' j l : Nat) (hx : x.length = c) (hy : y.length = c')
    (hj : j < c) (hl : l < c') :
    nthD K (kronV K x y) (j * c' + l) = K.mul (nthD K x j) (nthD K y l) := by
  show nthD K (x.flatMap (fun a => y.map (fun b => K.mul a b))) (j * c' + l) = _
  rw [nthD_at, at_flat K.zero K.zero _ c' x (fun a _ => by rw [len_map]; exact hy) j l (by rw [hx]; exact hj) hl,
    at_map K.zero K.zero _ y l (by rw [hy]; exact hl), nthD_at, nthD_at]

theorem kron_eq (A B : List (List S)) (r c r' c' i j k l : Nat) (hA : Dims r c A) (hB : Dims r' c' B)
    (hi : i < r) (hk : k < r') (hj : j < c) (hl : l < c') :
    toF K (kron K A B) (i * r' + k) (j * c' + l) = K.mul (toF K A i j) (toF K B k l) := by
  have hiA : i < A.length := by rw [hA.1]; exact hi
  have hkB : k < B.length := by rw [hB.1]; exact hk
  show nthD K (atL [] (A.flatMap (fun ra => B.map (fun rb => ra.flatMap (fun x => rb.map (fun y => K.mul x y)))))
    (i * r' + k)) (j * c' + l) = _
  rw [at_flat [] [] _ r' A (fun ra _ => by rw [len_map]; exact hB.1) i k hiA hk,
    at_map [] [] _ B k hkB]
  exact kronV_eq K _ _ c c' j l (hA.2 _ (atL_mem [] A i hiA)) (hB.2 _ (atL_mem [] B k hkB)) hj hl

theorem dims_kron (A B : List (List S)) (r c r' c' : Nat) (hA : Dims r c A) (hB : Dims r' c' B) :
    Dims (r * r') (c * c') (kron K A B) := by
  refine ⟨?_, ?_⟩
  · show (A.flatMap (fun ra => B.map (fun rb => ra.flatMap (fun x => rb.map (fun y => K.mul x y))))).length = r * r'
    rw [len_flat _ r' A (fun ra _ => by rw [len_map]; exact hB.1), hA.1]
  · intro row hrow
    obtain ⟨ra, hra, hrow'⟩ := mem_flat_ex _ A row hrow
    obtain ⟨rb, hrb, e⟩ := mem_map_ex _ B row hrow'
    rw [← e]
    show (ra.flatMap (fun x => rb.map (fun y => K.mul x y))).length = c * c'
    rw [len_flat _ c' ra (fun x _ => by rw [len_map]; exact hB.2 rb hrb), hA.2 ra hra]

end Ring

end LibWeilKron

#print axioms LibWeilKron.atL_mem
#print axioms LibWeilKron.idx_succ
#print axioms LibWeilKron.at_flat
#print axioms LibWeilKron.len_flat
#print axioms LibWeilKron.mem_flat_ex
#print axioms LibWeilKron.kronV_eq
#print axioms LibWeilKron.kron_eq
#print axioms LibWeilKron.dims_kron
