/-
  lib/DetSel.lean — T46 shared library, cycle 309 (G2b-2): determinant of a row-selected matrix.

    selR B l          row i is row l_i of B
    search_desc       either all neighbours increase, or l_{i+1} ≤ l_i for some i
    det_sel           |l| = n, values < n ⇒ det (selR B l) = det (selR I l) · det B       (I = idM)
  (equal neighbours ⇒ both 0 (DetAlt3.det_adj_eq), descent ⇒ swapping changes only the sign of both (det_swap_adj), all increasing ⇒ identity (incr_id); induction on wsum fuel.)
  Lean 4 core only, no axioms.
-/
import lib.DetPermList
import lib.DetAlt3

namespace LibDetSel
open DetChain LibRing LibSum LibSemi LibDet LibDetExpand LibDetPermList LibDetAlt3

theorem mem_swap {x : Nat} : ∀ (l : List Nat) (i : Nat), x ∈ swapAt l i → x ∈ l
  | [], _, h => h
  | [_], _, h => h
  | a :: b :: l, 0, h => by
    cases h with
    | head => exact .tail _ (.head _)
    | tail _ h' =>
      cases h' with
      | head => exact .head _
      | tail _ h'' => exact .tail _ (.tail _ h'')
  | a :: b :: l, i + 1, h => by
    cases h with
    | head => exact .head _
    | tail _ h' => exact .tail _ (mem_swap (b :: l) i h')

theorem search_desc (l : List Nat) : ∀ N, (∀ i, i + 1 < N → nth l i < nth l (i + 1)) ∨ (∃ i, i + 1 < N ∧ nth l (i + 1) ≤ nth l i)
  | 0 => Or.inl (fun i h => absurd h (Nat.not_lt_zero _))
  | N + 1 => by
    cases search_desc l N with
    | inr h => obtain ⟨i, hi, e⟩ := h; exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, e⟩
    | inl h =>
      cases N with
      | zero => exact Or.inl (fun i hi => absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero _))
      | succ M =>
        cases Nat.lt_or_ge (nth l M) (nth l (M + 1)) with
        | inl lt =>
          exact Or.inl (fun i hi => by
            cases Nat.lt_or_ge (i + 1) (M + 1) with
            | inl h2 => exact h i h2
            | inr h2 =>
              have : i = M := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.le_of_succ_le_succ h2)
              rw [this]; exact lt)
        | inr ge => exact Or.inr ⟨M, Nat.lt_succ_self _, ge⟩

variable {R : Type} (K : CRing R)

def selR (B : Nat → Nat → R) (l : List Nat) : Nat → Nat → R := fun i j => B (nth l i) j

theorem sel_swap (B : Nat → Nat → R) (l : List Nat) (i : Nat) (hi : i + 1 < l.length) (n : Nat) :
    det K n (selR B l) = det K n (setR (selR B (swapAt l i)) i (selR B (swapAt l i) (i + 1)) (selR B (swapAt l i) i)) :=
  det_ext K n _ _ (fun r j _ _ => by
    cases Nat.decEq r i with
    | isTrue e => rw [e, setR_i]; show B (nth l i) j = B (nth (swapAt l i) (i + 1)) j; rw [nth_swap_i1 l i hi]
    | isFalse e =>
      cases Nat.decEq r (i + 1) with
      | isTrue e' => rw [e', setR_i1]; show B (nth l (i + 1)) j = B (nth (swapAt l i) i) j; rw [nth_swap_i l i hi]
      | isFalse e' =>
        unfold setR; rw [LibDetAlt.beq_ne e, LibDetAlt.beq_ne e']
        show B (nth l r) j = B (nth (swapAt l i) r) j; rw [nth_swap_o l i r e e'])

/-- **Determinant of a row-selected matrix.** -/
theorem det_sel (n : Nat) (B : Nat → Nat → R) : ∀ (f : Nat) (l : List Nat), l.length = n → (∀ x, x ∈ l → x < n) →
    n * n * n < wsum l 0 + f → det K n (selR B l) = K.mul (det K n (selR (idM K) l)) (det K n B)
  | 0, l, hl, hv, hf => by
    exfalso
    have := wsum_le n l 0 hv
    rw [hl, show (0 + n) * n * n = n * n * n by lib_nat] at this
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hf (by show wsum l 0 + 0 ≤ n * n * n; exact this))
  | f + 1, l, hl, hv, hf => by
    cases search_desc l n with
    | inl hinc =>
      have hid := incr_id n l hl hv hinc
      rw [det_ext K n (selR B l) B (fun i j hi _ => by show B (nth l i) j = B i j; rw [hid i hi]),
        det_ext K n (selR (idM K) l) (idM K) (fun i j hi _ => by show idM K (nth l i) j = idM K i j; rw [hid i hi]),
        det_ident]
      lib_ring
    | inr hd =>
      obtain ⟨i, hi, hle⟩ := hd
      cases Nat.eq_or_lt_of_le hle with
      | inl e =>
        have z1 : det K n (selR B l) = K.zero := det_adj_eq K n _ i hi (fun j => by show B _ j = B _ j; rw [e])
        have z2 : det K n (selR (idM K) l) = K.zero := det_adj_eq K n _ i hi (fun j => by show idM K _ j = idM K _ j; rw [e])
        rw [z1, z2]; lib_ring
      | inr lt =>
        have hl2 : (swapAt l i).length = n := by rw [len_swap]; exact hl
        have hil : i + 1 < l.length := by rw [hl]; exact hi
        have hw : wsum (swapAt l i) 0 + nth l (i + 1) = wsum l 0 + nth l i := wsum_swap l i 0 hil
        have hf' : n * n * n < wsum (swapAt l i) 0 + f := by
          have : wsum l 0 + 1 ≤ wsum (swapAt l i) 0 := by
            apply LibQuartHasse.le_cancel_l (nth l (i + 1))
            rw [show nth l (i + 1) + (wsum l 0 + 1) = wsum l 0 + (nth l (i + 1) + 1) by lib_nat,
              show nth l (i + 1) + wsum (swapAt l i) 0 = wsum l 0 + nth l i by rw [← hw]; lib_nat]
            exact Nat.add_le_add_left lt _
          exact Nat.lt_of_lt_of_le hf (by
            show wsum l 0 + (f + 1) ≤ wsum (swapAt l i) 0 + f
            rw [show wsum l 0 + (f + 1) = (wsum l 0 + 1) + f by lib_nat]; exact Nat.add_le_add_right this f)
        have ih := det_sel n B f (swapAt l i) hl2 (fun x hx => hv x (mem_swap l i hx)) hf'
        have hB := sel_swap K B l i hil n
        have hI := sel_swap K (idM K) l i hil n
        rw [det_swap_adj K _ n i hi] at hB hI
        rw [hB, hI, ih]; lib_ring

end LibDetSel

#print axioms LibDetSel.search_desc
#print axioms LibDetSel.det_sel

#print axioms LibDetSel.mem_swap
#print axioms LibDetSel.sel_swap
