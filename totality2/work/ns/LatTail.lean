/-
  ns/LatTail.lean — T37 goal G795cnB2-S6a (the tail of the lattice sum, a tool for the Agmon-type bound of the
  midpoint): over an ordered field, for every duplicate-free list l of modes with L < |k|_inf <= M + 1 (L <= M),
      sum over k in l of |k|_inf^(-4) <= 135 / (L + 1)                         (lattice_tail)
  uniformly in M. Same Abel summation as ns/LatticeBound.lattice_bound (shell sum 108, last term 27), started at
  the shell L + 1: the counting function vanishes below L + 1 (cnt_below), the telescoping weights are frozen at
  1/(L + 1) up to L (vt), and the last term uses 1/(M + 1) <= 1/(L + 1) (iv_mono).
    cnt_below, vt, vt_le, vt_gt, tail_term, tail_sum, inv_sub, iv_mono, last_iv, lattice_tail
  Lean 4 core plus ns/LatticeBound. Proofs by hand.
-/
import ns.LatticeBound

namespace LatTail
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AbelCount LatticeStep LatticeSum ModeCount LatticeBound
  GoodModesQ CubeCount

/-- All entries above j: the counting function at j is zero. -/
theorem cnt_below (j : Nat) : ∀ (l : List Nat), (∀ n, n ∈ l → j < n) → cnt l j = 0
  | [], _ => rfl
  | n :: l, h => by
    have hb : Nat.ble n j = false := AbelCount.ble_false (h n (List.Mem.head _))
    show cond (Nat.ble n j) (cnt l j + 1) (cnt l j) = 0
    rw [hb]
    exact cnt_below j l (fun x hx => h x (List.Mem.tail _ hx))

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- The telescoping weight frozen at 1/(L + 1) up to L. -/
def vt (L j : Nat) : R := cond (Nat.ble j L) (iv K inv (L + 1)) (iv K inv j)

theorem vt_le (L j : Nat) (h : j ≤ L) : vt K inv L j = iv K inv (L + 1) := by
  unfold vt
  rw [Nat.ble_eq_true_of_le h]
  all_goals rfl

theorem vt_gt (L j : Nat) (h : L < j) : vt K inv L j = iv K inv j := by
  unfold vt
  rw [AbelCount.ble_false h]
  all_goals rfl

include mul_inv h10 in
theorem tail_term (L : Nat) (l : List Nat) (hl : ∀ n, n ∈ l → L < n)
    (hc : ∀ j, cnt l j ≤ (2 * j + 1) * ((2 * j + 1) * (2 * j + 1))) (j : Nat) :
    Le K O.toCone (K.mul (castN K (cnt l j)) (gd K (f4 K inv) j))
      (K.mul (castN K 108) (K.add (vt K inv L j) (K.neg (vt K inv L (j + 1))))) := by
  cases Nat.lt_or_ge L j with
  | inl hlt =>
    cases j with
    | zero => exact absurd hlt (Nat.not_lt_zero L)
    | succ i =>
      rw [vt_gt K inv L (i + 1) hlt, vt_gt K inv L (i + 1 + 1) (Nat.lt_succ_of_lt hlt)]
      exact shell_term K O inv mul_inv h10 l i (hc (i + 1))
  | inr hge =>
    rw [cnt_below j l (fun n hn => Nat.lt_of_le_of_lt hge (hl n hn)), vt_le K inv L j hge]
    have e2 : vt K inv L (j + 1) = iv K inv (L + 1) := by
      cases Nat.lt_or_ge L (j + 1) with
      | inl h' =>
        have hj : j = L := Nat.le_antisymm hge (Nat.le_of_lt_succ h')
        rw [vt_gt K inv L (j + 1) h', hj]
      | inr h' => exact vt_le K inv L (j + 1) h'
    rw [e2]
    refine ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.mul K.zero (gd K (f4 K inv) j)) K.zero
      = K.mul (castN K 108) (K.add (iv K inv (L + 1)) (K.neg (iv K inv (L + 1))))
    lib_ring

include mul_inv h10 in
/-- **The shell sum from L + 1 on is at most 108 / (L + 1).** -/
theorem tail_sum (L : Nat) (l : List Nat) (hl : ∀ n, n ∈ l → L < n)
    (hc : ∀ j, cnt l j ≤ (2 * j + 1) * ((2 * j + 1) * (2 * j + 1))) (M : Nat) :
    Le K O.toCone (sumN K (fun j => K.mul (castN K (cnt l j)) (gd K (f4 K inv) j)) M)
      (K.mul (castN K 108) (iv K inv (L + 1))) := by
  have hs := sum_le K O.toCone _ _ (tail_term K O inv mul_inv h10 L l hl hc) M
  rw [sumN_mul_left, telescope] at hs
  rw [vt_le K inv L 0 (Nat.zero_le L)] at hs
  have hv : O.nn (vt K inv L M) := by
    cases Nat.lt_or_ge L M with
    | inl h' =>
      cases M with
      | zero => exact absurd h' (Nat.not_lt_zero L)
      | succ i =>
        rw [vt_gt K inv L (i + 1) h']
        exact iv_nn K O inv mul_inv h10 i
    | inr h' =>
      rw [vt_le K inv L M h']
      exact iv_nn K O inv mul_inv h10 L
  refine le_trans' K O.toCone _ _ _ hs ⟨K.mul (castN K 108) (vt K inv L M),
    O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) hv, ?_⟩
  generalize vt K inv L M = V
  lib_ring

/-- From (c + d) iA = 1 and c iL = 1: iA + iA iL d = iL. -/
theorem inv_sub (cL dN iA iL : R) (hA : K.mul (K.add cL dN) iA = K.one) (hL : K.mul cL iL = K.one) :
    K.add iA (K.mul (K.mul iA iL) dN) = iL := by
  have e1 : K.add iA (K.mul (K.mul iA iL) dN)
      = K.add (K.mul iL (K.mul (K.add cL dN) iA)) (K.mul iA (K.add K.one (K.neg (K.mul cL iL)))) := by lib_ring
  rw [e1, hA, hL]
  lib_ring

include mul_inv h10 in
/-- **1/(M + 1) <= 1/(L + 1) for L <= M.** -/
theorem iv_mono (L M : Nat) (h : L ≤ M) : Le K O.toCone (iv K inv (M + 1)) (iv K inv (L + 1)) := by
  obtain ⟨d, hd⟩ := DyadicModelZ.le_dest h
  have hM : M + 1 = (L + 1) + d := by
    rw [← hd]
    lib_nat
  have hA := iv_mul K O inv mul_inv h10 M
  have hL := iv_mul K O inv mul_inv h10 L
  have hAi := iv_nn K O inv mul_inv h10 M
  have hLi := iv_nn K O inv mul_inv h10 L
  have hc : castN K (M + 1) = K.add (castN K (L + 1)) (castN K d) := by
    rw [hM]
    exact RatModel.cast_add K (L + 1) d
  rw [hc] at hA
  exact ⟨K.mul (K.mul (iv K inv (M + 1)) (iv K inv (L + 1))) (castN K d),
    O.nn_mul _ _ (O.nn_mul _ _ hAi hLi) (RatModel.nn_cast K O.toCone d), inv_sub K _ _ _ _ hA hL⟩

include mul_inv h10 in
/-- The last Abel term: c (M+1)^(-4) <= 27 / (M + 1) when c <= (2(M+1)+1)^3. -/
theorem last_iv (M c : Nat) (hc : c ≤ (2 * (M + 1) + 1) * ((2 * (M + 1) + 1) * (2 * (M + 1) + 1))) :
    Le K O.toCone (K.mul (castN K c) (f4 K inv (M + 1))) (K.mul (castN K 27) (iv K inv (M + 1))) := by
  have hc27 := Nat.le_trans hc (cube27 (M + 1) (Nat.succ_le_succ (Nat.zero_le M)))
  have m0 := RatModel.cast_mono K O.toCone _ _ hc27
  have hA := iv_mul K O inv mul_inv h10 M
  have cR : castN K (27 * ((M + 1) * (M + 1) * (M + 1)))
      = K.mul (castN K 27) (K.mul (K.mul (castN K (M + 1)) (castN K (M + 1))) (castN K (M + 1))) := by
    rw [castN_mul K 27, castN_mul K ((M + 1) * (M + 1)), castN_mul K (M + 1) (M + 1)]
  rw [cR] at m0
  have f4e : f4 K inv (M + 1) = p4 K (iv K inv (M + 1)) := rfl
  rw [f4e]
  generalize iv K inv (M + 1) = iA at hA ⊢
  generalize castN K (M + 1) = X at hA m0
  have p4n : O.nn (p4 K iA) := by unfold p4; exact O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)
  have s1 := le_mul_nn K O.toCone _ _ _ p4n m0
  rw [K.mul_comm (p4 K iA), K.mul_comm (p4 K iA)] at s1
  have e : K.mul (K.mul (castN K 27) (K.mul (K.mul X X) X)) (p4 K iA) = K.mul (castN K 27) iA := by
    have : K.mul (K.mul (castN K 27) (K.mul (K.mul X X) X)) (p4 K iA)
        = K.mul (K.mul (castN K 27) (K.mul (K.mul (K.mul X iA) (K.mul X iA)) (K.mul X iA))) iA := by
      unfold p4
      lib_ring
    rw [this, hA]
    lib_ring
  rw [e] at s1
  exact s1

include mul_inv h10 in
/-- **The tail of the lattice sum: sum over L < |k|_inf of |k|_inf^(-4) <= 135 / (L + 1), uniformly in M.** -/
theorem lattice_tail (L : Nat) (l : List Mode) (hd : List.Pairwise (fun a b => a ≠ b) l)
    (hL : ∀ k, k ∈ l → L < nrm k) (M : Nat) (hM : ∀ k, k ∈ l → nrm k ≤ M + 1) (hLM : L ≤ M) :
    Le K O.toCone (lsumN K (f4 K inv) (norms l)) (K.mul (castN K 135) (iv K inv (L + 1))) := by
  have hb : ∀ n, n ∈ norms l → n ≤ M + 1 := fun n hn => by
    have ⟨k, hk, e⟩ := mem_norms n l hn
    rw [e]
    exact hM k hk
  have hl' : ∀ n, n ∈ norms l → L < n := fun n hn => by
    have ⟨k, hk, e⟩ := mem_norms n l hn
    rw [e]
    exact hL k hk
  rw [abel_list K (f4 K inv) (M + 1) (norms l) hb]
  have S := tail_sum K O inv mul_inv h10 L (norms l) hl' (fun j => cnt_cube l hd j) (M + 1)
  have hlen : (norms l).length = cnt (norms l) (M + 1) := (cnt_all (M + 1) (norms l) hb).symm
  have T0 := last_iv K O inv mul_inv h10 M (norms l).length (by rw [hlen]; exact cnt_cube l hd (M + 1))
  have T := le_trans' K O.toCone _ _ _ T0
    (le_mul_nn K O.toCone _ _ _ (RatModel.nn_cast K O.toCone 27) (iv_mono K O inv mul_inv h10 L M hLM))
  have U := le_add' K O.toCone _ _ _ _ S T
  have c135 : K.add (castN K 108) (castN K 27) = castN K 135 := (RatModel.cast_add K 108 27).symm
  have e : K.add (K.mul (castN K 108) (iv K inv (L + 1))) (K.mul (castN K 27) (iv K inv (L + 1)))
      = K.mul (castN K 135) (iv K inv (L + 1)) := by
    rw [← c135]
    lib_ring
  rw [e] at U
  exact U

end Gen

end LatTail

#print axioms LatTail.cnt_below
#print axioms LatTail.vt
#print axioms LatTail.vt_le
#print axioms LatTail.vt_gt
#print axioms LatTail.tail_term
#print axioms LatTail.tail_sum
#print axioms LatTail.inv_sub
#print axioms LatTail.iv_mono
#print axioms LatTail.last_iv
#print axioms LatTail.lattice_tail
