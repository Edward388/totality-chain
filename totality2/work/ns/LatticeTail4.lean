/-
  ns/LatticeTail4.lean — T37 cycle 1956 (goal G859c2b1, piece d): the high Agmon weight. Over an ordered field, for
  every duplicate-free list l of modes with K + 1 ≤ |k|_∞ ≤ M + 1 (K ≤ M):
    lattice_tail4   Σ_{k∈l} |k|_∞^{−4} ≤ 108·(K+1)^{−1}
  Abel identity; the shells j ≤ K are empty (cnt_below), the shells j > K telescope against v j = (max(j, K+1))^{−1}
  (LatticeSum.shell_term), and the last term is |l|·(M+1)^{−4} ≤ 27·(M+1)^{−1} (last_term').

  Lean 4 core plus ns/LatticeBound.
-/
import ns.LatticeBound

namespace LatticeTail4
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AbelCount LatticeStep LatticeSum ModeCount CubeCount
  LatticeBound

theorem ble_of_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ble_of_le a b (Nat.le_of_succ_le_succ h)

theorem cnt_below (j : Nat) : ∀ (L : List Nat), (∀ n, n ∈ L → j < n) → cnt L j = 0
  | [], _ => rfl
  | n :: L, h => by
    have hb : Nat.ble n j = false := AbelCount.ble_false (h n (List.Mem.head _))
    show cond (Nat.ble n j) (cnt L j + 1) (cnt L j) = 0
    rw [hb]; exact cnt_below j L (fun x hx => h x (List.Mem.tail _ hx))

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def v (Kc : Nat) (j : Nat) : R := cond (Nat.ble j Kc) (iv K inv (Kc + 1)) (iv K inv j)

theorem v_low (Kc j : Nat) (h : j ≤ Kc) : v K inv Kc j = iv K inv (Kc + 1) := by
  unfold v; rw [ble_of_le j Kc h]; rfl

theorem v_high (Kc j : Nat) (h : Kc < j) : v K inv Kc j = iv K inv j := by
  unfold v; rw [AbelCount.ble_false h]; rfl

include mul_inv h10 in
theorem last_term' (M c : Nat) (hc : c ≤ (2 * (M + 1) + 1) * ((2 * (M + 1) + 1) * (2 * (M + 1) + 1))) :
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
  generalize castN K (M + 1) = A at hA m0 ⊢
  have p4n : O.nn (p4 K iA) := by unfold p4; exact O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)
  have s1 := le_mul_nn K O.toCone _ _ _ p4n m0
  rw [K.mul_comm (p4 K iA), K.mul_comm (p4 K iA)] at s1
  have e : K.mul (K.mul (castN K 27) (K.mul (K.mul A A) A)) (p4 K iA) = K.mul (castN K 27) iA := by
    have : K.mul (K.mul (castN K 27) (K.mul (K.mul A A) A)) (p4 K iA)
        = K.mul (K.mul (castN K 27) (K.mul (K.mul (K.mul A iA) (K.mul A iA)) (K.mul A iA))) iA := by unfold p4; lib_ring
    rw [this, hA]; lib_ring
  rw [e] at s1
  exact s1

include mul_inv h10 in
theorem lattice_tail4 (l : List Mode) (hd : List.Pairwise (fun a b => a ≠ b) l) (Kc M : Nat) (hKM : Kc ≤ M)
    (h1 : ∀ k, k ∈ l → Kc + 1 ≤ nrm k) (hM : ∀ k, k ∈ l → nrm k ≤ M + 1) :
    Le K O.toCone (lsumN K (f4 K inv) (norms l)) (K.mul (castN K 108) (iv K inv (Kc + 1))) := by
  have hb : ∀ n, n ∈ norms l → n ≤ M + 1 := fun n hn => by
    have ⟨k, hk, e⟩ := mem_norms n l hn
    rw [e]; exact hM k hk
  have h1' : ∀ n, n ∈ norms l → Kc + 1 ≤ n := fun n hn => by
    have ⟨k, hk, e⟩ := mem_norms n l hn
    rw [e]; exact h1 k hk
  rw [abel_list K (f4 K inv) (M + 1) (norms l) hb]
  have term : ∀ j, Le K O.toCone (K.mul (castN K (cnt (norms l) j)) (gd K (f4 K inv) j))
      (K.mul (castN K 108) (K.add (v K inv Kc j) (K.neg (v K inv Kc (j + 1))))) := by
    intro j
    by_cases hj : j ≤ Kc
    · rw [cnt_below j (norms l) (fun n hn => Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hj) (h1' n hn)),
        v_low K inv Kc j hj]
      have e : v K inv Kc (j + 1) = iv K inv (Kc + 1) := by
        by_cases hj' : j + 1 ≤ Kc
        · exact v_low K inv Kc (j + 1) hj'
        · have e1 : j + 1 = Kc + 1 := Nat.le_antisymm (Nat.succ_le_succ hj) (Nat.gt_of_not_le hj')
          rw [e1]; exact v_high K inv Kc (Kc + 1) (Nat.lt_succ_self Kc)
      rw [e]
      refine ⟨K.zero, O.nn_zero, ?_⟩
      show K.add (K.mul K.zero (gd K (f4 K inv) j)) K.zero
        = K.mul (castN K 108) (K.add (iv K inv (Kc + 1)) (K.neg (iv K inv (Kc + 1))))
      lib_ring
    · have hlt : Kc < j := Nat.gt_of_not_le hj
      cases j with
      | zero => exact absurd hlt (Nat.not_lt_zero Kc)
      | succ i =>
        rw [v_high K inv Kc (i + 1) hlt, v_high K inv Kc (i + 1 + 1) (Nat.lt_succ_of_lt hlt)]
        exact shell_term K O inv mul_inv h10 (norms l) i (cnt_cube l hd (i + 1))
  have hs := sum_le K O.toCone _ _ term (M + 1)
  rw [sumN_mul_left, telescope] at hs
  have hlen : (norms l).length = cnt (norms l) (M + 1) := (cnt_all (M + 1) (norms l) hb).symm
  have T := last_term' K O inv mul_inv h10 M (norms l).length (by rw [hlen]; exact cnt_cube l hd (M + 1))
  have U := le_add' K O.toCone _ _ _ _ hs T
  rw [v_low K inv Kc 0 (Nat.zero_le Kc), v_high K inv Kc (M + 1) (Nat.lt_succ_of_le hKM)] at U
  refine le_trans' K O.toCone _ _ _ U ⟨K.mul (castN K 81) (iv K inv (M + 1)),
    O.nn_mul _ _ (RatModel.nn_cast K O.toCone 81) (iv_nn K O inv mul_inv h10 M), ?_⟩
  rw [show castN K 108 = K.add (castN K 81) (castN K 27) from RatModel.cast_add K 81 27]
  lib_ring

end Gen

end LatticeTail4

#print axioms LatticeTail4.ble_of_le
#print axioms LatticeTail4.cnt_below
#print axioms LatticeTail4.v_low
#print axioms LatticeTail4.v_high
#print axioms LatticeTail4.last_term'
#print axioms LatticeTail4.lattice_tail4
