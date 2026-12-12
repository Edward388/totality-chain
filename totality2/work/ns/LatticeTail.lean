/-
  ns/LatticeTail.lean — T37 cycle 987 (goal G648, piece a): the tail of the lattice sum. Over an ordered field, for a
  duplicate-free list l of modes k ∈ ℤ³ with R + 1 ≤ |k|_∞ ≤ M + 1:
    lattice_tail   Σ_{k∈l} |k|_∞^{−4} ≤ 135 / (R + 1),
  uniformly in M. Same Abel route as LatticeBound: the shells j ≤ R are empty, the shells j > R telescope to
  108·(R+1)^{−1}, and the last Abel term is ≤ 27·(M+1)^{−1} ≤ 27·(R+1)^{−1}. This is the high-frequency half of the
  cutoff argument for the large-data enstrophy step (‖u‖_∞ split at |k|_∞ = R).

  Lean 4 core plus ns/LatticeBound, ns/LatticeSum, ns/AbelCount, ns/EnstGlobal (le_of_mul_le).
-/
import ns.LatticeBound
import ns.EnstGlobal

namespace LatticeTail
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AbelCount LatticeStep LatticeSum ModeCount CubeCount
  LatticeBound GoodModesQ

theorem cnt_zero_below (R : Nat) : ∀ (L : List Nat), (∀ n, n ∈ L → R + 1 ≤ n) → ∀ j, j ≤ R → cnt L j = 0
  | [], _, _, _ => rfl
  | n :: L, h, j, hj => by
    have hn : j < n := Nat.lt_of_le_of_lt hj (h n (List.Mem.head _))
    show cond (Nat.ble n j) (cnt L j + 1) (cnt L j) = 0
    rw [AbelCount.ble_false hn]
    exact cnt_zero_below R L (fun x hx => h x (List.Mem.tail _ hx)) j hj

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- 1/(n+1) is antitone -/
theorem iv_anti (a b : Nat) (h : a ≤ b) : Le K O.toCone (iv K inv (b + 1)) (iv K inv (a + 1)) := by
  have hA := iv_mul K O inv mul_inv h10 a
  have hB := iv_mul K O inv mul_inv h10 b
  have nA := iv_nn K O inv mul_inv h10 a
  have nB := iv_nn K O inv mul_inv h10 b
  have m := RatModel.cast_mono K O.toCone _ _ (Nat.succ_le_succ h)
  -- (a+1)·iB ≤ (b+1)·iB = 1 = (a+1)·iA
  have m1 := le_mul_nn K O.toCone (iv K inv (b + 1)) _ _ nB m
  rw [K.mul_comm _ (castN K (b + 1)), hB, ← hA, K.mul_comm (iv K inv (b + 1))] at m1
  exact EnstGlobal.le_of_mul_le K O _ _ _ (RatModel.nn_cast K O.toCone (a + 1)) (cast_succ_ne K O h10 a) m1

/-- u_R j = 1/(R+1) for j ≤ R + 1, 1/j beyond -/
def uR (Rc : Nat) (j : Nat) : R := cond (Nat.ble j (Rc + 1)) (iv K inv (Rc + 1)) (iv K inv j)

include mul_inv h10 in
theorem tail_shell (Rc : Nat) (L : List Nat) (h1 : ∀ n, n ∈ L → Rc + 1 ≤ n)
    (hc : ∀ j, cnt L j ≤ (2 * j + 1) * ((2 * j + 1) * (2 * j + 1))) (M : Nat) :
    Le K O.toCone (sumN K (fun j => K.mul (castN K (cnt L j)) (gd K (f4 K inv) j)) M)
      (K.mul (castN K 108) (iv K inv (Rc + 1))) := by
  have term : ∀ j, Le K O.toCone (K.mul (castN K (cnt L j)) (gd K (f4 K inv) j))
      (K.mul (castN K 108) (K.add (uR K inv Rc j) (K.neg (uR K inv Rc (j + 1))))) := by
    intro j
    cases Nat.lt_or_ge j (Rc + 1) with
    | inl hj =>
      have hj' : j ≤ Rc := Nat.le_of_lt_succ hj
      rw [cnt_zero_below Rc L h1 j hj']
      have e1 : uR K inv Rc j = iv K inv (Rc + 1) := by
        show cond (Nat.ble j (Rc + 1)) _ _ = _; rw [Nat.ble_eq_true_of_le (Nat.le_of_lt hj)]; rfl
      have e2 : uR K inv Rc (j + 1) = iv K inv (Rc + 1) := by
        show cond (Nat.ble (j + 1) (Rc + 1)) _ _ = _; rw [Nat.ble_eq_true_of_le hj]; rfl
      rw [e1, e2]
      exact ⟨K.zero, O.nn_zero, by show K.add (K.mul K.zero (gd K (f4 K inv) j)) K.zero = _; lib_ring⟩
    | inr hj =>
      -- j = i + 1 with i ≥ Rc
      cases j with
      | zero => exact absurd hj (Nat.not_succ_le_zero _)
      | succ i =>
        have e1 : uR K inv Rc (i + 1) = iv K inv (i + 1) := by
          show cond (Nat.ble (i + 1) (Rc + 1)) _ _ = _
          cases Nat.eq_or_lt_of_le hj with
          | inl e => rw [← e, Nat.ble_eq_true_of_le (Nat.le_refl _)]; rfl
          | inr l => rw [AbelCount.ble_false l]; rfl
        have e2 : uR K inv Rc (i + 1 + 1) = iv K inv (i + 1 + 1) := by
          show cond (Nat.ble (i + 1 + 1) (Rc + 1)) _ _ = _
          rw [AbelCount.ble_false (Nat.lt_succ_of_le hj)]; rfl
        rw [e1, e2]
        exact shell_term K O inv mul_inv h10 L i (hc (i + 1))
  have hs := sum_le K O.toCone _ _ term M
  rw [sumN_mul_left, telescope] at hs
  have u0 : uR K inv Rc 0 = iv K inv (Rc + 1) := by
    show cond (Nat.ble 0 (Rc + 1)) _ _ = _; rw [Nat.ble_eq_true_of_le (Nat.zero_le _)]; rfl
  have uMn : O.nn (uR K inv Rc M) := by
    cases hb : Nat.ble M (Rc + 1) with
    | true => show O.nn (cond (Nat.ble M (Rc + 1)) _ _); rw [hb]; exact iv_nn K O inv mul_inv h10 Rc
    | false =>
      cases M with
      | zero => exact absurd (Nat.ble_eq_true_of_le (Nat.zero_le (Rc + 1))) (by rw [hb]; exact Bool.noConfusion)
      | succ M' => show O.nn (cond (Nat.ble (M' + 1) (Rc + 1)) _ _); rw [hb]; exact iv_nn K O inv mul_inv h10 M'
  rw [u0] at hs
  refine le_trans' K O.toCone _ _ _ hs ⟨K.mul (castN K 108) (uR K inv Rc M), O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) uMn, ?_⟩
  lib_ring

include mul_inv h10 in
theorem last_term_iv (M c : Nat) (hc : c ≤ (2 * (M + 1) + 1) * ((2 * (M + 1) + 1) * (2 * (M + 1) + 1))) :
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
  generalize castN K (M + 1) = A at hA m0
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
/-- Σ_{k∈l} |k|_∞^{−4} ≤ 135/(R+1) when every mode has R + 1 ≤ |k|_∞ -/
theorem lattice_tail (Rc : Nat) (l : List Mode) (hd : List.Pairwise (fun a b => a ≠ b) l)
    (h1 : ∀ k, k ∈ l → Rc + 1 ≤ nrm k) (M : Nat) (hM : ∀ k, k ∈ l → nrm k ≤ M + 1) (hRM : Rc ≤ M) :
    Le K O.toCone (lsumN K (f4 K inv) (norms l)) (K.mul (castN K 135) (iv K inv (Rc + 1))) := by
  have hb : ∀ n, n ∈ norms l → n ≤ M + 1 := fun n hn => by
    have ⟨k, hk, e⟩ := mem_norms n l hn
    rw [e]; exact hM k hk
  have h1' : ∀ n, n ∈ norms l → Rc + 1 ≤ n := fun n hn => by
    have ⟨k, hk, e⟩ := mem_norms n l hn
    rw [e]; exact h1 k hk
  rw [abel_list K (f4 K inv) (M + 1) (norms l) hb]
  have S := tail_shell K O inv mul_inv h10 Rc (norms l) h1' (fun j => cnt_cube l hd j) (M + 1)
  have hlen : (norms l).length = cnt (norms l) (M + 1) := (cnt_all (M + 1) (norms l) hb).symm
  have T := last_term_iv K O inv mul_inv h10 M (norms l).length (by rw [hlen]; exact cnt_cube l hd (M + 1))
  have T2 := le_trans' K O.toCone _ _ _ T
    (le_mul_nn K O.toCone (castN K 27) _ _ (RatModel.nn_cast K O.toCone 27) (iv_anti K O inv mul_inv h10 Rc M hRM))
  have U := le_add' K O.toCone _ _ _ _ S T2
  have e : K.add (K.mul (castN K 108) (iv K inv (Rc + 1))) (K.mul (castN K 27) (iv K inv (Rc + 1)))
      = K.mul (castN K 135) (iv K inv (Rc + 1)) := by
    rw [show castN K 135 = K.add (castN K 108) (castN K 27) from RatModel.cast_add K 108 27]; lib_ring
  rw [e] at U; exact U

end Gen

end LatticeTail

#print axioms LatticeTail.cnt_zero_below
#print axioms LatticeTail.iv_anti
#print axioms LatticeTail.tail_shell
#print axioms LatticeTail.last_term_iv
#print axioms LatticeTail.lattice_tail
