/-
  ns/LatticeBound.lean — T37 cycle 958 (goal G624c, piece 8c): the uniform lattice bound. Over an ordered field,
  for every duplicate-free list l of nonzero modes k ∈ ℤ³ (any truncation, any M ≥ |k|_∞):
    lattice_bound   Σ_{k∈l} |k|_∞^{−4} ≤ 135.
  Abel identity (AbelCount.abel_list) = shell sum (≤ 108, LatticeSum.shell_sum) + |l|·(M+1)^{−4} (≤ 27, since
  |l| ≤ (2M+3)³ ≤ 27(M+1)³ by the cube count). This is the factor Σ_p ν_p² of ForceSob for s = 2, bounded
  independently of the Galerkin truncation.

  Lean 4 core plus ns/LatticeSum, ns/ModeCount, ns/PolyBound (mul3).
-/
import ns.LatticeSum
import ns.ModeCount

namespace LatticeBound
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AbelCount LatticeStep LatticeSum ModeCount CubeCount

theorem mem_norms (n : Nat) : ∀ (l : List Mode), n ∈ norms l → ∃ k, k ∈ l ∧ n = nrm k
  | [], h => nomatch h
  | k :: l, h => by
    cases h with
    | head => exact ⟨k, List.Mem.head _, rfl⟩
    | tail _ h' =>
      have ⟨k', hk', e⟩ := mem_norms n l h'
      exact ⟨k', List.Mem.tail _ hk', e⟩

theorem cnt_all (j : Nat) : ∀ (L : List Nat), (∀ n, n ∈ L → n ≤ j) → cnt L j = L.length
  | [], _ => rfl
  | n :: L, h => by
    show cond (Nat.ble n j) (cnt L j + 1) (cnt L j) = L.length + 1
    rw [Nat.ble_eq_true_of_le (h n (List.Mem.head _)), cnt_all j L (fun x hx => h x (List.Mem.tail _ hx))]
    rfl

theorem cube27 (a : Nat) (ha : 1 ≤ a) : (2 * a + 1) * ((2 * a + 1) * (2 * a + 1)) ≤ 27 * (a * a * a) := by
  have h3 : 2 * a + 1 ≤ 3 * a := by
    have : 2 * a + 1 ≤ 2 * a + a := Nat.add_le_add_left ha _
    have e : 2 * a + a = 3 * a := by lib_nat
    rw [← e]; exact this
  have m := PolyBound.mul3 h3
  have e1 : (2 * a + 1) * ((2 * a + 1) * (2 * a + 1)) = (2 * a + 1) * (2 * a + 1) * (2 * a + 1) := by lib_nat
  have e2 : 3 * a * (3 * a) * (3 * a) = 27 * (a * a * a) := by lib_nat
  rw [e1, ← e2]; exact m

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- the last Abel term: c·(M+1)^{−4} ≤ 27 when c ≤ (2(M+1)+1)³ -/
theorem last_term (M c : Nat) (hc : c ≤ (2 * (M + 1) + 1) * ((2 * (M + 1) + 1) * (2 * (M + 1) + 1))) :
    Le K O.toCone (K.mul (castN K c) (f4 K inv (M + 1))) (castN K 27) := by
  have hc27 := Nat.le_trans hc (cube27 (M + 1) (Nat.succ_le_succ (Nat.zero_le M)))
  have m0 := RatModel.cast_mono K O.toCone _ _ hc27
  have hA := iv_mul K O inv mul_inv h10 M
  have hiA := iv_nn K O inv mul_inv h10 M
  have cR : castN K (27 * ((M + 1) * (M + 1) * (M + 1)))
      = K.mul (castN K 27) (K.mul (K.mul (castN K (M + 1)) (castN K (M + 1))) (castN K (M + 1))) := by
    rw [castN_mul K 27, castN_mul K ((M + 1) * (M + 1)), castN_mul K (M + 1) (M + 1)]
  rw [cR] at m0
  have hMn : O.nn (castN K M) := RatModel.nn_cast K O.toCone M
  have f4e : f4 K inv (M + 1) = p4 K (iv K inv (M + 1)) := rfl
  rw [f4e]
  generalize iv K inv (M + 1) = iA at hA hiA ⊢
  have cA : castN K (M + 1) = K.add K.one (castN K M) := rfl
  rw [cA] at hA m0
  generalize castN K M = X at hA m0 hMn
  have p4n : O.nn (p4 K iA) := by unfold p4; exact O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)
  have s1 := le_mul_nn K O.toCone _ _ _ p4n m0
  rw [K.mul_comm (p4 K iA), K.mul_comm (p4 K iA)] at s1
  -- 27 A³ iA⁴ = 27 (A iA)³ iA = 27 iA
  have e : K.mul (K.mul (castN K 27) (K.mul (K.mul (K.add K.one X) (K.add K.one X)) (K.add K.one X))) (p4 K iA)
      = K.mul (castN K 27) iA := by
    have : K.mul (K.mul (castN K 27) (K.mul (K.mul (K.add K.one X) (K.add K.one X)) (K.add K.one X))) (p4 K iA)
        = K.mul (K.mul (castN K 27) (K.mul (K.mul (K.mul (K.add K.one X) iA) (K.mul (K.add K.one X) iA))
            (K.mul (K.add K.one X) iA))) iA := by unfold p4; lib_ring
    rw [this, hA]; lib_ring
  rw [e] at s1
  -- iA ≤ 1 since 1 = iA + X·iA
  have s2 : Le K O.toCone iA K.one := ⟨K.mul X iA, O.nn_mul _ _ hMn hiA, by rw [← hA]; lib_ring⟩
  have s3 := le_mul_nn K O.toCone (castN K 27) _ _ (RatModel.nn_cast K O.toCone 27) s2
  have e3 : K.mul (castN K 27) K.one = castN K 27 := by lib_ring
  rw [e3] at s3
  exact le_trans' K O.toCone _ _ _ s1 s3

include mul_inv h10 in
/-- Σ_{k∈l} |k|_∞^{−4} ≤ 135 for every duplicate-free list of nonzero modes -/
theorem lattice_bound (l : List Mode) (hd : List.Pairwise (fun a b => a ≠ b) l)
    (h1 : ∀ k, k ∈ l → 1 ≤ nrm k) (M : Nat) (hM : ∀ k, k ∈ l → nrm k ≤ M + 1) :
    Le K O.toCone (lsumN K (f4 K inv) (norms l)) (castN K 135) := by
  have hb : ∀ n, n ∈ norms l → n ≤ M + 1 := fun n hn => by
    have ⟨k, hk, e⟩ := mem_norms n l hn
    rw [e]; exact hM k hk
  have h1' : ∀ n, n ∈ norms l → 1 ≤ n := fun n hn => by
    have ⟨k, hk, e⟩ := mem_norms n l hn
    rw [e]; exact h1 k hk
  rw [abel_list K (f4 K inv) (M + 1) (norms l) hb]
  have S := shell_sum K O inv mul_inv h10 (norms l) h1' (fun j => cnt_cube l hd j) (M + 1)
  have hlen : (norms l).length = cnt (norms l) (M + 1) := (cnt_all (M + 1) (norms l) hb).symm
  have T := last_term K O inv mul_inv h10 M (norms l).length (by rw [hlen]; exact cnt_cube l hd (M + 1))
  have U := le_add' K O.toCone _ _ _ _ S T
  have e : K.add (castN K 108) (castN K 27) = castN K 135 := (RatModel.cast_add K 108 27).symm
  rw [e] at U; exact U

end Gen

end LatticeBound

#print axioms LatticeBound.mem_norms
#print axioms LatticeBound.cnt_all
#print axioms LatticeBound.cube27
#print axioms LatticeBound.last_term
#print axioms LatticeBound.lattice_bound
