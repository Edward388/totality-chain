/-
  ns/LatticeBound2.lean — T37 cycle 1956 (goal G859c2b1, piece c): the low Agmon weight. Over an ordered field, for
  every duplicate-free list l of nonzero modes k ∈ ℤ³ with |k|_∞ ≤ M + 1:
    last_term2      |l|·(M+1)^{−2} ≤ 27·(M+1)        (|l| ≤ (2M+3)³ ≤ 27(M+1)³)
    lattice_bound2  Σ_{k∈l} |k|_∞^{−2} ≤ 108·(M+1)
  (Abel identity AbelCount.abel_list, shell sum LatticeSum2.shell2_sum ≤ 81(M+1), last term ≤ 27(M+1)). This is the
  factor Σ_p ν_p² of ForceSob on the low shells of the Agmon cut, linear in the cut.

  Lean 4 core plus ns/LatticeBound, ns/LatticeSum2.
-/
import ns.LatticeBound
import ns.LatticeSum2

namespace LatticeBound2
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AbelCount LatticeStep LatticeSum ModeCount CubeCount
  LatticeBound LatticeStep2 LatticeSum2

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem last_term2 (M c : Nat) (hc : c ≤ (2 * (M + 1) + 1) * ((2 * (M + 1) + 1) * (2 * (M + 1) + 1))) :
    Le K O.toCone (K.mul (castN K c) (f2 K inv (M + 1))) (K.mul (castN K 27) (castN K (M + 1))) := by
  have hc27 := Nat.le_trans hc (cube27 (M + 1) (Nat.succ_le_succ (Nat.zero_le M)))
  have m0 := RatModel.cast_mono K O.toCone _ _ hc27
  have hA := iv_mul K O inv mul_inv h10 M
  have cR : castN K (27 * ((M + 1) * (M + 1) * (M + 1)))
      = K.mul (castN K 27) (K.mul (K.mul (castN K (M + 1)) (castN K (M + 1))) (castN K (M + 1))) := by
    rw [castN_mul K 27, castN_mul K ((M + 1) * (M + 1)), castN_mul K (M + 1) (M + 1)]
  rw [cR] at m0
  have f2e : f2 K inv (M + 1) = p2 K (iv K inv (M + 1)) := rfl
  rw [f2e]
  generalize iv K inv (M + 1) = iA at hA ⊢
  generalize castN K (M + 1) = A at hA m0 ⊢
  have p2n : O.nn (p2 K iA) := O.nn_sq _
  have s1 := le_mul_nn K O.toCone _ _ _ p2n m0
  rw [K.mul_comm (p2 K iA), K.mul_comm (p2 K iA)] at s1
  have e : K.mul (K.mul (castN K 27) (K.mul (K.mul A A) A)) (p2 K iA) = K.mul (castN K 27) A := by
    have : K.mul (K.mul (castN K 27) (K.mul (K.mul A A) A)) (p2 K iA)
        = K.mul (K.mul (castN K 27) A) (K.mul (K.mul A iA) (K.mul A iA)) := by unfold p2; lib_ring
    rw [this, hA]; lib_ring
  rw [e] at s1
  exact s1

include mul_inv h10 in
/-- Σ_{k∈l} |k|_∞^{−2} ≤ 108·(M+1) for every duplicate-free list of nonzero modes with |k|_∞ ≤ M + 1 -/
theorem lattice_bound2 (l : List Mode) (hd : List.Pairwise (fun a b => a ≠ b) l)
    (h1 : ∀ k, k ∈ l → 1 ≤ nrm k) (M : Nat) (hM : ∀ k, k ∈ l → nrm k ≤ M + 1) :
    Le K O.toCone (lsumN K (f2 K inv) (norms l)) (K.mul (castN K 108) (castN K (M + 1))) := by
  have hb : ∀ n, n ∈ norms l → n ≤ M + 1 := fun n hn => by
    have ⟨k, hk, e⟩ := mem_norms n l hn
    rw [e]; exact hM k hk
  have h1' : ∀ n, n ∈ norms l → 1 ≤ n := fun n hn => by
    have ⟨k, hk, e⟩ := mem_norms n l hn
    rw [e]; exact h1 k hk
  rw [abel_list K (f2 K inv) (M + 1) (norms l) hb]
  have S := shell2_sum K O inv mul_inv h10 (norms l) h1' (fun j => cnt_cube l hd j) (M + 1)
  have hlen : (norms l).length = cnt (norms l) (M + 1) := (cnt_all (M + 1) (norms l) hb).symm
  have T := last_term2 K O inv mul_inv h10 M (norms l).length (by rw [hlen]; exact cnt_cube l hd (M + 1))
  have U := le_add' K O.toCone _ _ _ _ S T
  refine le_trans' K O.toCone _ _ _ U ⟨K.zero, O.nn_zero, ?_⟩
  rw [show castN K 108 = K.add (castN K 81) (castN K 27) from RatModel.cast_add K 81 27]
  lib_ring

end Gen

end LatticeBound2

#print axioms LatticeBound2.last_term2
#print axioms LatticeBound2.lattice_bound2
