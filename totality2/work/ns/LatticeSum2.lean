/-
  ns/LatticeSum2.lean — T37 cycle 1954 (goal G859c2b1, piece b): the Abel shell sum for the weight |k|^{-2}, over an
  ordered field. With f2 j = (1/j)² and a list L of naturals ≥ 1 with cnt(L, j) ≤ (2j+1)³ (ModeCount.cnt_cube):
    poly2        c ≤ (2a+1)³, a ≥ 1  ⇒  c·(2a+1) ≤ 81·a²(a+1)²
    shell2_term  cnt(L, i+1)·(f2(i+1) − f2(i+2)) ≤ 81
    shell2_sum   Σ_{j<M} cnt(L, j)·(f2 j − f2(j+1)) ≤ M·81
  (no telescoping: the low Agmon weight Σ_{|k|∞ ≤ K}|k|∞^{-2} grows linearly in the cut K).

  Lean 4 core plus ns/LatticeSum, ns/LatticeStep2.
-/
import ns.LatticeSum
import ns.LatticeStep2

namespace LatticeSum2
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AbelCount LatticeStep LatticeSum LatticeStep2

theorem poly2 (a c : Nat) (ha : 1 ≤ a) (hc : c ≤ (a + (a + 1)) * ((a + (a + 1)) * (a + (a + 1)))) :
    c * (a + (a + 1)) ≤ 81 * (a * a) * ((a + 1) * (a + 1)) := by
  have hs : a + (a + 1) ≤ 3 * a := by
    rw [show 3 * a = a + (a + a) by lib_nat]
    exact Nat.add_le_add_left (Nat.add_le_add_left ha a) a
  have h1 : c * (a + (a + 1)) ≤ (a + (a + 1)) * ((a + (a + 1)) * (a + (a + 1))) * (a + (a + 1)) :=
    Nat.mul_le_mul_right _ hc
  have h2 : (a + (a + 1)) * ((a + (a + 1)) * (a + (a + 1))) * (a + (a + 1)) ≤ (3 * a) * ((3 * a) * (3 * a)) * (3 * a) :=
    Nat.mul_le_mul (Nat.mul_le_mul hs (Nat.mul_le_mul hs hs)) hs
  have h3 : (3 * a) * ((3 * a) * (3 * a)) * (3 * a) ≤ 81 * (a * a) * ((a + 1) * (a + 1)) := by
    rw [show (3 * a) * ((3 * a) * (3 * a)) * (3 * a) = 81 * (a * a) * (a * a) by lib_nat]
    have ha1 : a ≤ a + 1 := Nat.le_succ a
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha1 ha1)
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def f2 (j : Nat) : R := p2 K (iv K inv j)

/-- one shell: c·(iA² − iB²) ≤ 81 for A = a, B = a + 1 -/
theorem shell2_core (a : Nat) (ha : 1 ≤ a) (c : Nat) (hc : c ≤ (a + (a + 1)) * ((a + (a + 1)) * (a + (a + 1))))
    (iA iB : R) (hA : K.mul (castN K a) iA = K.one) (hB : K.mul (castN K (a + 1)) iB = K.one) :
    Le K O.toCone (K.mul (castN K c) (K.add (p2 K iA) (K.neg (p2 K iB)))) (castN K 81) := by
  have pb := poly2 a c ha hc
  have ⟨w, hw⟩ := DyadicModelZ.le_dest pb
  have hcast := congrArg (castN K) hw
  have cB : castN K (a + 1) = K.add (castN K a) K.one := by show K.add K.one (castN K a) = _; lib_ring
  have cS : castN K (a + (a + 1)) = K.add (castN K a) (K.add (castN K a) K.one) := by
    rw [RatModel.cast_add K a (a + 1), cB]
  rw [RatModel.cast_add, castN_mul K c, castN_mul K (81 * (a * a)), castN_mul K 81, castN_mul K a a,
    castN_mul K (a + 1) (a + 1), cS, cB] at hcast
  rw [cB] at hB
  generalize castN K a = A at hA hB hcast
  exact step2_le K O.toCone A (K.add A K.one) iA iB (castN K c) (castN K w) hA hB rfl (RatModel.nn_cast K O.toCone w)
    (by unfold p2; rw [hcast]; lib_ring)

include mul_inv h10 in
theorem shell2_term (L : List Nat) (i : Nat)
    (hc : cnt L (i + 1) ≤ (2 * (i + 1) + 1) * ((2 * (i + 1) + 1) * (2 * (i + 1) + 1))) :
    Le K O.toCone (K.mul (castN K (cnt L (i + 1))) (gd K (f2 K inv) (i + 1))) (castN K 81) := by
  have e2 : 2 * (i + 1) + 1 = (i + 1) + ((i + 1) + 1) := by lib_nat
  rw [e2] at hc
  exact shell2_core K O (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) _ hc _ _
    (iv_mul K O inv mul_inv h10 i) (iv_mul K O inv mul_inv h10 (i + 1))

theorem sum_const_le (f : Nat → R) (C : R) (h : ∀ j, Le K O.toCone (f j) C) : ∀ n,
    Le K O.toCone (sumN K f n) (K.mul (castN K n) C)
  | 0 => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul K.zero C; lib_ring⟩
  | n + 1 => by
    have ih := sum_const_le f C h n
    have s := le_add' K O.toCone _ _ _ _ ih (h n)
    refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul (castN K n) C) C) K.zero = K.mul (K.add K.one (castN K n)) C
    lib_ring

include mul_inv h10 in
theorem shell2_sum (L : List Nat) (h1 : ∀ n, n ∈ L → 1 ≤ n)
    (hc : ∀ j, cnt L j ≤ (2 * j + 1) * ((2 * j + 1) * (2 * j + 1))) (M : Nat) :
    Le K O.toCone (sumN K (fun j => K.mul (castN K (cnt L j)) (gd K (f2 K inv) j)) M)
      (K.mul (castN K M) (castN K 81)) := by
  apply sum_const_le K O
  intro j
  cases j with
  | zero =>
    rw [cnt_zero L h1]
    refine ⟨castN K 81, RatModel.nn_cast K O.toCone 81, ?_⟩
    show K.add (K.mul K.zero (gd K (f2 K inv) 0)) (castN K 81) = castN K 81
    lib_ring
  | succ i => exact shell2_term K O inv mul_inv h10 L i (hc (i + 1))

end Gen

end LatticeSum2

#print axioms LatticeSum2.poly2
#print axioms LatticeSum2.shell2_core
#print axioms LatticeSum2.shell2_term
#print axioms LatticeSum2.sum_const_le
#print axioms LatticeSum2.shell2_sum
