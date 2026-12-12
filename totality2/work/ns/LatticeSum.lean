/-
  ns/LatticeSum.lean — T37 cycle 954 (goal G624c, piece 8b): the shell sum of the Abel identity is bounded by 108,
  over an ordered field (inverses of nonzero elements), uniformly in M. With iv j = 1/j, f j = (iv j)⁴, and a list
  L of naturals ≥ 1 whose counting function satisfies cnt(L, j) ≤ (2j+1)³ (ModeCount.cnt_cube):
    shell_term   cnt(L, i+1)·(f(i+1) − f(i+2)) ≤ 108·(iv(i+1) − iv(i+2))
    shell_sum    Σ_{j<M} cnt(L, j)·(f j − f(j+1)) ≤ 108.
  The term j = 0 vanishes (all entries ≥ 1); the others use PolyBound (cast), LatticeStep.step_le and telescoping.

  Lean 4 core plus ns/AbelCount, ns/PolyBound, ns/LatticeStep, ns/BaselQ (inv_nn), ns/GoodModesQ, ns/RatModel.
-/
import ns.AbelCount
import ns.PolyBound
import ns.LatticeStep
import ns.BaselQ

namespace LatticeSum
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AbelCount LatticeStep GoodModesQ

theorem cnt_zero : ∀ (L : List Nat), (∀ n, n ∈ L → 1 ≤ n) → cnt L 0 = 0
  | [], _ => rfl
  | n :: L, h => by
    have hn : 1 ≤ n := h n (List.Mem.head _)
    have hb : Nat.ble n 0 = false := AbelCount.ble_false hn
    show cond (Nat.ble n 0) (cnt L 0 + 1) (cnt L 0) = 0
    rw [hb]; exact cnt_zero L (fun x hx => h x (List.Mem.tail _ hx))

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem castN_mul (a : Nat) : ∀ b, castN K (a * b) = K.mul (castN K a) (castN K b)
  | 0 => by show K.zero = K.mul (castN K a) K.zero; lib_ring
  | b + 1 => by
    show castN K (a * b + a) = K.mul (castN K a) (K.add K.one (castN K b))
    rw [RatModel.cast_add, castN_mul a b]; lib_ring

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def iv (j : Nat) : R := inv (castN K j)
def f4 (j : Nat) : R := p4 K (iv K inv j)

include O mul_inv h10 in
theorem iv_mul (n : Nat) : K.mul (castN K (n + 1)) (iv K inv (n + 1)) = K.one :=
  mul_inv _ (cast_succ_ne K O h10 n)

include mul_inv h10 in
theorem iv_nn (n : Nat) : O.nn (iv K inv (n + 1)) :=
  BaselQ.inv_nn K O inv _ (RatModel.nn_cast K O.toCone (n + 1)) (iv_mul K O inv mul_inv h10 n)

/-- one shell, with the inverses as variables: c·(iA⁴ − iB⁴) ≤ 108·(iA − iB) for A = a, B = a + 1 -/
theorem shell_core (a : Nat) (ha : 1 ≤ a) (c : Nat) (hc : c ≤ (a + (a + 1)) * ((a + (a + 1)) * (a + (a + 1))))
    (iA iB : R) (hA : K.mul (castN K a) iA = K.one) (hB : K.mul (castN K (a + 1)) iB = K.one) :
    Le K O.toCone (K.mul (castN K c) (K.add (p4 K iA) (K.neg (p4 K iB))))
      (K.mul (castN K 108) (K.add iA (K.neg iB))) := by
  have pb := PolyBound.poly_bound a ha
  have ⟨w, hw⟩ := DyadicModelZ.le_dest pb
  have hcast := congrArg (castN K) hw
  -- explicit casts
  have cB : castN K (a + 1) = K.add (castN K a) K.one := by show K.add K.one (castN K a) = _; lib_ring
  have cS : castN K (a + (a + 1)) = K.add (castN K a) (K.add (castN K a) K.one) := by
    rw [RatModel.cast_add K a (a + 1), cB]
  have c3 : ∀ x, castN K (x * x * x) = K.mul (K.mul (castN K x) (castN K x)) (castN K x) := fun x => by
    rw [castN_mul K (x * x) x, castN_mul K x x]
  have cD : castN K ((a + 1) * (a + 1) * (a + 1) + (a + 1) * (a + 1) * a + (a + 1) * a * a + a * a * a)
      = K.add (K.add (K.add (K.mul (K.mul (castN K (a + 1)) (castN K (a + 1))) (castN K (a + 1)))
          (K.mul (K.mul (castN K (a + 1)) (castN K (a + 1))) (castN K a)))
          (K.mul (K.mul (castN K (a + 1)) (castN K a)) (castN K a))) (K.mul (K.mul (castN K a) (castN K a)) (castN K a)) := by
    rw [RatModel.cast_add K ((a + 1) * (a + 1) * (a + 1) + (a + 1) * (a + 1) * a + (a + 1) * a * a) (a * a * a),
      RatModel.cast_add K ((a + 1) * (a + 1) * (a + 1) + (a + 1) * (a + 1) * a) ((a + 1) * a * a),
      RatModel.cast_add K ((a + 1) * (a + 1) * (a + 1)) ((a + 1) * (a + 1) * a),
      c3 (a + 1), c3 a, castN_mul K ((a + 1) * (a + 1)) a, castN_mul K (a + 1) (a + 1),
      castN_mul K ((a + 1) * a) a, castN_mul K (a + 1) a]
  have cL : castN K ((a + (a + 1)) * (a + (a + 1)) * (a + (a + 1)) *
        ((a + 1) * (a + 1) * (a + 1) + (a + 1) * (a + 1) * a + (a + 1) * a * a + a * a * a) + w)
      = K.add (K.mul (castN K ((a + (a + 1)) * (a + (a + 1)) * (a + (a + 1))))
          (castN K ((a + 1) * (a + 1) * (a + 1) + (a + 1) * (a + 1) * a + (a + 1) * a * a + a * a * a))) (castN K w) := by
    rw [RatModel.cast_add, castN_mul]
  have cR : castN K (108 * (a * a * a) * ((a + 1) * (a + 1) * (a + 1)))
      = K.mul (K.mul (castN K 108) (castN K (a * a * a))) (castN K ((a + 1) * (a + 1) * (a + 1))) := by
    rw [castN_mul K (108 * (a * a * a)), castN_mul K 108]
  rw [cL, cR, cD, c3 (a + (a + 1)), c3 a, c3 (a + 1), cS, cB] at hcast
  have cC : castN K ((a + (a + 1)) * ((a + (a + 1)) * (a + (a + 1))))
      = K.mul (K.mul (K.add (castN K a) (K.add (castN K a) K.one)) (K.add (castN K a) (K.add (castN K a) K.one)))
          (K.add (castN K a) (K.add (castN K a) K.one)) := by
    rw [castN_mul K (a + (a + 1)), castN_mul K (a + (a + 1)), cS]; lib_ring
  rw [cB] at hB
  have An0 : O.nn (castN K a) := RatModel.nn_cast K O.toCone a
  have m0 := RatModel.cast_mono K O.toCone _ _ hc
  rw [cC] at m0
  generalize castN K a = A at hA hB hcast m0 An0
  have Bn : O.nn (K.add A K.one) := O.nn_add _ _ An0 (RatModel.nn_one' K O.toCone)
  have hD := inv4_diff K A (K.add A K.one) iA iB hA hB rfl
  have Dn : O.nn (K.add (K.add (K.add (p3 K (K.add A K.one)) (K.mul (K.mul (K.add A K.one) (K.add A K.one)) A))
      (K.mul (K.add A K.one) (K.mul A A))) (p3 K A)) := by
    unfold p3
    exact O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ (O.nn_mul _ _ (O.nn_sq _) Bn) (O.nn_mul _ _ (O.nn_sq _) An0))
      (O.nn_mul _ _ Bn (O.nn_sq _))) (O.nn_mul _ _ (O.nn_sq _) An0)
  have gn : O.nn (K.add (p4 K iA) (K.neg (p4 K iB))) := by
    rw [hD]; unfold p4
    exact O.nn_mul _ _ Dn (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)))
  have h1 := le_mul_nn K O.toCone _ _ _ gn m0
  rw [K.mul_comm _ (castN K c), K.mul_comm (K.add (p4 K iA) (K.neg (p4 K iB)))] at h1
  have h2 := step_le K O.toCone A (K.add A K.one) iA iB
    (K.mul (K.mul (K.add A (K.add A K.one)) (K.add A (K.add A K.one))) (K.add A (K.add A K.one))) (castN K w) hA hB rfl (RatModel.nn_cast K O.toCone w) (by
    unfold p3; rw [← hcast]; lib_ring)
  exact le_trans' K O.toCone _ _ _ h1 h2

include mul_inv h10 in
theorem shell_term (L : List Nat) (i : Nat)
    (hc : cnt L (i + 1) ≤ (2 * (i + 1) + 1) * ((2 * (i + 1) + 1) * (2 * (i + 1) + 1))) :
    Le K O.toCone (K.mul (castN K (cnt L (i + 1))) (gd K (f4 K inv) (i + 1)))
      (K.mul (castN K 108) (K.add (iv K inv (i + 1)) (K.neg (iv K inv (i + 1 + 1))))) := by
  have e2 : 2 * (i + 1) + 1 = (i + 1) + ((i + 1) + 1) := by lib_nat
  rw [e2] at hc
  exact shell_core K O (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) _ hc _ _
    (iv_mul K O inv mul_inv h10 i) (iv_mul K O inv mul_inv h10 (i + 1))

def u (j : Nat) : R := match j with
  | 0 => iv K inv 1
  | j + 1 => iv K inv (j + 1)

include mul_inv h10 in
theorem u_nn : ∀ j, O.nn (u K inv j)
  | 0 => iv_nn K O inv mul_inv h10 0
  | j + 1 => iv_nn K O inv mul_inv h10 j

include O mul_inv h10 in
theorem iv_one : iv K inv 1 = K.one := by
  have h := iv_mul K O inv mul_inv h10 0
  have e : castN K (0 + 1) = K.one := by show K.add K.one K.zero = K.one; lib_ring
  rw [e] at h
  calc iv K inv 1 = K.mul K.one (iv K inv 1) := by lib_ring
    _ = K.one := h

include mul_inv h10 in
theorem shell_sum (L : List Nat) (h1 : ∀ n, n ∈ L → 1 ≤ n)
    (hc : ∀ j, cnt L j ≤ (2 * j + 1) * ((2 * j + 1) * (2 * j + 1))) (M : Nat) :
    Le K O.toCone (sumN K (fun j => K.mul (castN K (cnt L j)) (gd K (f4 K inv) j)) M) (castN K 108) := by
  have term : ∀ j, Le K O.toCone (K.mul (castN K (cnt L j)) (gd K (f4 K inv) j))
      (K.mul (castN K 108) (K.add (u K inv j) (K.neg (u K inv (j + 1))))) := by
    intro j
    cases j with
    | zero =>
      rw [cnt_zero L h1]
      refine ⟨K.zero, O.nn_zero, ?_⟩
      show K.add (K.mul K.zero (gd K (f4 K inv) 0)) K.zero = K.mul (castN K 108) (K.add (iv K inv 1) (K.neg (iv K inv 1)))
      lib_ring
    | succ i => exact shell_term K O inv mul_inv h10 L i (hc (i + 1))
  have hs := sum_le K O.toCone _ _ term M
  rw [sumN_mul_left, telescope] at hs
  refine le_trans' K O.toCone _ _ _ hs ⟨K.mul (castN K 108) (u K inv M), O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108)
    (u_nn K O inv mul_inv h10 M), ?_⟩
  show K.add (K.mul (castN K 108) (K.add (iv K inv 1) (K.neg (u K inv M)))) (K.mul (castN K 108) (u K inv M)) = castN K 108
  rw [iv_one K O inv mul_inv h10]; lib_ring

end Gen

end LatticeSum

#print axioms LatticeSum.cnt_zero
#print axioms LatticeSum.castN_mul
#print axioms LatticeSum.shell_term
#print axioms LatticeSum.shell_sum
