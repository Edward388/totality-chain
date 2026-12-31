/-
  lib/Pow2.lean — T46 shared library, cycle 427 (G96): closed form for powers of a 2×2 matrix.

  Any commutative ring, A 2×2, t = tr A, d = det A:
    uw t d k     (u_k, u_{k−1}):  u_0 = 1, u_{−1} = 0, u_{k+1} = t u_k − d u_{k−1}     (continuant / Chebyshev U)
    pow2         A^{k+1} = u_k A − d u_{k−1} I        (entrywise, i, j < 2)
  (Cayley–Hamilton A² = tA − dI entrywise; four cases of i, j by lib_ring.)
  Lean 4 core only, no axioms.
-/
import lib.Trace2

namespace LibPow2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R)

def uw (t d : R) : Nat → R × R
  | 0 => (K.one, K.zero)
  | k + 1 => (K.add (K.mul t (uw t d k).1) (K.neg (K.mul d (uw t d k).2)), (uw t d k).1)

theorem id00 : idM K 0 0 = K.one := by show indK (toSemi K) (decide ((0 : Nat) = 0)) = _; rw [decide_eq_true rfl]; rfl
theorem id11 : idM K 1 1 = K.one := by show indK (toSemi K) (decide ((1 : Nat) = 1)) = _; rw [decide_eq_true rfl]; rfl
theorem id01 : idM K 0 1 = K.zero := by
  show indK (toSemi K) (decide ((0 : Nat) = 1)) = _; rw [decide_eq_false (fun h => Nat.noConfusion h)]; rfl
theorem id10 : idM K 1 0 = K.zero := by
  show indK (toSemi K) (decide ((1 : Nat) = 0)) = _; rw [decide_eq_false (fun h => Nat.noConfusion h)]; rfl


theorem two (i : Nat) (hi : i < 2) : i = 0 ∨ i = 1 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i' =>
    cases i' with
    | zero => exact Or.inr rfl
    | succ m => exact absurd hi (fun h => Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))

/-- **A^{k+1} = u_k A − d u_{k−1} I.** -/
theorem pow2 (A : Nat → Nat → R) : ∀ k i j, i < 2 → j < 2 →
    mpow (toSemi K) 2 A (k + 1) i j
      = K.add (K.mul (uw K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k).1 (A i j))
          (K.neg (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))
            (uw K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k).2) (idM K i j)))
  | 0, i, j, hi, _ => by
    show mmul (toSemi K) 2 (ident (toSemi K)) A i j = _
    refine Eq.trans (mmul_ident_l (toSemi K) 2 A hi j) ?_
    show A i j = K.add (K.mul K.one (A i j)) (K.neg (K.mul (K.mul _ K.zero) (idM K i j)))
    lib_ring
  | k + 1, i, j, hi, hj => by
    show K.add (K.mul (mpow (toSemi K) 2 A (k + 1) i 0) (A 0 j)) (K.add (K.mul (mpow (toSemi K) 2 A (k + 1) i 1) (A 1 j)) K.zero) = _
    rw [pow2 A k i 0 hi (Nat.zero_lt_succ 1), pow2 A k i 1 hi (Nat.lt_succ_self 1)]
    show _ = K.add (K.mul (K.add (K.mul (K.add (A 0 0) (A 1 1)) (uw K _ _ k).1) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (uw K _ _ k).2))) (A i j))
      (K.neg (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (uw K _ _ k).1) (idM K i j)))
    generalize (uw K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k).1 = U
    generalize (uw K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k).2 = V
    rcases two i hi with rfl | rfl <;> rcases two j hj with rfl | rfl
    · rw [id00, id01]; lib_ring
    · rw [id00, id01]; lib_ring
    · rw [id10, id11]; lib_ring
    · rw [id10, id11]; lib_ring

end LibPow2

#print axioms LibPow2.pow2

#print axioms LibPow2.id00
#print axioms LibPow2.id11
#print axioms LibPow2.id01
#print axioms LibPow2.id10
#print axioms LibPow2.two
