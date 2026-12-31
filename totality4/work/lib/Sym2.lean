/-
  lib/Sym2.lean — T46 shared library, cycle 443 (G109): symmetric square of a 2×2 matrix.

  Any commutative ring, A 2×2 (a = A₀₀, b = A₀₁, c = A₁₀, e = A₁₁):
    s2 A           Sym²A (3×3, basis x², xy, y²):  [[a², ab, b²], [2ac, ae + bc, 2be], [c², ce, e²]]
    tr_s2          tr Sym²A = (tr A)² − det A
    s2_mul         Sym²(AB) = Sym²A · Sym²B       (entrywise, i, j < 3)
    s2_pow         (Sym²A)^k = Sym²(A^k)          (entrywise)
    tr_s2_pow      tr (Sym²A)^k = (tr A^k)² − (det A)^k = s_k² − d^k
  (Local power sums of the GL2 → GL3 symmetric square lift: α^{2k} + (αβ)^k + β^{2k}.)
  Lean 4 core only, no axioms.
-/
import lib.TransferDet

namespace LibSym2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R)

def s2 (A : Nat → Nat → R) : Nat → Nat → R := fun i j =>
  cond (Nat.beq i 0)
    (cond (Nat.beq j 0) (K.mul (A 0 0) (A 0 0)) (cond (Nat.beq j 1) (K.mul (A 0 0) (A 0 1)) (K.mul (A 0 1) (A 0 1))))
    (cond (Nat.beq i 1)
      (cond (Nat.beq j 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0)))
        (cond (Nat.beq j 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1)))))
      (cond (Nat.beq j 0) (K.mul (A 1 0) (A 1 0)) (cond (Nat.beq j 1) (K.mul (A 1 0) (A 1 1)) (K.mul (A 1 1) (A 1 1)))))

theorem three (i : Nat) (hi : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i' =>
    cases i' with
    | zero => exact Or.inr (Or.inl rfl)
    | succ i'' =>
      cases i'' with
      | zero => exact Or.inr (Or.inr rfl)
      | succ m => exact absurd hi (fun h => Nat.not_lt_zero m
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))

theorem tr_s2 (A : Nat → Nat → R) :
    trace (toSemi K) 3 (s2 K A)
      = K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (det K 2 A)) := by
  rw [det_two]
  show K.add (K.mul (A 0 0) (A 0 0)) (K.add (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))) (K.add (K.mul (A 1 1) (A 1 1)) K.zero))
    = K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))
  lib_ring

theorem s2_mul (A B : Nat → Nat → R) (i j : Nat) (hi : i < 3) (hj : j < 3) :
    s2 K (mmul (toSemi K) 2 A B) i j = mmul (toSemi K) 3 (s2 K A) (s2 K B) i j := by
  rcases three i hi with rfl | rfl | rfl <;> rcases three j hj with rfl | rfl | rfl
  · show (K.mul (K.add (K.mul (A 0 0) (B 0 0)) (K.add (K.mul (A 0 1) (B 1 0)) K.zero)) (K.add (K.mul (A 0 0) (B 0 0)) (K.add (K.mul (A 0 1) (B 1 0)) K.zero))) = K.add (K.mul (K.mul (A 0 0) (A 0 0)) (K.mul (B 0 0) (B 0 0))) (K.add (K.mul (K.mul (A 0 0) (A 0 1)) (K.mul (K.add K.one K.one) (K.mul (B 0 0) (B 1 0)))) (K.add (K.mul (K.mul (A 0 1) (A 0 1)) (K.mul (B 1 0) (B 1 0))) K.zero))
    lib_ring
  · show (K.mul (K.add (K.mul (A 0 0) (B 0 0)) (K.add (K.mul (A 0 1) (B 1 0)) K.zero)) (K.add (K.mul (A 0 0) (B 0 1)) (K.add (K.mul (A 0 1) (B 1 1)) K.zero))) = K.add (K.mul (K.mul (A 0 0) (A 0 0)) (K.mul (B 0 0) (B 0 1))) (K.add (K.mul (K.mul (A 0 0) (A 0 1)) (K.add (K.mul (B 0 0) (B 1 1)) (K.mul (B 0 1) (B 1 0)))) (K.add (K.mul (K.mul (A 0 1) (A 0 1)) (K.mul (B 1 0) (B 1 1))) K.zero))
    lib_ring
  · show (K.mul (K.add (K.mul (A 0 0) (B 0 1)) (K.add (K.mul (A 0 1) (B 1 1)) K.zero)) (K.add (K.mul (A 0 0) (B 0 1)) (K.add (K.mul (A 0 1) (B 1 1)) K.zero))) = K.add (K.mul (K.mul (A 0 0) (A 0 0)) (K.mul (B 0 1) (B 0 1))) (K.add (K.mul (K.mul (A 0 0) (A 0 1)) (K.mul (K.add K.one K.one) (K.mul (B 0 1) (B 1 1)))) (K.add (K.mul (K.mul (A 0 1) (A 0 1)) (K.mul (B 1 1) (B 1 1))) K.zero))
    lib_ring
  · show (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (A 0 0) (B 0 0)) (K.add (K.mul (A 0 1) (B 1 0)) K.zero)) (K.add (K.mul (A 1 0) (B 0 0)) (K.add (K.mul (A 1 1) (B 1 0)) K.zero)))) = K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))) (K.mul (B 0 0) (B 0 0))) (K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))) (K.mul (K.add K.one K.one) (K.mul (B 0 0) (B 1 0)))) (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))) (K.mul (B 1 0) (B 1 0))) K.zero))
    lib_ring
  · show (K.add (K.mul (K.add (K.mul (A 0 0) (B 0 0)) (K.add (K.mul (A 0 1) (B 1 0)) K.zero)) (K.add (K.mul (A 1 0) (B 0 1)) (K.add (K.mul (A 1 1) (B 1 1)) K.zero))) (K.mul (K.add (K.mul (A 0 0) (B 0 1)) (K.add (K.mul (A 0 1) (B 1 1)) K.zero)) (K.add (K.mul (A 1 0) (B 0 0)) (K.add (K.mul (A 1 1) (B 1 0)) K.zero)))) = K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))) (K.mul (B 0 0) (B 0 1))) (K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))) (K.add (K.mul (B 0 0) (B 1 1)) (K.mul (B 0 1) (B 1 0)))) (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))) (K.mul (B 1 0) (B 1 1))) K.zero))
    lib_ring
  · show (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (A 0 0) (B 0 1)) (K.add (K.mul (A 0 1) (B 1 1)) K.zero)) (K.add (K.mul (A 1 0) (B 0 1)) (K.add (K.mul (A 1 1) (B 1 1)) K.zero)))) = K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))) (K.mul (B 0 1) (B 0 1))) (K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))) (K.mul (K.add K.one K.one) (K.mul (B 0 1) (B 1 1)))) (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))) (K.mul (B 1 1) (B 1 1))) K.zero))
    lib_ring
  · show (K.mul (K.add (K.mul (A 1 0) (B 0 0)) (K.add (K.mul (A 1 1) (B 1 0)) K.zero)) (K.add (K.mul (A 1 0) (B 0 0)) (K.add (K.mul (A 1 1) (B 1 0)) K.zero))) = K.add (K.mul (K.mul (A 1 0) (A 1 0)) (K.mul (B 0 0) (B 0 0))) (K.add (K.mul (K.mul (A 1 0) (A 1 1)) (K.mul (K.add K.one K.one) (K.mul (B 0 0) (B 1 0)))) (K.add (K.mul (K.mul (A 1 1) (A 1 1)) (K.mul (B 1 0) (B 1 0))) K.zero))
    lib_ring
  · show (K.mul (K.add (K.mul (A 1 0) (B 0 0)) (K.add (K.mul (A 1 1) (B 1 0)) K.zero)) (K.add (K.mul (A 1 0) (B 0 1)) (K.add (K.mul (A 1 1) (B 1 1)) K.zero))) = K.add (K.mul (K.mul (A 1 0) (A 1 0)) (K.mul (B 0 0) (B 0 1))) (K.add (K.mul (K.mul (A 1 0) (A 1 1)) (K.add (K.mul (B 0 0) (B 1 1)) (K.mul (B 0 1) (B 1 0)))) (K.add (K.mul (K.mul (A 1 1) (A 1 1)) (K.mul (B 1 0) (B 1 1))) K.zero))
    lib_ring
  · show (K.mul (K.add (K.mul (A 1 0) (B 0 1)) (K.add (K.mul (A 1 1) (B 1 1)) K.zero)) (K.add (K.mul (A 1 0) (B 0 1)) (K.add (K.mul (A 1 1) (B 1 1)) K.zero))) = K.add (K.mul (K.mul (A 1 0) (A 1 0)) (K.mul (B 0 1) (B 0 1))) (K.add (K.mul (K.mul (A 1 0) (A 1 1)) (K.mul (K.add K.one K.one) (K.mul (B 0 1) (B 1 1)))) (K.add (K.mul (K.mul (A 1 1) (A 1 1)) (K.mul (B 1 1) (B 1 1))) K.zero))
    lib_ring

theorem s2_congr (A B : Nat → Nat → R) (h : ∀ a b, a < 2 → b < 2 → A a b = B a b) (i j : Nat) : s2 K A i j = s2 K B i j := by
  unfold s2
  rw [h 0 0 (by decide) (by decide), h 0 1 (by decide) (by decide), h 1 0 (by decide) (by decide), h 1 1 (by decide) (by decide)]

theorem s2_pow (A : Nat → Nat → R) : ∀ k i j, i < 3 → j < 3 →
    mpow (toSemi K) 3 (s2 K A) (k + 1) i j = s2 K (mpow (toSemi K) 2 A (k + 1)) i j
  | 0, i, j, hi, _ => by
    show mmul (toSemi K) 3 (ident (toSemi K)) (s2 K A) i j = s2 K (mmul (toSemi K) 2 (ident (toSemi K)) A) i j
    rw [mmul_ident_l (toSemi K) 3 (s2 K A) hi j]
    exact s2_congr K _ _ (fun a b ha _ => (mmul_ident_l (toSemi K) 2 A ha b).symm) i j
  | k + 1, i, j, hi, hj => by
    show mmul (toSemi K) 3 (mpow (toSemi K) 3 (s2 K A) (k + 1)) (s2 K A) i j
      = s2 K (mmul (toSemi K) 2 (mpow (toSemi K) 2 A (k + 1)) A) i j
    refine Eq.trans ?_ (s2_mul K (mpow (toSemi K) 2 A (k + 1)) A i j hi hj).symm
    exact LibAdj.mmul_congr_l K 3 _ _ (s2 K A) i j (fun l hl => s2_pow A k i l hi hl)

/-- **tr (Sym²A)^{k+1} = (tr A^{k+1})² − (det A)^{k+1}.** -/
theorem tr_s2_pow (A : Nat → Nat → R) (k : Nat) :
    trace (toSemi K) 3 (mpow (toSemi K) 3 (s2 K A) (k + 1))
      = K.add (K.mul (trace (toSemi K) 2 (mpow (toSemi K) 2 A (k + 1))) (trace (toSemi K) 2 (mpow (toSemi K) 2 A (k + 1))))
          (K.neg (pw K (det K 2 A) (k + 1))) := by
  have e : trace (toSemi K) 3 (mpow (toSemi K) 3 (s2 K A) (k + 1)) = trace (toSemi K) 3 (s2 K (mpow (toSemi K) 2 A (k + 1))) :=
    sum_ext_mem (toSemi K) _ _ (rng 3) (fun i hi => s2_pow K A k i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi))
  rw [e]
  refine Eq.trans (tr_s2 K (mpow (toSemi K) 2 A (k + 1))) ?_
  rw [LibCircDetPow.det_mpow K 2 A (k + 1)]
  have ht : trace (toSemi K) 2 (mpow (toSemi K) 2 A (k + 1))
      = K.add (mpow (toSemi K) 2 A (k + 1) 0 0) (mpow (toSemi K) 2 A (k + 1) 1 1) := by
    show K.add (mpow (toSemi K) 2 A (k + 1) 0 0) (K.add (mpow (toSemi K) 2 A (k + 1) 1 1) K.zero) = _; lib_ring
  rw [ht]

end LibSym2

#print axioms LibSym2.tr_s2
#print axioms LibSym2.s2_mul
#print axioms LibSym2.s2_pow
#print axioms LibSym2.tr_s2_pow

#print axioms LibSym2.three
#print axioms LibSym2.s2_congr
