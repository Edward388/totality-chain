/-
  lib/Trace2.lean — T46 shared library, cycle 426 (G92): traces of powers of an arbitrary 2×2 matrix.

  Any commutative ring, A 2×2, t = tr A, d = det A:
    tr_step     tr(P A A) = t·tr(P A) − d·tr P             (any P; trace form of A² = tA − dI)
    tr_pow      tr A^k = s_k(t, d)                         (Psum2.s: s_0 = 2, s_1 = t, s_{k+2} = t s_{k+1} − d s_k)
  (expand entries, then lib_ring — 2×2 Cayley–Hamilton is a polynomial identity.)
  Lean 4 core only, no axioms.
-/
import lib.ContBinet

namespace LibTrace2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum

variable {R : Type} (K : CRing R)

theorem tr_step (P A : Nat → Nat → R) :
    trace (toSemi K) 2 (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) A)
      = K.add (K.mul (K.add (A 0 0) (A 1 1)) (trace (toSemi K) 2 (mmul (toSemi K) 2 P A)))
          (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (trace (toSemi K) 2 P))) := by
  show K.add (K.add (K.mul (K.add (K.mul (P 0 0) (A 0 0)) (K.add (K.mul (P 0 1) (A 1 0)) K.zero)) (A 0 0)) (K.add (K.mul (K.add (K.mul (P 0 0) (A 0 1)) (K.add (K.mul (P 0 1) (A 1 1)) K.zero)) (A 1 0)) K.zero)) (K.add (K.add (K.mul (K.add (K.mul (P 1 0) (A 0 0)) (K.add (K.mul (P 1 1) (A 1 0)) K.zero)) (A 0 1)) (K.add (K.mul (K.add (K.mul (P 1 0) (A 0 1)) (K.add (K.mul (P 1 1) (A 1 1)) K.zero)) (A 1 1)) K.zero)) K.zero) = K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.add (K.mul (P 0 0) (A 0 0)) (K.add (K.mul (P 0 1) (A 1 0)) K.zero)) (K.add (K.add (K.mul (P 1 0) (A 0 1)) (K.add (K.mul (P 1 1) (A 1 1)) K.zero)) K.zero))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (P 0 0) (K.add (P 1 1) K.zero))))
  lib_ring

theorem tr_pow_aux (A : Nat → Nat → R) : ∀ k,
    trace (toSemi K) 2 (mpow (toSemi K) 2 A k)
      = LibPsum2.s K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k
    ∧ trace (toSemi K) 2 (mpow (toSemi K) 2 A (k + 1))
      = LibPsum2.s K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (k + 1)
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.add (indK (toSemi K) (decide (0 = 0))) (K.add (indK (toSemi K) (decide (1 = 1))) K.zero) = K.add K.one K.one
      rw [decide_eq_true rfl, decide_eq_true rfl]; show K.add K.one (K.add K.one K.zero) = _; lib_ring
    · show K.add (K.add (K.mul (indK (toSemi K) (decide (0 = 0))) (A 0 0)) (K.add (K.mul (indK (toSemi K) (decide (0 = 1))) (A 1 0)) K.zero))
        (K.add (K.add (K.mul (indK (toSemi K) (decide (1 = 0))) (A 0 1)) (K.add (K.mul (indK (toSemi K) (decide (1 = 1))) (A 1 1)) K.zero)) K.zero)
        = K.add (A 0 0) (A 1 1)
      rw [decide_eq_true (rfl : (0 : Nat) = 0), decide_eq_true (rfl : (1 : Nat) = 1),
        decide_eq_false (fun h => Nat.noConfusion h : (0 : Nat) ≠ 1), decide_eq_false (fun h => Nat.noConfusion h : (1 : Nat) ≠ 0)]
      show K.add (K.add (K.mul K.one (A 0 0)) (K.add (K.mul K.zero (A 1 0)) K.zero))
        (K.add (K.add (K.mul K.zero (A 0 1)) (K.add (K.mul K.one (A 1 1)) K.zero)) K.zero) = _
      lib_ring
  | k + 1 => by
    have ⟨i0, i1⟩ := tr_pow_aux A k
    refine ⟨i1, ?_⟩
    show trace (toSemi K) 2 (mmul (toSemi K) 2 (mmul (toSemi K) 2 (mpow (toSemi K) 2 A k) A) A) = _
    refine Eq.trans (tr_step K (mpow (toSemi K) 2 A k) A) ?_
    show K.add (K.mul _ (trace (toSemi K) 2 (mpow (toSemi K) 2 A (k + 1)))) (K.neg (K.mul _ (trace (toSemi K) 2 (mpow (toSemi K) 2 A k)))) = _
    rw [i0, i1]; rfl

/-- **tr A^k = s_k(tr A, det A).** -/
theorem tr_pow (A : Nat → Nat → R) (k : Nat) :
    trace (toSemi K) 2 (mpow (toSemi K) 2 A k)
      = LibPsum2.s K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k :=
  (tr_pow_aux K A k).1

end LibTrace2

#print axioms LibTrace2.tr_step
#print axioms LibTrace2.tr_pow

#print axioms LibTrace2.tr_pow_aux
