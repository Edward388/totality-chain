/-
  lang/FrobGen — Frobenius additivity without characteristic p (LGL P2d-0, K7c; towards x ↦ x^l on
  O_(Q̄_l)/l). lang/Frobenius.frob_add needs p • 1 = 0 in the ring; in the layers Z[y]/(g) of the tower the
  congruence is modulo l, not an equation. Here the same Pascal-row computation keeps the multiples of p instead of
  discarding them: if p divides C(n, k + i) for the inner indices, the homogeneous evaluation of the row tail is its
  last term plus p • E (ev_tail_gen), and for p prime, in every commutative ring,
      (a + b)^p = a^p + b^p + p • E   for some E                                                 (frob_gen).
    nsm_zero, nsm_add_r, ev_tail_gen, frob_gen
  Lean 4 core plus lang/Frobenius; proofs by hand (lib_ring), no axioms.
-/
import lang.Frobenius
import lib.RingTac

namespace FrobGen

open DetChain FTAChain Frobenius

section
variable {R : Type} (K : CRing R)

theorem nsm_zero : ∀ p : Nat, nsm K p K.zero = K.zero
  | 0 => rfl
  | p + 1 => by
    show K.add (nsm K p K.zero) K.zero = K.zero
    rw [nsm_zero p]
    lib_ring

theorem nsm_add_r (x y : R) : ∀ p : Nat, nsm K p (K.add x y) = K.add (nsm K p x) (nsm K p y)
  | 0 => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | p + 1 => by
    show K.add (nsm K p (K.add x y)) (K.add x y) = K.add (K.add (nsm K p x) x) (K.add (nsm K p y) y)
    rw [nsm_add_r x y p]
    lib_ring

/-- **the tail of a Pascal row whose inner coefficients are multiples of p: last term plus p • E.** -/
theorem ev_tail_gen (a b : R) (n p : Nat) : ∀ m k, (∀ i, Le (i + 1) m → Dv p (C n (k + i))) →
    Exists fun E : R => ev K a b (listC n k (m + 1)) = K.add (K.mul (pw K a m) (nsm K (C n (k + m)) K.one)) (nsm K p E)
  | 0, k, _ => ⟨K.zero, by
    show K.add (nsm K (C n k) K.one) (K.mul a K.zero) = K.add (K.mul K.one (nsm K (C n k) K.one)) (nsm K p K.zero)
    rw [nsm_zero K p]
    lib_ring⟩
  | m + 1, k, h => by
    obtain ⟨q, hq⟩ := h 0 ⟨m, nadd_comm 1 m⟩
    have hq' : C n k = q * p := hq
    have h' : ∀ i, Le (i + 1) m → Dv p (C n (k + 1 + i)) := fun i hi => by
      rw [nadd_assoc k 1 i, nadd_comm 1 i]
      exact h (i + 1) (le_succ (i + 1) m hi)
    obtain ⟨E, hE⟩ := ev_tail_gen a b n p m (k + 1) h'
    refine ⟨K.add (nsm K q (pw K b (listC n (k + 1) (m + 1)).length)) (K.mul a E), ?_⟩
    show K.add (nsm K (C n k) (pw K b (listC n (k + 1) (m + 1)).length)) (K.mul a (ev K a b (listC n (k + 1) (m + 1))))
      = K.add (K.mul (K.mul (pw K a m) a) (nsm K (C n (k + (m + 1))) K.one))
        (nsm K p (K.add (nsm K q (pw K b (listC n (k + 1) (m + 1)).length)) (K.mul a E)))
    rw [hE, hq', nsm_mul_nat K q _ p, nadd_assoc k 1 m, nadd_comm 1 m, nsm_add_r K _ _ p, ← mul_nsm K a p E]
    lib_ring

/-- **(a + b)^p = a^p + b^p + p • E in every commutative ring, p = j + 2 prime.** -/
theorem frob_gen (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (a b : R) :
    Exists fun E : R => pw K (K.add a b) (j + 1 + 1)
      = K.add (K.add (pw K a (j + 1 + 1)) (pw K b (j + 1 + 1))) (nsm K (j + 1 + 1) E) := by
  have hv : ∀ i, Le (i + 1) (j + 1) → Dv (j + 1 + 1) (C (j + 1 + 1) (1 + i)) := fun i hi => by
    rw [nadd_comm 1 i]
    exact dv_choose j i hpr (le_succ (i + 1) (j + 1) hi)
  obtain ⟨E, hE⟩ := ev_tail_gen K a b (j + 1 + 1) (j + 1 + 1) (j + 1) 1 hv
  refine ⟨K.mul a E, ?_⟩
  rw [← ev_row K a b, row_eq]
  show K.add (nsm K (C (j + 1 + 1) 0) (pw K b (listC (j + 1 + 1) 1 (j + 1 + 1)).length))
      (K.mul a (ev K a b (listC (j + 1 + 1) 1 (j + 1 + 1)))) = _
  rw [hE, len_listC, C_zero_right, nsm_one]
  have hc : C (j + 1 + 1) (1 + (j + 1)) = 1 := by
    rw [nadd_comm 1 (j + 1)]
    exact C_self (j + 1 + 1)
  rw [hc, nsm_one, ← mul_nsm K a (j + 1 + 1) E]
  show K.add (pw K b (j + 1 + 1)) (K.mul a (K.add (K.mul (pw K a (j + 1)) K.one) (nsm K (j + 1 + 1) E)))
    = K.add (K.add (K.mul (pw K a (j + 1)) a) (pw K b (j + 1 + 1))) (K.mul a (nsm K (j + 1 + 1) E))
  lib_ring

end

end FrobGen

#print axioms FrobGen.nsm_zero
#print axioms FrobGen.nsm_add_r
#print axioms FrobGen.ev_tail_gen
#print axioms FrobGen.frob_gen
