/-
  lib/Condense.lean — T46 shared library (G2020–G2021): Cauchy condensation bounds for finite sums of a
  nonincreasing sequence f on an ordered commutative ring (S = LibA0Telescope.ssum, castN = image of Nat):

    ssum_const     Σ_{i<n} c = n·c
    mono           f (i+1) ≤ f i for all i ⇒ f (i + k) ≤ f i
    add_sub_le     i ≤ n ⇒ i + (n − i) = n          (by recursion, axiom-free)
    condense_up    Σ_{i<2^n} f i ≤ f 0 + Σ_{d<n} 2^d·f (2^d)
    condense_low   f 0 + Σ_{d<n} 2^d·f (2^{d+1}) ≤ Σ_{i<2^n} f i
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SsumBlock

namespace LibCondense
open DetChain LibRing YMChain LibA0Telescope LibSsumBlock

variable {R : Type} (K : CRing R)

theorem ssum_const (c : R) : ∀ n, ssum K (fun _ => c) n = K.mul (castN K n) c
  | 0 => by show K.zero = K.mul K.zero c; lib_ring
  | n + 1 => by
    show K.add (ssum K (fun _ => c) n) c = K.mul (K.add K.one (castN K n)) c
    rw [ssum_const c n]; generalize castN K n = N; lib_ring

theorem add_sub_le : ∀ (i n : Nat), i ≤ n → i + (n - i) = n
  | 0, n, _ => Nat.zero_add n
  | i + 1, 0, h => absurd h (Nat.not_succ_le_zero i)
  | i + 1, n + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (add_sub_le i n (Nat.le_of_succ_le_succ h))

variable (O : ORing K)

theorem mono (f : Nat → R) (hf : ∀ i, O.le (f (i + 1)) (f i)) : ∀ k i, O.le (f (i + k)) (f i)
  | 0, _ => O.le_refl _
  | k + 1, i => O.le_trans _ _ _ (hf (i + k)) (mono f hf k i)

/-- **Condensation, upper bound.** -/
theorem condense_up (f : Nat → R) (hf : ∀ i, O.le (f (i + 1)) (f i)) (n : Nat) :
    O.le (ssum K f (2 ^ n)) (K.add (f 0) (ssum K (fun d => K.mul (castN K (2 ^ d)) (f (2 ^ d))) n)) := by
  refine dyadic_le K O f _ n (fun d _ => ?_)
  rw [← ssum_const K (f (2 ^ d)) (2 ^ d)]
  exact LibAbelSum.ssum_le K O _ _ (2 ^ d) (fun i _ => mono K O f hf i (2 ^ d))

/-- **Condensation, lower bound.** -/
theorem condense_low (f : Nat → R) (hf : ∀ i, O.le (f (i + 1)) (f i)) (n : Nat) :
    O.le (K.add (f 0) (ssum K (fun d => K.mul (castN K (2 ^ d)) (f (2 ^ (d + 1)))) n)) (ssum K f (2 ^ n)) := by
  rw [ssum_dyadic K f n]
  refine O.add_le_add _ _ _ _ (O.le_refl _) (LibAbelSum.ssum_le K O _ _ n (fun d _ => ?_))
  rw [← ssum_const K (f (2 ^ (d + 1))) (2 ^ d)]
  refine LibAbelSum.ssum_le K O _ _ (2 ^ d) (fun i hi => ?_)
  have e : 2 ^ d + i + (2 ^ d - i) = 2 ^ (d + 1) := by
    rw [Nat.add_assoc, add_sub_le i (2 ^ d) (Nat.le_of_lt hi), Nat.pow_succ, Nat.mul_two]
  have h := mono K O f hf (2 ^ d - i) (2 ^ d + i)
  rw [e] at h
  exact h

end LibCondense

#print axioms LibCondense.ssum_const
#print axioms LibCondense.add_sub_le
#print axioms LibCondense.mono
#print axioms LibCondense.condense_up
#print axioms LibCondense.condense_low
