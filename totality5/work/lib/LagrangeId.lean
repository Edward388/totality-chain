/-
  lib/LagrangeId.lean — T46 shared library, cycle 366 (G44): Lagrange's identity.

    lagrange_id    (Σa_i²)(Σb_i²) − (Σa_ib_i)² = Σ_{j<n} Σ_{i<j} (a_ib_j − a_jb_i)²      (any commutative ring)
  (Induction on n, appending at the end of rng. Over an ordered field: the equality case of Cauchy–Schwarz and Gram determinant ≥ 0.)
  Lean 4 core only, no axioms.
-/
import lib.Companion

namespace LibLagrangeId
open DetChain LibRing LibSum LibSemi LibDetRankOne

variable {R : Type} (K : CRing R) (a b : Nat → R)

def S (f : Nat → R) (n : Nat) : R := sum (toSemi K) f (rng n)

/-- **Lagrange's identity.** -/
theorem lagrange_id : ∀ n,
    K.add (K.mul (S K (fun i => K.mul (a i) (a i)) n) (S K (fun i => K.mul (b i) (b i)) n))
        (K.neg (K.mul (S K (fun i => K.mul (a i) (b i)) n) (S K (fun i => K.mul (a i) (b i)) n)))
      = S K (fun j => S K (fun i => K.mul (K.add (K.mul (a i) (b j)) (K.neg (K.mul (a j) (b i))))
            (K.add (K.mul (a i) (b j)) (K.neg (K.mul (a j) (b i))))) j) n
  | 0 => by show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero; lib_ring
  | n + 1 => by
    unfold S
    rw [sum_snoc, sum_snoc, sum_snoc, sum_snoc]
    have ih := lagrange_id n
    unfold S at ih
    -- new inner sum Σ_{i<n} (a_i b_n − a_n b_i)²
    have inner : sum (toSemi K) (fun i => K.mul (K.add (K.mul (a i) (b n)) (K.neg (K.mul (a n) (b i))))
          (K.add (K.mul (a i) (b n)) (K.neg (K.mul (a n) (b i))))) (rng n)
        = K.add (K.add (K.mul (K.mul (b n) (b n)) (sum (toSemi K) (fun i => K.mul (a i) (a i)) (rng n)))
            (K.mul (K.mul (a n) (a n)) (sum (toSemi K) (fun i => K.mul (b i) (b i)) (rng n))))
            (K.mul (K.neg (K.add (K.mul (a n) (b n)) (K.mul (a n) (b n)))) (sum (toSemi K) (fun i => K.mul (a i) (b i)) (rng n))) := by
      rw [sum_ext (toSemi K) _ (fun i => K.add (K.add (K.mul (K.mul (b n) (b n)) (K.mul (a i) (a i)))
          (K.mul (K.mul (a n) (a n)) (K.mul (b i) (b i))))
          (K.mul (K.neg (K.add (K.mul (a n) (b n)) (K.mul (a n) (b n)))) (K.mul (a i) (b i)))) (fun i => by lib_ring)]
      rw [LibDetRow.sum_addK K, LibDetRow.sum_addK K]
      have ms : ∀ (c : R) (f : Nat → R), sum (toSemi K) (fun i => K.mul c (f i)) (rng n) = K.mul c (sum (toSemi K) f (rng n)) :=
        fun c f => (mul_sum (toSemi K) c f (rng n)).symm
      rw [ms, ms, ms]
    rw [inner, ← ih]
    generalize sum (toSemi K) (fun i => K.mul (a i) (a i)) (rng n) = A
    generalize sum (toSemi K) (fun i => K.mul (b i) (b i)) (rng n) = B
    generalize sum (toSemi K) (fun i => K.mul (a i) (b i)) (rng n) = C
    lib_ring

end LibLagrangeId

#print axioms LibLagrangeId.lagrange_id
