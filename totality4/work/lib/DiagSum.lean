/-
  lib/DiagSum.lean — T46 shared library (G924a): square double sum as a sum over diagonals (any commutative ring).

    sq_succ        Σ_{a,b<n+1} F = Σ_{a,b<n} F + Σ_{a<n} F(a,n) + Σ_{b<n+1} F(n,b)
    tri_split      Σ_{b<n} Σ_{a<b} F(a,b) + Σ_{a<n} Σ_{b<a+1} F(a,b) = Σ_{a,b<n} F
    diag_split     if F vanishes outside [0,n)²
                   Σ_{a,b<n} F(a,b) = Σ_{k<n} Σ_{b<n} F(b+k, b) + Σ_{k<n} Σ_{a<n} F(a, a+k+1)
  (Used when collecting the z = w specialization of the Jacobi triple product by k = a − b.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Sum
import lib.RingTac

namespace LibDiagSum
open DetChain LibRing LibSum LibSemi

variable {R : Type} (K : CRing R)

def D (F : Nat → Nat → R) (n : Nat) : R := sum (toSemi K) (fun a => sum (toSemi K) (fun b => F a b) (rng n)) (rng n)

theorem sq_succ (F : Nat → Nat → R) (n : Nat) :
    D K F (n + 1) = K.add (K.add (D K F n) (sum (toSemi K) (fun a => F a n) (rng n))) (sum (toSemi K) (fun b => F n b) (rng (n + 1))) := by
  unfold D
  rw [sum_rng_succ (toSemi K) _ n]
  have e : sum (toSemi K) (fun a => sum (toSemi K) (fun b => F a b) (rng (n + 1))) (rng n)
      = K.add (sum (toSemi K) (fun a => sum (toSemi K) (fun b => F a b) (rng n)) (rng n)) (sum (toSemi K) (fun a => F a n) (rng n)) := by
    rw [sum_ext (toSemi K) _ _ (fun a => sum_rng_succ (toSemi K) (fun b => F a b) n) _]
    exact sum_add (toSemi K) _ _ _
  rw [e]; rfl

theorem tri_split (F : Nat → Nat → R) : ∀ n,
    K.add (sum (toSemi K) (fun b => sum (toSemi K) (fun a => F a b) (rng b)) (rng n))
      (sum (toSemi K) (fun a => sum (toSemi K) (fun b => F a b) (rng (a + 1))) (rng n)) = D K F n
  | 0 => by show K.add K.zero K.zero = K.zero; lib_ring
  | n + 1 => by
    rw [sq_succ, ← tri_split F n, sum_rng_succ (toSemi K) _ n, sum_rng_succ (toSemi K) _ n]
    show K.add (K.add _ (sum (toSemi K) (fun a => F a n) (rng n))) (K.add _ (sum (toSemi K) (fun b => F n b) (rng (n + 1))))
      = K.add (K.add (K.add _ _) _) _
    generalize sum (toSemi K) (fun a => F a n) (rng n) = A
    generalize sum (toSemi K) (fun b => F n b) (rng (n + 1)) = B
    lib_ring

theorem add_comm_nat (a b : Nat) : a + b = b + a := Nat.add_comm a b

/-- If the support is inside [0,n)², extending a single-row sum does not change it. -/
theorem row_ext (F : Nat → Nat → R) (n : Nat) (hF : ∀ a b, n ≤ a → F a b = K.zero) (b t : Nat) :
    sum (toSemi K) (fun a => F a b) (rng (n + t)) = sum (toSemi K) (fun a => F a b) (rng n) := by
  rw [sum_rng_add (toSemi K)]
  have hz : sum (toSemi K) (fun j => F (n + j) b) (rng t) = K.zero := by
    rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => hF (n + j) b (Nat.le_add_right n j))]
    exact sum_zero (toSemi K) _
  rw [hz]; show K.add _ K.zero = _; lib_ring

theorem col_ext (F : Nat → Nat → R) (n : Nat) (hF : ∀ a b, n ≤ b → F a b = K.zero) (a t : Nat) :
    sum (toSemi K) (fun b => F a b) (rng (n + t)) = sum (toSemi K) (fun b => F a b) (rng n) := by
  rw [sum_rng_add (toSemi K)]
  have hz : sum (toSemi K) (fun j => F a (n + j)) (rng t) = K.zero := by
    rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => hF a (n + j) (Nat.le_add_right n j))]
    exact sum_zero (toSemi K) _
  rw [hz]; show K.add _ K.zero = _; lib_ring

/-- **Splitting by diagonals.** -/
theorem diag_split (F : Nat → Nat → R) (n : Nat)
    (hA : ∀ a b, n ≤ a → F a b = K.zero) (hB : ∀ a b, n ≤ b → F a b = K.zero) :
    D K F n = K.add (sum (toSemi K) (fun k => sum (toSemi K) (fun b => F (b + k) b) (rng n)) (rng n))
      (sum (toSemi K) (fun k => sum (toSemi K) (fun a => F a (a + k + 1)) (rng n)) (rng n)) := by
  -- for each column b: Σ_{k<n} F(b+k, b) = Σ_{a<n} F(a,b) − Σ_{a<b} F(a,b)
  have c1 : ∀ b, sum (toSemi K) (fun k => F (b + k) b) (rng n)
      = K.add (sum (toSemi K) (fun a => F a b) (rng n)) (K.neg (sum (toSemi K) (fun a => F a b) (rng b))) := by
    intro b
    have h := sum_rng_add (toSemi K) (fun a => F a b) b n
    rw [add_comm_nat b n, row_ext K F n hA b b] at h
    rw [h]; show _ = K.add (K.add _ _) _; lib_ring
  have c2 : ∀ a, sum (toSemi K) (fun k => F a (a + k + 1)) (rng n)
      = K.add (sum (toSemi K) (fun b => F a b) (rng n)) (K.neg (sum (toSemi K) (fun b => F a b) (rng (a + 1)))) := by
    intro a
    have h := sum_rng_add (toSemi K) (fun b => F a b) (a + 1) n
    rw [add_comm_nat (a + 1) n, col_ext K F n hB a (a + 1)] at h
    have e : sum (toSemi K) (fun j => F a (a + 1 + j)) (rng n) = sum (toSemi K) (fun k => F a (a + k + 1)) (rng n) :=
      sum_ext (toSemi K) _ _ (fun k => by rw [show a + 1 + k = a + k + 1 by rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]]) _
    rw [e] at h
    rw [h]; show _ = K.add (K.add _ _) _; lib_ring
  rw [sum_swap (toSemi K) (fun k b => F (b + k) b), sum_ext (toSemi K) _ _ c1, sum_swap (toSemi K) (fun k a => F a (a + k + 1)),
    sum_ext (toSemi K) _ _ c2]
  have t := tri_split K F n
  have u1 : sum (toSemi K) (fun b => K.add (sum (toSemi K) (fun a => F a b) (rng n)) (K.neg (sum (toSemi K) (fun a => F a b) (rng b)))) (rng n)
      = K.add (sum (toSemi K) (fun b => sum (toSemi K) (fun a => F a b) (rng n)) (rng n))
          (K.neg (sum (toSemi K) (fun b => sum (toSemi K) (fun a => F a b) (rng b)) (rng n))) := LibSum.sum_sub K _ _ _
  have u2 : sum (toSemi K) (fun a => K.add (sum (toSemi K) (fun b => F a b) (rng n)) (K.neg (sum (toSemi K) (fun b => F a b) (rng (a + 1))))) (rng n)
      = K.add (sum (toSemi K) (fun a => sum (toSemi K) (fun b => F a b) (rng n)) (rng n))
          (K.neg (sum (toSemi K) (fun a => sum (toSemi K) (fun b => F a b) (rng (a + 1))) (rng n))) := LibSum.sum_sub K _ _ _
  rw [u1, u2]
  -- Σ_bΣ_{a<n}F = D (swap), Σ_aΣ_{b<n} F = D
  have s1 : sum (toSemi K) (fun b => sum (toSemi K) (fun a => F a b) (rng n)) (rng n) = D K F n := (sum_swap (toSemi K) _ _ _).symm
  rw [s1]
  show D K F n = K.add (K.add (D K F n) (K.neg _)) (K.add (D K F n) (K.neg _))
  rw [← t]
  generalize sum (toSemi K) (fun b => sum (toSemi K) (fun a => F a b) (rng b)) (rng n) = P
  generalize sum (toSemi K) (fun a => sum (toSemi K) (fun b => F a b) (rng (a + 1))) (rng n) = Q
  lib_ring

end LibDiagSum

#print axioms LibDiagSum.sq_succ
#print axioms LibDiagSum.tri_split
#print axioms LibDiagSum.diag_split

#print axioms LibDiagSum.add_comm_nat
#print axioms LibDiagSum.row_ext
#print axioms LibDiagSum.col_ext
