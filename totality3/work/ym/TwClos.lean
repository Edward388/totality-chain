/-
  ym/TwClos — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 69): the determinant of a chain which is closed in
  time.
  Sites 0, ..., N + 1 with the squares of the links b_i = ρ_i σ_i between i and i + 1, b_{N+1} the link which closes the chain, and the diagonal
  p_i = ρ_i + σ_{i−1}, σ_{−1} = σ_{N+1}: ρ is a barrier which fits after one turn.  F is the determinant of the chain without the site 0.
    op       the open chain with p_0 = ρ_0 has the determinant Π ρ
    lin      raising p_0 by s adds s F
    tl       F_{m+1} − ρ_{m+1} F_m = σ_0 ⋯ σ_m
    clos     **C_{N+2} − b_{N+1} F_N = Π ρ + Π σ**
    ph       **the determinant of the closed chain, C_{N+2} − b_{N+1} F_N − 2 z with z the real part of the product of the links, is at most
             Π ρ (1 + H)²** when Π σ ≤ H² Π ρ and −z ≤ H Π ρ
  So closing the chain costs the factor (1 + H)² for a mode, H of the size of the product of the h_n of ym/TwMode2, which is exponentially small in the
  length of the chain times the mass; no factor is lost at the ends.  That such a barrier exists for the background, and the case of two coupled
  polarisations, are not treated here.  Over every (ordered) commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwBrid

namespace TwClos

open YMChain QBinom UVRec GaussLoss
open TwPiv (C C_s)
open TwTwo (Pi)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the diagonal of the barrier, with p_0 = ρ_0 + s -/
def dg (ρ σ : Nat → R) (s : R) : Nat → R
  | 0 => K.add (ρ 0) s
  | n + 1 => K.add (ρ (n + 1)) (σ n)
/-- the squares of the links -/
def lk (ρ σ : Nat → R) (n : Nat) : R := K.mul (ρ n) (σ n)
/-- the chain without the site 0 -/
def F (ρ σ : Nat → R) (n : Nat) : R := C K (fun i => K.add (ρ (i + 1)) (σ i)) (fun i => lk K ρ σ (i + 1)) n

variable (ρ σ : Nat → R)

/-- **the open chain** -/
theorem op : ∀ n, C K (dg K ρ σ K.zero) (lk K ρ σ) n = Pi K ρ n ∧ C K (dg K ρ σ K.zero) (lk K ρ σ) (n + 1) = Pi K ρ (n + 1)
  | 0 => ⟨rfl, by
      show K.add (ρ 0) K.zero = K.mul (ρ 0) K.one
      lib_ring⟩
  | n + 1 => ⟨(op n).2, by
      rw [C_s, (op n).1, (op n).2]
      show K.add (K.mul (K.add (ρ (n + 1)) (σ n)) (K.mul (ρ n) (Pi K ρ n))) (K.neg (K.mul (K.mul (ρ n) (σ n)) (Pi K ρ n))) = K.mul (ρ (n + 1)) (K.mul (ρ n) (Pi K ρ n))
      generalize Pi K ρ n = q
      lib_ring⟩

/-- **raising the first entry** -/
theorem lin (s : R) : ∀ n, C K (dg K ρ σ s) (lk K ρ σ) (n + 1) = K.add (C K (dg K ρ σ K.zero) (lk K ρ σ) (n + 1)) (K.mul s (F K ρ σ n)) ∧
    C K (dg K ρ σ s) (lk K ρ σ) (n + 2) = K.add (C K (dg K ρ σ K.zero) (lk K ρ σ) (n + 2)) (K.mul s (F K ρ σ (n + 1)))
  | 0 => ⟨by
      show K.add (ρ 0) s = K.add (K.add (ρ 0) K.zero) (K.mul s K.one)
      lib_ring, by
      show K.add (K.mul (K.add (ρ 1) (σ 0)) (K.add (ρ 0) s)) (K.neg (K.mul (lk K ρ σ 0) K.one)) =
        K.add (K.add (K.mul (K.add (ρ 1) (σ 0)) (K.add (ρ 0) K.zero)) (K.neg (K.mul (lk K ρ σ 0) K.one))) (K.mul s (K.add (ρ 1) (σ 0)))
      generalize lk K ρ σ 0 = l
      lib_ring⟩
  | n + 1 => ⟨(lin s n).2, by
      rw [C_s, C_s K (dg K ρ σ K.zero), (lin s n).1, (lin s n).2]
      have f : F K ρ σ (n + 2) = K.add (K.mul (K.add (ρ (n + 2)) (σ (n + 1))) (F K ρ σ (n + 1))) (K.neg (K.mul (lk K ρ σ (n + 1)) (F K ρ σ n))) := C_s K _ _ n
      rw [f]
      show K.add (K.mul (K.add (ρ (n + 2)) (σ (n + 1))) _) _ = K.add (K.add (K.mul (K.add (ρ (n + 2)) (σ (n + 1))) _) _) _
      generalize C K (dg K ρ σ K.zero) (lk K ρ σ) (n + 2) = a
      generalize C K (dg K ρ σ K.zero) (lk K ρ σ) (n + 1) = b
      generalize F K ρ σ (n + 1) = c
      generalize F K ρ σ n = d
      generalize lk K ρ σ (n + 1) = l
      lib_ring⟩

/-- **the part which does not grow** -/
theorem tl : ∀ m, K.add (F K ρ σ (m + 1)) (K.neg (K.mul (ρ (m + 1)) (F K ρ σ m))) = Pi K σ (m + 1)
  | 0 => by
    show K.add (K.add (ρ 1) (σ 0)) (K.neg (K.mul (ρ 1) K.one)) = K.mul (σ 0) K.one
    lib_ring
  | m + 1 => by
    have f : F K ρ σ (m + 2) = K.add (K.mul (K.add (ρ (m + 2)) (σ (m + 1))) (F K ρ σ (m + 1))) (K.neg (K.mul (lk K ρ σ (m + 1)) (F K ρ σ m))) := C_s K _ _ m
    show _ = K.mul (σ (m + 1)) (Pi K σ (m + 1))
    rw [f, ← tl m]
    show K.add (K.add (K.mul (K.add (ρ (m + 2)) (σ (m + 1))) (F K ρ σ (m + 1))) (K.neg (K.mul (K.mul (ρ (m + 1)) (σ (m + 1))) (F K ρ σ m)))) (K.neg (K.mul (ρ (m + 2)) (F K ρ σ (m + 1)))) = _
    generalize F K ρ σ (m + 1) = c
    generalize F K ρ σ m = d
    lib_ring

/-- **the closed chain** -/
theorem clos (N : Nat) : K.add (C K (dg K ρ σ (σ (N + 1))) (lk K ρ σ) (N + 2)) (K.neg (K.mul (lk K ρ σ (N + 1)) (F K ρ σ N))) = K.add (Pi K ρ (N + 2)) (Pi K σ (N + 2)) := by
  rw [(lin K ρ σ (σ (N + 1)) N).2, (op K ρ σ (N + 1)).2]
  show _ = K.add (Pi K ρ (N + 2)) (K.mul (σ (N + 1)) (Pi K σ (N + 1)))
  rw [← tl K ρ σ N]
  unfold lk
  generalize Pi K ρ (N + 2) = a
  generalize F K ρ σ (N + 1) = c
  generalize F K ρ σ N = d
  lib_ring

/-- **the cost of closing the chain** -/
theorem ph (N : Nat) (z H : R) (h1 : O.le K.zero K.one) (hσ : O.le (Pi K σ (N + 2)) (K.mul (K.mul H H) (Pi K ρ (N + 2)))) (hz : O.le (K.neg z) (K.mul H (Pi K ρ (N + 2)))) :
    O.le (K.add (K.add (C K (dg K ρ σ (σ (N + 1))) (lk K ρ σ) (N + 2)) (K.neg (K.mul (lk K ρ σ (N + 1)) (F K ρ σ N)))) (K.neg (K.mul (tw K) z)))
      (K.mul (Pi K ρ (N + 2)) (K.mul (K.add K.one H) (K.add K.one H))) := by
  rw [clos]
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hσ) (O.mul_nonneg _ _ t0 (to_sub K O _ _ hz))) ?_
  generalize Pi K ρ (N + 2) = a
  generalize Pi K σ (N + 2) = b
  unfold tw
  lib_ring

end TwClos
#print axioms TwClos.op
#print axioms TwClos.lin
#print axioms TwClos.tl
#print axioms TwClos.clos
#print axioms TwClos.ph
