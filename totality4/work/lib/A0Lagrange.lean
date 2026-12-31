/-
  lib/A0Lagrange.lean — T46 shared library (G1047c): Lagrange's identity and general tail sums for agent3's G44-A0.

  Commutative ring, X : Nat → R (X_{−1} := 0), Z, D as in LibA0Telescope:
    ssum_S          ssum agrees with LibLagrangeId.S (sums over rng)
    lagrange_D      (Σ_{i<N} X_i²)(Σ_{i<N} Z_i²) − (Σ_{i<N} X_i Z_i)² = Σ_{j<N} Σ_{i<j} D(i,j)²
    S2 i j N        Σ_{t<N} D(i+t, j+t)
    S2_eq           S2 = (X_i X_{j−1} − X_{i+N} X_{j+N−1}) + (X_{i+N−1} X_{j+N} − X_{i−1} X_j)     (any i, j)
    S2_closed       X_k = 0 for k ≥ L, L + 1 ≤ N  ⇒  S2 i j N = X_i X_{j−1} − X_{i−1} X_j
    xz_eq           X_k = 0 for k ≥ L, L ≤ M  ⇒  Σ_{i<M+1} X_i Z_i = 2 Y(M)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.A0Square
import lib.LagrangeId

namespace LibA0Lagrange
open DetChain LibRing LibA0Telescope LibA0Square

variable {R : Type} (K : CRing R)

theorem ssum_S (f : Nat → R) : ∀ N, ssum K f N = LibLagrangeId.S K f N
  | 0 => rfl
  | N + 1 => by
    rw [show LibLagrangeId.S K f (N + 1) = K.add (LibLagrangeId.S K f N) (f N) from LibSum.sum_rng_succ (LibSum.toSemi K) f N]
    show K.add (ssum K f N) (f N) = _
    rw [ssum_S f N]

variable (X : Nat → R)

theorem lagrange_D (N : Nat) :
    K.add (K.mul (ssum K (fun i => K.mul (X i) (X i)) N) (ssum K (fun i => K.mul (Z K X i) (Z K X i)) N))
        (K.neg (K.mul (ssum K (fun i => K.mul (X i) (Z K X i)) N) (ssum K (fun i => K.mul (X i) (Z K X i)) N)))
      = ssum K (fun j => ssum K (fun i => K.mul (D K X i j) (D K X i j)) j) N := by
  have h := LibLagrangeId.lagrange_id K X (Z K X) N
  rw [← ssum_S, ← ssum_S, ← ssum_S, ← ssum_S] at h
  rw [h]
  exact ssum_ext K _ _ (fun j => (ssum_S K _ j).symm) N

def rij (i j t : Nat) : R := K.mul (X (i + t)) (Xm K X (j + t))
def pij (i j t : Nat) : R := K.mul (Xm K X (i + t)) (X (j + t))

def S2 (i j N : Nat) : R := ssum K (fun t => D K X (i + t) (j + t)) N

theorem D_split2 (i j t : Nat) : D K X (i + t) (j + t)
    = K.add (sub K (rij K X i j t) (rij K X i j (t + 1))) (sub K (pij K X i j (t + 1)) (pij K X i j t)) := by
  show sub K (K.mul (X (i + t)) (K.add (Xm K X (j + t)) (X (j + t + 1)))) (K.mul (X (j + t)) (K.add (Xm K X (i + t)) (X (i + t + 1))))
    = K.add (sub K (K.mul (X (i + t)) (Xm K X (j + t))) (K.mul (X (i + t + 1)) (X (j + t))))
        (sub K (K.mul (X (i + t)) (X (j + t + 1))) (K.mul (Xm K X (i + t)) (X (j + t))))
  lib_ring

theorem S2_eq (i j N : Nat) : S2 K X i j N
    = K.add (sub K (rij K X i j 0) (rij K X i j N)) (sub K (pij K X i j N) (pij K X i j 0)) := by
  unfold S2
  rw [ssum_ext K _ _ (D_split2 K X i j) N, ssum_add, tele, tele']

theorem S2_closed (L : Nat) (hX : ∀ k, L ≤ k → X k = K.zero) (i j N : Nat) (hN : L + 1 ≤ N) :
    S2 K X i j N = sub K (K.mul (X i) (Xm K X j)) (K.mul (Xm K X i) (X j)) := by
  rw [S2_eq]
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (Nat.lt_of_lt_of_le (Nat.succ_pos L) hN)).symm⟩
  have hL : L ≤ N' := Nat.le_of_succ_le_succ hN
  show K.add (sub K (K.mul (X (i + 0)) (Xm K X (j + 0))) (K.mul (X (i + (N' + 1))) (X (j + N'))))
      (sub K (K.mul (X (i + N')) (X (j + (N' + 1)))) (K.mul (Xm K X (i + 0)) (X (j + 0)))) = _
  rw [hX (i + (N' + 1)) (Nat.le_trans hL (Nat.le_trans (Nat.le_succ N') (Nat.le_add_left _ _))),
    hX (j + (N' + 1)) (Nat.le_trans hL (Nat.le_trans (Nat.le_succ N') (Nat.le_add_left _ _)))]
  show K.add (sub K (K.mul (X i) (Xm K X j)) (K.mul K.zero (X (j + N')))) (sub K (K.mul (X (i + N')) K.zero) (K.mul (Xm K X i) (X j))) = _
  lib_ring

theorem xz_eq (L : Nat) (hX : ∀ k, L ≤ k → X k = K.zero) (M : Nat) (hM : L ≤ M) :
    ssum K (fun i => K.mul (X i) (Z K X i)) (M + 1) = K.add (Y K X M) (Y K X M) := by
  have e : ∀ i, K.mul (X i) (Z K X i) = K.add (K.mul (X i) (Xm K X i)) (K.mul (X i) (X (i + 1))) := by
    intro i; show K.mul (X i) (K.add (Xm K X i) (X (i + 1))) = _; lib_ring
  rw [ssum_ext K _ _ e, ssum_add, cross_eq]
  show K.add (Y K X M) (K.add (Y K X M) (K.mul (X M) (X (M + 1)))) = _
  rw [hX M hM]; lib_ring

end LibA0Lagrange

#print axioms LibA0Lagrange.lagrange_D
#print axioms LibA0Lagrange.S2_closed
#print axioms LibA0Lagrange.xz_eq

#print axioms LibA0Lagrange.ssum_S
#print axioms LibA0Lagrange.D_split2
#print axioms LibA0Lagrange.S2_eq
