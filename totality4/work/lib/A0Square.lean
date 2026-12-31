/-
  lib/A0Square.lean — T46 shared library (G1047b): the square sum in agent3's G44-A0.

  Commutative ring, X : Nat → R (X_{−1} := 0), c₀(N) = Σ_{i<N} X_i², Y(N) = Σ_{a<N} X_a X_{a+1}:
    sq_lin          Σ_{i<M} (a_i u − b_i v)² = u² Σa² − 2uv Σab + v² Σb²
    ssum_succ_left  Σ_{i<N+1} f i = f 0 + Σ_{i<N} f (i+1)
    msq_sum         Σ_{j<N} Σ_{i≤j} (X_i X_j − X_{i−1} X_{j+1})² = c₀(N)² + c₀(N) X_N² − Y(N)²
    msq_sum_supp    X_i = 0 for i ≥ L, L ≤ N  ⇒  the sum is c₀(N)² − Y(N)²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.A0Telescope

namespace LibA0Square
open DetChain LibRing LibA0Telescope

variable {R : Type} (K : CRing R)

theorem sq_lin (a b : Nat → R) (u v : R) : ∀ M, ssum K (fun i => K.mul (sub K (K.mul (a i) u) (K.mul (b i) v)) (sub K (K.mul (a i) u) (K.mul (b i) v))) M
    = K.add (K.add (K.mul (K.mul u u) (ssum K (fun i => K.mul (a i) (a i)) M))
        (K.neg (K.mul (K.mul (castN K 2) (K.mul u v)) (ssum K (fun i => K.mul (a i) (b i)) M))))
        (K.mul (K.mul v v) (ssum K (fun i => K.mul (b i) (b i)) M))
  | 0 => by
    show K.zero = K.add (K.add (K.mul (K.mul u u) K.zero) (K.neg (K.mul (K.mul (castN K 2) (K.mul u v)) K.zero))) (K.mul (K.mul v v) K.zero)
    lib_ring
  | M + 1 => by
    show K.add (ssum K (fun i => K.mul (sub K (K.mul (a i) u) (K.mul (b i) v)) (sub K (K.mul (a i) u) (K.mul (b i) v))) M)
        (K.mul (sub K (K.mul (a M) u) (K.mul (b M) v)) (sub K (K.mul (a M) u) (K.mul (b M) v)))
      = K.add (K.add (K.mul (K.mul u u) (K.add (ssum K (fun i => K.mul (a i) (a i)) M) (K.mul (a M) (a M))))
        (K.neg (K.mul (K.mul (castN K 2) (K.mul u v)) (K.add (ssum K (fun i => K.mul (a i) (b i)) M) (K.mul (a M) (b M))))))
        (K.mul (K.mul v v) (K.add (ssum K (fun i => K.mul (b i) (b i)) M) (K.mul (b M) (b M))))
    rw [sq_lin a b u v M]; lib_ring

theorem ssum_succ_left (f : Nat → R) : ∀ N, ssum K f (N + 1) = K.add (f 0) (ssum K (fun i => f (i + 1)) N)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; lib_ring
  | N + 1 => by
    show K.add (ssum K f (N + 1)) (f (N + 1)) = K.add (f 0) (K.add (ssum K (fun i => f (i + 1)) N) (f (N + 1)))
    rw [ssum_succ_left f N]; lib_ring

variable (X : Nat → R)

def c0 (N : Nat) : R := ssum K (fun i => K.mul (X i) (X i)) N
def Y (N : Nat) : R := ssum K (fun a => K.mul (X a) (X (a + 1))) N

def F (N : Nat) : R :=
  ssum K (fun j => ssum K (fun i => K.mul (sub K (K.mul (X i) (X j)) (K.mul (Xm K X i) (X (j + 1))))
    (sub K (K.mul (X i) (X j)) (K.mul (Xm K X i) (X (j + 1))))) (j + 1)) N

theorem cross_eq (N : Nat) : ssum K (fun i => K.mul (X i) (Xm K X i)) (N + 1) = Y K X N := by
  rw [ssum_succ_left]
  show K.add (K.mul (X 0) K.zero) (ssum K (fun i => K.mul (X (i + 1)) (X i)) N) = ssum K (fun a => K.mul (X a) (X (a + 1))) N
  rw [ssum_ext K (fun i => K.mul (X (i + 1)) (X i)) (fun a => K.mul (X a) (X (a + 1))) (fun i => by lib_ring) N]
  lib_ring

theorem msq_eq (N : Nat) : ssum K (fun i => K.mul (Xm K X i) (Xm K X i)) (N + 1) = c0 K X N := by
  rw [ssum_succ_left]
  show K.add (K.mul K.zero K.zero) (ssum K (fun i => K.mul (X i) (X i)) N) = ssum K (fun i => K.mul (X i) (X i)) N
  lib_ring

/-- **Σ_{i≤j<N} (X_i X_j − X_{i−1} X_{j+1})² = c₀² + c₀ X_N² − Y².** -/
theorem msq_sum : ∀ N, F K X N = K.add (K.add (K.mul (c0 K X N) (c0 K X N)) (K.mul (c0 K X N) (K.mul (X N) (X N))))
    (K.neg (K.mul (Y K X N) (Y K X N)))
  | 0 => by
    show K.zero = K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero (K.mul (X 0) (X 0)))) (K.neg (K.mul K.zero K.zero)); lib_ring
  | N + 1 => by
    show K.add (F K X N) (ssum K (fun i => K.mul (sub K (K.mul (X i) (X N)) (K.mul (Xm K X i) (X (N + 1))))
        (sub K (K.mul (X i) (X N)) (K.mul (Xm K X i) (X (N + 1))))) (N + 1))
      = K.add (K.add (K.mul (K.add (c0 K X N) (K.mul (X N) (X N))) (K.add (c0 K X N) (K.mul (X N) (X N))))
          (K.mul (K.add (c0 K X N) (K.mul (X N) (X N))) (K.mul (X (N + 1)) (X (N + 1)))))
        (K.neg (K.mul (K.add (Y K X N) (K.mul (X N) (X (N + 1)))) (K.add (Y K X N) (K.mul (X N) (X (N + 1))))))
    rw [msq_sum N, sq_lin K X (Xm K X) (X N) (X (N + 1)) (N + 1), cross_eq, msq_eq]
    show K.add (K.add (K.add (K.mul (c0 K X N) (c0 K X N)) (K.mul (c0 K X N) (K.mul (X N) (X N)))) (K.neg (K.mul (Y K X N) (Y K X N))))
      (K.add (K.add (K.mul (K.mul (X N) (X N)) (K.add (c0 K X N) (K.mul (X N) (X N))))
        (K.neg (K.mul (K.mul (castN K 2) (K.mul (X N) (X (N + 1)))) (Y K X N))))
        (K.mul (K.mul (X (N + 1)) (X (N + 1))) (c0 K X N))) = _
    lib_ring

theorem msq_sum_supp (L : Nat) (hX : ∀ i, L ≤ i → X i = K.zero) (N : Nat) (hN : L ≤ N) :
    F K X N = K.add (K.mul (c0 K X N) (c0 K X N)) (K.neg (K.mul (Y K X N) (Y K X N))) := by
  rw [msq_sum, hX N hN]; lib_ring

end LibA0Square

#print axioms LibA0Square.sq_lin
#print axioms LibA0Square.msq_sum
#print axioms LibA0Square.msq_sum_supp

#print axioms LibA0Square.ssum_succ_left
#print axioms LibA0Square.cross_eq
#print axioms LibA0Square.msq_eq
