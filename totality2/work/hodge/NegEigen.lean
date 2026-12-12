/-
  hodge/NegEigen.lean — T41 (goal G529b, piece a of the general-proof plan): eigenvectors of a negacyclic Hankel
  matrix A[i][j] = a(i + j), a(k + q) = −a(k), over a commutative ring. For ζ with ζ^q = −1:
    per_sum    g(k + q) = g(k)  ⇒  Σ_{i<q} g(i + j) = Σ_{i<q} g(i)          (periodic sums are shift invariant)
    pw_add     ζ^(k+n) = ζ^k·ζ^n
    neg_eigen  ζ^j · Σ_{i<q} ζ^i·a(i + j) = Σ_{k<q} ζ^k·a(k)   for every j,
  i.e. the row vector (ζ^i)_{i<q} times A is λ_ζ·(ζ^(−j))_j with λ_ζ = Σ_k ζ^k a(k). Over the q-th roots of −1 these
  are the odd-character factors of the Maillet determinant (with a(k) = 2γ_k − p in log order, λ_ζ is a multiple of
  B_{1,χ}). Lean 4 core plus hodge/HalfPair (sum_shift), lib/RingTac.
-/
import hodge.HalfPair

namespace NegEigen
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R)

theorem sum_congr (f g : Nat → R) (h : ∀ i, f i = g i) : ∀ n, sumN K f n = sumN K g n
  | 0 => rfl
  | n + 1 => by
    show K.add (sumN K f n) (f n) = K.add (sumN K g n) (g n)
    rw [sum_congr f g h n, h n]

theorem idx (i j : Nat) : i + 1 + j = i + (j + 1) :=
  (Nat.succ_add i j).trans (Nat.add_succ i j).symm

/-- **Shift invariance of periodic sums.** -/
theorem per_sum (q : Nat) (g : Nat → R) (hg : ∀ k, g (k + q) = g k) : ∀ j,
    sumN K (fun i => g (i + j)) q = sumN K g q
  | 0 => rfl
  | j + 1 => by
    have ih := per_sum q g hg j
    -- Σ_{i<q+1} g(i + j) two ways
    have a1 := HalfPair.sum_shift K (fun i => g (i + j)) q
    have a2 : sumN K (fun i => g (i + j)) (q + 1) = K.add (sumN K (fun i => g (i + j)) q) (g (q + j)) := rfl
    have e0 : g (q + j) = g (0 + j) := by
      rw [Nat.add_comm q j, hg j, Nat.zero_add]
    have e1 : sumN K (fun i => g (i + 1 + j)) q = sumN K (fun i => g (i + (j + 1))) q :=
      sum_congr K (fun i => g (i + 1 + j)) (fun i => g (i + (j + 1))) (fun i => by rw [idx i j]) q
    rw [e1] at a1
    rw [a2, e0] at a1
    -- a1 : S + g j = g j + T  ⇒  T = S
    have t : sumN K (fun i => g (i + (j + 1))) q = sumN K (fun i => g (i + j)) q := by
      have c : sumN K (fun i => g (i + (j + 1))) q
          = K.add (K.add (g (0 + j)) (sumN K (fun i => g (i + (j + 1))) q)) (K.neg (g (0 + j))) := by lib_ring
      rw [c, ← a1]; lib_ring
    rw [t, ih]

theorem pw_add (z : R) (k : Nat) : ∀ n, pw K z (k + n) = K.mul (pw K z k) (pw K z n)
  | 0 => by show pw K z k = K.mul (pw K z k) K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K z (k + n)) z = K.mul (pw K z k) (K.mul (pw K z n) z)
    rw [pw_add z k n]; lib_ring

theorem sum_mul (c : R) (f : Nat → R) : ∀ n, K.mul c (sumN K f n) = sumN K (fun i => K.mul c (f i)) n
  | 0 => by show K.mul c K.zero = K.zero; lib_ring
  | n + 1 => by
    show K.mul c (K.add (sumN K f n) (f n)) = K.add (sumN K (fun i => K.mul c (f i)) n) (K.mul c (f n))
    rw [← sum_mul c f n]; lib_ring

/-- **Eigenvector of a negacyclic Hankel matrix**: ζ^q = −1 ⇒ ζ^j·Σ_{i<q} ζ^i a(i + j) = Σ_{k<q} ζ^k a(k). -/
theorem neg_eigen (q : Nat) (a : Nat → R) (z : R) (ha : ∀ k, a (k + q) = K.neg (a k))
    (hz : pw K z q = K.neg K.one) (j : Nat) :
    K.mul (pw K z j) (sumN K (fun i => K.mul (pw K z i) (a (i + j))) q)
      = sumN K (fun k => K.mul (pw K z k) (a k)) q := by
  have hg : ∀ k, K.mul (pw K z (k + q)) (a (k + q)) = K.mul (pw K z k) (a k) := by
    intro k
    rw [pw_add K z k q, hz, ha k]; lib_ring
  rw [sum_mul K (pw K z j)]
  have e := sum_congr K (fun i => K.mul (pw K z j) (K.mul (pw K z i) (a (i + j))))
      (fun i => K.mul (pw K z (i + j)) (a (i + j))) (fun i => by
    show K.mul (pw K z j) (K.mul (pw K z i) (a (i + j))) = K.mul (pw K z (i + j)) (a (i + j))
    rw [pw_add K z i j]; lib_ring) q
  rw [e]
  exact per_sum K q (fun k => K.mul (pw K z k) (a k)) hg j

end Gen
end NegEigen

#print axioms NegEigen.sum_congr
#print axioms NegEigen.idx
#print axioms NegEigen.per_sum
#print axioms NegEigen.pw_add
#print axioms NegEigen.sum_mul
#print axioms NegEigen.neg_eigen
