/-
  lib/SsumBlock.lean — T46 shared library (G2019): block decompositions of finite sums S f N = Σ_{i<N} f i
  (LibA0Telescope.ssum), for grouping antidiagonal and series sums into blocks and dyadic shells.

    ssum_append   Σ_{i<a+b} f i = Σ_{i<a} f i + Σ_{i<b} f (a+i)
    ssum_blocks   Σ_{i<m·b} f i = Σ_{q<m} Σ_{r<b} f (q·b + r)
    ssum_dyadic   Σ_{i<2^n} f i = f 0 + Σ_{d<n} Σ_{i<2^d} f (2^d + i)
    dyadic_le     each dyadic shell ≤ B d ⇒ Σ_{i<2^n} f i ≤ f 0 + Σ_{d<n} B d     (ORing)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AntiSym
import lib.AbelSum

namespace LibSsumBlock
open DetChain LibRing YMChain LibA0Telescope

variable {R : Type} (K : CRing R)

theorem ssum_append (f : Nat → R) (a : Nat) : ∀ b, ssum K f (a + b) = K.add (ssum K f a) (ssum K (fun i => f (a + i)) b)
  | 0 => by show ssum K f a = K.add (ssum K f a) K.zero; generalize ssum K f a = A; lib_ring
  | b + 1 => by
    show K.add (ssum K f (a + b)) (f (a + b)) = K.add (ssum K f a) (K.add (ssum K (fun i => f (a + i)) b) (f (a + b)))
    rw [ssum_append f a b]
    generalize ssum K f a = A; generalize ssum K (fun i => f (a + i)) b = B; generalize f (a + b) = C
    lib_ring

/-- **Uniform blocks.** -/
theorem ssum_blocks (f : Nat → R) (b : Nat) : ∀ m, ssum K f (m * b) = ssum K (fun q => ssum K (fun r => f (q * b + r)) b) m
  | 0 => by rw [Nat.zero_mul]; rfl
  | m + 1 => by
    rw [Nat.succ_mul, ssum_append K f (m * b) b, ssum_blocks f b m]
    rfl

/-- **Dyadic shells.** -/
theorem ssum_dyadic (f : Nat → R) : ∀ n, ssum K f (2 ^ n)
    = K.add (f 0) (ssum K (fun d => ssum K (fun i => f (2 ^ d + i)) (2 ^ d)) n)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; lib_ring
  | n + 1 => by
    rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n from by rw [Nat.pow_succ, Nat.mul_two],
      ssum_append K f (2 ^ n) (2 ^ n), ssum_dyadic f n]
    show _ = K.add (f 0) (K.add (ssum K (fun d => ssum K (fun i => f (2 ^ d + i)) (2 ^ d)) n)
      (ssum K (fun i => f (2 ^ n + i)) (2 ^ n)))
    generalize ssum K (fun d => ssum K (fun i => f (2 ^ d + i)) (2 ^ d)) n = A
    generalize ssum K (fun i => f (2 ^ n + i)) (2 ^ n) = B
    lib_ring

variable (O : ORing K)

theorem dyadic_le (f B : Nat → R) (n : Nat) (hB : ∀ d, d < n → O.le (ssum K (fun i => f (2 ^ d + i)) (2 ^ d)) (B d)) :
    O.le (ssum K f (2 ^ n)) (K.add (f 0) (ssum K B n)) := by
  rw [ssum_dyadic K f n]
  exact O.add_le_add _ _ _ _ (O.le_refl _) (LibAbelSum.ssum_le K O _ _ n hB)

end LibSsumBlock

#print axioms LibSsumBlock.ssum_append
#print axioms LibSsumBlock.ssum_blocks
#print axioms LibSsumBlock.ssum_dyadic
#print axioms LibSsumBlock.dyadic_le
