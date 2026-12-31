/-
  lib/AntiSym.lean — T46 shared library (G2005–G2006): antidiagonal sums, last-term split, symmetry, truncated
  Cauchy product.

    anti_last    anti F (T+1) = anti (fun j k => F j (k+1)) T + F (T+1) 0
    anti_swap    anti F T = anti (fun j k => F k j) T
    ssum_mul_r   (Σ_{i<n} f i)·c = Σ_{i<n} f i·c
    prod_ssum    (Σ_{j<n} a j)(Σ_{k<m} b k) = Σ_{j<n} Σ_{k<m} a j·b k
    anti_eq_ssum anti F T = Σ_{j<T+1} F j (T − j)
    cauchy_trunc a j = 0 (j ≥ n), b k = 0 (k ≥ n) ⇒ (Σ_{j<n} a j)(Σ_{k<n} b k) = Σ_{T<2n} Σ_{j+k=T} a j·b k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AntiTri

namespace LibAntiSym
open DetChain LibRing LibA0Telescope LibAntiTri

variable {R : Type} (K : CRing R)

theorem anti_last : ∀ T (F : Nat → Nat → R), anti K F (T + 1) = K.add (anti K (fun j k => F j (k + 1)) T) (F (T + 1) 0)
  | 0, F => by
    show K.add (F 0 1) (F 1 0) = K.add (F 0 1) (F 1 0); rfl
  | T + 1, F => by
    show K.add (F 0 (T + 2)) (anti K (fun j k => F (j + 1) k) (T + 1))
      = K.add (K.add (F 0 (T + 2)) (anti K (fun j k => F (j + 1) (k + 1)) T)) (F (T + 2) 0)
    rw [anti_last T (fun j k => F (j + 1) k)]
    show K.add (F 0 (T + 2)) (K.add (anti K (fun j k => F (j + 1) (k + 1)) T) (F (T + 2) 0))
      = K.add (K.add (F 0 (T + 2)) (anti K (fun j k => F (j + 1) (k + 1)) T)) (F (T + 2) 0)
    generalize anti K (fun j k => F (j + 1) (k + 1)) T = A
    generalize F 0 (T + 2) = B; generalize F (T + 2) 0 = C
    lib_ring

theorem anti_swap : ∀ T (F : Nat → Nat → R), anti K F T = anti K (fun j k => F k j) T
  | 0, _ => rfl
  | T + 1, F => by
    rw [anti_last K T (fun j k => F k j)]
    show K.add (F 0 (T + 1)) (anti K (fun j k => F (j + 1) k) T) = K.add (anti K (fun j k => F (k + 1) j) T) (F 0 (T + 1))
    rw [anti_swap T (fun j k => F (j + 1) k)]
    generalize anti K (fun j k => F (k + 1) j) T = A
    lib_ring

theorem ssum_mul_r (c : R) (f : Nat → R) : ∀ n, K.mul (ssum K f n) c = ssum K (fun i => K.mul (f i) c) n
  | 0 => by show K.mul K.zero c = K.zero; lib_ring
  | n + 1 => by
    show K.mul (K.add (ssum K f n) (f n)) c = K.add (ssum K (fun i => K.mul (f i) c) n) (K.mul (f n) c)
    rw [← ssum_mul_r c f n]; generalize ssum K f n = A; lib_ring

theorem ssum_mul_l (c : R) (f : Nat → R) : ∀ n, K.mul c (ssum K f n) = ssum K (fun i => K.mul c (f i)) n
  | 0 => by show K.mul c K.zero = K.zero; lib_ring
  | n + 1 => by
    show K.mul c (K.add (ssum K f n) (f n)) = K.add (ssum K (fun i => K.mul c (f i)) n) (K.mul c (f n))
    rw [← ssum_mul_l c f n]; generalize ssum K f n = A; lib_ring

theorem ssum_ext (f g : Nat → R) (h : ∀ i, f i = g i) : ∀ n, ssum K f n = ssum K g n
  | 0 => rfl
  | n + 1 => by show K.add (ssum K f n) (f n) = K.add (ssum K g n) (g n); rw [ssum_ext f g h n, h n]

theorem prod_ssum (a b : Nat → R) (n m : Nat) :
    K.mul (ssum K a n) (ssum K b m) = ssum K (fun j => ssum K (fun k => K.mul (a j) (b k)) m) n := by
  rw [ssum_mul_r K (ssum K b m) a n]
  exact ssum_ext K _ _ (fun j => ssum_mul_l K (a j) b m) n

/-- **Truncated Cauchy product.** -/
theorem cauchy_trunc (a b : Nat → R) (n : Nat) (ha : ∀ j, n ≤ j → a j = K.zero) (hb : ∀ k, n ≤ k → b k = K.zero) :
    K.mul (ssum K a n) (ssum K b n) = ssum K (anti K (fun j k => K.mul (a j) (b k))) (n + n) := by
  rw [prod_ssum K a b n n]
  exact box_anti K n (fun j k => K.mul (a j) (b k))
    (fun j k h => by rw [ha j h]; lib_ring) (fun j k h => by rw [hb k h]; lib_ring)

theorem succ_sub_succ' (T j : Nat) : T + 1 - (j + 1) = T - j := Nat.succ_sub_succ T j

/-- **Subtraction form**: Σ_{j+k=T} F j k = Σ_{j<T+1} F j (T − j). -/
theorem anti_eq_ssum : ∀ T (F : Nat → Nat → R), anti K F T = ssum K (fun j => F j (T - j)) (T + 1)
  | 0, F => by show F 0 0 = K.add K.zero (F 0 (0 - 0)); rw [Nat.sub_self]; lib_ring
  | T + 1, F => by
    rw [ssum_front K (fun j => F j (T + 1 - j)) (T + 1)]
    show K.add (F 0 (T + 1)) (anti K (fun j k => F (j + 1) k) T)
      = K.add (F 0 (T + 1 - 0)) (ssum K (fun i => F (i + 1) (T + 1 - (i + 1))) (T + 1))
    rw [anti_eq_ssum T (fun j k => F (j + 1) k)]
    rw [ssum_ext K (fun i => F (i + 1) (T + 1 - (i + 1))) (fun j => F (j + 1) (T - j))
      (fun i => by rw [succ_sub_succ' T i]) (T + 1)]
    rfl

end LibAntiSym

#print axioms LibAntiSym.anti_last
#print axioms LibAntiSym.anti_swap
#print axioms LibAntiSym.prod_ssum
#print axioms LibAntiSym.cauchy_trunc
#print axioms LibAntiSym.anti_eq_ssum

#print axioms LibAntiSym.ssum_mul_r
#print axioms LibAntiSym.ssum_mul_l
#print axioms LibAntiSym.ssum_ext
#print axioms LibAntiSym.succ_sub_succ'
