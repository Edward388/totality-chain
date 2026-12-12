/-
  ym/ThetaDup — T45, G78m (β → ∞ cell, size side, route (f)): the duplication identity
      ϑ₃(y) ϑ₄(y) = ϑ₄(y²)²,   ϑ₃(y) = Σ_a y^{a²},  ϑ₄(y) = Σ_a (−1)^a y^{a²},
  proved on finite boxes by antidiagonal sums (rotation (a, b) ↦ (a + b, a − b) without Poisson summation).
  Part 1, the combinatorial core:
    anti_last   anti f (T+1) = anti (fun j k => f j (k+1)) T + f (T+1) 0
    anti_peel2  anti f (T+2) = (f 0 (T+2) + f (T+2) 0) + anti (fun j k => f (j+1) (k+1)) T
    anti_odd    odd antidiagonals of a parity-antisymmetric f vanish
    anti_even   the antidiagonal 2p is the antidiagonal p of the centred pair sum gE f
    dsq         |a − N|² + |a + 2c − N|² = 2 |a + c − N|² + 2 c²
    sg_add, sg_two   signs
  Lean 4 core only, no axioms.
-/
import ym.AltDiff
import ym.HeatPair

namespace ThetaDup

open YMChain LinkIntegral SU2Char HeatPair CgSplit

variable {R : Type} (K : DetChain.CRing R)

/-- peeling the last term of an antidiagonal -/
theorem anti_last : ∀ (T : Nat) (f : Nat → Nat → R),
    anti K f (T + 1) = K.add (anti K (fun j k => f j (k + 1)) T) (f (T + 1) 0)
  | 0, _ => rfl
  | T + 1, f => by
    show K.add (f 0 (T + 1 + 1)) (anti K (fun j k => f (j + 1) k) (T + 1))
      = K.add (K.add (f 0 (T + 1 + 1)) (anti K (fun j k => f (j + 1) (k + 1)) T)) (f (T + 1 + 1) 0)
    rw [anti_last T (fun j k => f (j + 1) k)]
    generalize anti K (fun j k => f (j + 1) (k + 1)) T = A
    generalize f 0 (T + 1 + 1) = B
    generalize f (T + 1 + 1) 0 = C
    lib_ring

/-- **peeling both ends** of an antidiagonal -/
theorem anti_peel2 (T : Nat) (f : Nat → Nat → R) :
    anti K f (T + 1 + 1) = K.add (K.add (f 0 (T + 1 + 1)) (f (T + 1 + 1) 0)) (anti K (fun j k => f (j + 1) (k + 1)) T) := by
  show K.add (f 0 (T + 1 + 1)) (anti K (fun j k => f (j + 1) k) (T + 1)) = _
  rw [anti_last K T (fun j k => f (j + 1) k)]
  generalize anti K (fun j k => f (j + 1) (k + 1)) T = A
  generalize f 0 (T + 1 + 1) = B
  generalize f (T + 1 + 1) 0 = C
  lib_ring

theorem odd_shift (j k m : Nat) (hm : j + k = 2 * m + 1) : j + 1 + (k + 1) = 2 * (m + 1) + 1 := by
  rw [show j + 1 + (k + 1) = j + k + 2 by lib_nat, hm]
  lib_nat

/-- **odd antidiagonals vanish** when f k j = −f j k on odd antidiagonals -/
theorem anti_odd : ∀ (p : Nat) (f : Nat → Nat → R), (∀ j k m, j + k = 2 * m + 1 → f k j = K.neg (f j k)) →
    anti K f (2 * p + 1) = K.zero
  | 0, f, h => by
    show K.add (f 0 1) (f 1 0) = K.zero
    rw [h 0 1 0 rfl]
    exact K.add_neg (f 0 1)
  | p + 1, f, h => by
    rw [show 2 * (p + 1) + 1 = 2 * p + 1 + 1 + 1 by lib_nat, anti_peel2,
      h 0 (2 * p + 1 + 1 + 1) (p + 1) (by lib_nat),
      anti_odd p (fun j k => f (j + 1) (k + 1)) (fun j k m hm => h (j + 1) (k + 1) (m + 1) (odd_shift j k m hm)),
      K.add_neg, K.zero_add]

/-- centred pair sum: gE f a 0 = f a a, gE f a (c+1) = f a (a + 2(c+1)) + f (a + 2(c+1)) a -/
def gE (f : Nat → Nat → R) (a : Nat) : Nat → R
  | 0 => f a a
  | c + 1 => K.add (f a (a + 2 * (c + 1))) (f (a + 2 * (c + 1)) a)

theorem gE_shift (f : Nat → Nat → R) : ∀ a c, gE K (fun j k => f (j + 1) (k + 1)) a c = gE K f (a + 1) c
  | _, 0 => rfl
  | a, c + 1 => by
    show K.add (f (a + 1) (a + 2 * (c + 1) + 1)) (f (a + 2 * (c + 1) + 1) (a + 1))
      = K.add (f (a + 1) (a + 1 + 2 * (c + 1))) (f (a + 1 + 2 * (c + 1)) (a + 1))
    rw [show a + 2 * (c + 1) + 1 = a + 1 + 2 * (c + 1) by lib_nat]

/-- **even antidiagonals**: Σ_{j+k=2p} f j k = Σ_{a+c=p} gE f a c -/
theorem anti_even : ∀ (p : Nat) (f : Nat → Nat → R), anti K f (2 * p) = anti K (fun a c => gE K f a c) p
  | 0, _ => rfl
  | p + 1, f => by
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by lib_nat, anti_peel2, anti_even p (fun j k => f (j + 1) (k + 1))]
    show _ = K.add (gE K f 0 (p + 1)) (anti K (fun a c => gE K f (a + 1) c) p)
    rw [anti_ext K (fun a c => gE K (fun j k => f (j + 1) (k + 1)) a c) (fun a c => gE K f (a + 1) c)
      (gE_shift K f) p]
    show _ = K.add (K.add (f 0 (0 + 2 * (p + 1))) (f (0 + 2 * (p + 1)) 0)) _
    rw [show 0 + 2 * (p + 1) = 2 * p + 1 + 1 by lib_nat]

/-- |x − N|² + 2xN = x² + N² -/
theorem dsqN : ∀ x N, dist x N * dist x N + 2 * (x * N) = x * x + N * N
  | 0, N => by show N * N + 2 * (0 * N) = 0 * 0 + N * N; lib_nat
  | x + 1, 0 => by show (x + 1) * (x + 1) + 2 * ((x + 1) * 0) = (x + 1) * (x + 1) + 0 * 0; lib_nat
  | x + 1, N + 1 => by
    show dist x N * dist x N + 2 * ((x + 1) * (N + 1)) = (x + 1) * (x + 1) + (N + 1) * (N + 1)
    have ih := dsqN x N
    generalize dist x N = D at ih ⊢
    rw [show D * D + 2 * ((x + 1) * (N + 1)) = (D * D + 2 * (x * N)) + (2 * x + 2 * N + 2) by lib_nat, ih]
    lib_nat

/-- right cancellation in ℕ (constructor injectivity only) -/
theorem add_rc {a b : Nat} : ∀ k, a + k = b + k → a = b
  | 0, h => h
  | k + 1, h => add_rc k (Nat.succ.inj h)

/-- **the rotation in ℕ**: |a − N|² + |a + 2c − N|² = 2 |a + c − N|² + 2 c² -/
theorem dsq (a c N : Nat) :
    dist a N * dist a N + dist (a + 2 * c) N * dist (a + 2 * c) N = 2 * (dist (a + c) N * dist (a + c) N) + 2 * (c * c) := by
  have h1 := dsqN a N
  have h2 := dsqN (a + 2 * c) N
  have h3 := dsqN (a + c) N
  generalize dist a N = u at h1 ⊢
  generalize dist (a + 2 * c) N = v at h2 ⊢
  generalize dist (a + c) N = w at h3 ⊢
  apply add_rc (2 * (a * N) + 2 * ((a + 2 * c) * N))
  rw [show u * u + v * v + (2 * (a * N) + 2 * ((a + 2 * c) * N)) = (u * u + 2 * (a * N)) + (v * v + 2 * ((a + 2 * c) * N))
      by lib_nat, h1, h2,
    show 2 * (w * w) + 2 * (c * c) + (2 * (a * N) + 2 * ((a + 2 * c) * N)) = 2 * (w * w + 2 * ((a + c) * N)) + 2 * (c * c)
      by lib_nat, h3]
  lib_nat

/-- (−1)^{m+n} = (−1)^m (−1)^n -/
theorem sg_add (m : Nat) : ∀ n, AltDiff.sg K (m + n) = K.mul (AltDiff.sg K m) (AltDiff.sg K n)
  | 0 => by show AltDiff.sg K m = K.mul (AltDiff.sg K m) K.one; rw [K.mul_comm, K.one_mul]
  | n + 1 => by
    show K.neg (AltDiff.sg K (m + n)) = K.mul (AltDiff.sg K m) (K.neg (AltDiff.sg K n))
    rw [sg_add m n]
    generalize AltDiff.sg K m = A
    generalize AltDiff.sg K n = B
    lib_ring

/-- (−1)^{2c} = 1 -/
theorem sg_two : ∀ c, AltDiff.sg K (2 * c) = K.one
  | 0 => rfl
  | c + 1 => by
    rw [show 2 * (c + 1) = 2 * c + 1 + 1 by lib_nat]
    show K.neg (K.neg (AltDiff.sg K (2 * c))) = K.one
    rw [sg_two c]
    lib_ring

end ThetaDup

#print axioms ThetaDup.anti_last
#print axioms ThetaDup.anti_peel2
#print axioms ThetaDup.odd_shift
#print axioms ThetaDup.anti_odd
#print axioms ThetaDup.gE_shift
#print axioms ThetaDup.anti_even
#print axioms ThetaDup.dsqN
#print axioms ThetaDup.add_rc
#print axioms ThetaDup.dsq
#print axioms ThetaDup.sg_add
#print axioms ThetaDup.sg_two
