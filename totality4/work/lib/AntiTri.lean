/-
  lib/AntiTri.lean — T46 shared library (G2004, for agent3 G56e-4b5 (1)): rectangle sums regrouped by antidiagonals.

  anti F T = Σ_{j+k=T} F j k (same recursion as agent3 ym/HeatPair.anti), S = LibA0Telescope.ssum:
    tri_succ       Σ_{T<N+1} anti F T = Σ_{k<N+1} F 0 k + Σ_{T<N} anti F' T        (F' j k = F (j+1) k)
    tri_rows       Σ_{T<N} anti F T = rows F N   (rows F N = Σ_{j<N} Σ_{k<N−j} F j k, by recursion)
    ssum_front     Σ_{i<a+1} g i = g 0 + Σ_{i<a} g (i+1)
    ssum_pad       g k = 0 for k ≥ b ⇒ Σ_{i<b+a} g i = Σ_{i<b} g i
    rect_anti      F j k = 0 unless j < a, k < b ⇒ Σ_{j<a} Σ_{k<b} F j k = Σ_{T<b+a} anti F T
    box_anti       the square case a = b = n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.A0Telescope

namespace LibAntiTri
open DetChain LibRing LibA0Telescope

variable {R : Type} (K : CRing R)

def anti (f : Nat → Nat → R) : Nat → R
  | 0 => f 0 0
  | T + 1 => K.add (f 0 (T + 1)) (anti (fun j k => f (j + 1) k) T)

def rows (F : Nat → Nat → R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (ssum K (F 0) (N + 1)) (rows (fun j k => F (j + 1) k) N)

theorem tri_succ (F : Nat → Nat → R) : ∀ N, ssum K (anti K F) (N + 1)
    = K.add (ssum K (F 0) (N + 1)) (ssum K (anti K (fun j k => F (j + 1) k)) N)
  | 0 => by
    show K.add K.zero (F 0 0) = K.add (K.add K.zero (F 0 0)) K.zero
    lib_ring
  | N + 1 => by
    show K.add (ssum K (anti K F) (N + 1)) (K.add (F 0 (N + 1)) (anti K (fun j k => F (j + 1) k) N))
      = K.add (K.add (ssum K (F 0) (N + 1)) (F 0 (N + 1)))
          (K.add (ssum K (anti K (fun j k => F (j + 1) k)) N) (anti K (fun j k => F (j + 1) k) N))
    rw [tri_succ F N]
    generalize ssum K (F 0) (N + 1) = A; generalize ssum K (anti K (fun j k => F (j + 1) k)) N = B
    generalize anti K (fun j k => F (j + 1) k) N = C
    lib_ring

theorem tri_rows : ∀ N (F : Nat → Nat → R), ssum K (anti K F) N = rows K F N
  | 0, _ => rfl
  | N + 1, F => by
    rw [tri_succ K F N, tri_rows N (fun j k => F (j + 1) k)]; rfl

theorem ssum_front (g : Nat → R) : ∀ a, ssum K g (a + 1) = K.add (g 0) (ssum K (fun i => g (i + 1)) a)
  | 0 => by show K.add K.zero (g 0) = K.add (g 0) K.zero; lib_ring
  | a + 1 => by
    show K.add (ssum K g (a + 1)) (g (a + 1)) = K.add (g 0) (K.add (ssum K (fun i => g (i + 1)) a) (g (a + 1)))
    rw [ssum_front g a]
    generalize ssum K (fun i => g (i + 1)) a = A
    lib_ring

theorem ssum_pad (g : Nat → R) (b : Nat) (hg : ∀ k, b ≤ k → g k = K.zero) : ∀ a, ssum K g (b + a) = ssum K g b
  | 0 => rfl
  | a + 1 => by
    show K.add (ssum K g (b + a)) (g (b + a)) = ssum K g b
    rw [ssum_pad g b hg a, hg (b + a) (Nat.le_add_right b a)]
    generalize ssum K g b = A
    lib_ring

theorem ssum_zero (g : Nat → R) (hg : ∀ k, g k = K.zero) : ∀ n, ssum K g n = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (ssum K g n) (g n) = K.zero
    rw [ssum_zero g hg n, hg n]; lib_ring

theorem rows_zero : ∀ N (F : Nat → Nat → R), (∀ j k, F j k = K.zero) → rows K F N = K.zero
  | 0, _, _ => rfl
  | N + 1, F, h => by
    show K.add (ssum K (F 0) (N + 1)) (rows K (fun j k => F (j + 1) k) N) = K.zero
    rw [ssum_zero K (F 0) (h 0) (N + 1), rows_zero N (fun j k => F (j + 1) k) (fun j k => h (j + 1) k)]
    lib_ring

/-- **Rectangle = antidiagonals** (F supported in [0, a) × [0, b)). -/
theorem rect_rows (b : Nat) : ∀ a (F : Nat → Nat → R), (∀ j k, a ≤ j → F j k = K.zero) → (∀ j k, b ≤ k → F j k = K.zero) →
    ssum K (fun j => ssum K (F j) b) a = rows K F (b + a)
  | 0, F, hj, _ => (rows_zero K b F (fun j k => hj j k (Nat.zero_le j))).symm
  | a + 1, F, hj, hk => by
    rw [ssum_front K (fun j => ssum K (F j) b) a]
    show K.add (ssum K (F 0) b) (ssum K (fun j => ssum K (F (j + 1)) b) a)
      = K.add (ssum K (F 0) (b + a + 1)) (rows K (fun j k => F (j + 1) k) (b + a))
    rw [rect_rows b a (fun j k => F (j + 1) k) (fun j k h => hj (j + 1) k (Nat.succ_le_succ h)) (fun j k h => hk (j + 1) k h)]
    rw [show b + a + 1 = b + (a + 1) from rfl, ssum_pad K (F 0) b (fun k h => hk 0 k h) (a + 1)]

theorem rect_anti (a b : Nat) (F : Nat → Nat → R) (hj : ∀ j k, a ≤ j → F j k = K.zero) (hk : ∀ j k, b ≤ k → F j k = K.zero) :
    ssum K (fun j => ssum K (F j) b) a = ssum K (anti K F) (b + a) := by
  rw [tri_rows K (b + a) F]; exact rect_rows K b a F hj hk

/-- **Square = antidiagonals.** -/
theorem box_anti (n : Nat) (F : Nat → Nat → R) (hj : ∀ j k, n ≤ j → F j k = K.zero) (hk : ∀ j k, n ≤ k → F j k = K.zero) :
    ssum K (fun j => ssum K (F j) n) n = ssum K (anti K F) (n + n) :=
  rect_anti K n n F hj hk

end LibAntiTri

#print axioms LibAntiTri.tri_succ
#print axioms LibAntiTri.tri_rows
#print axioms LibAntiTri.ssum_front
#print axioms LibAntiTri.ssum_pad
#print axioms LibAntiTri.rect_anti
#print axioms LibAntiTri.box_anti

#print axioms LibAntiTri.ssum_zero
#print axioms LibAntiTri.rows_zero
#print axioms LibAntiTri.rect_rows
