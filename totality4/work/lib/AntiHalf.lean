/-
  lib/AntiHalf.lean — T46 shared library (G2010–G2011): order facts and the half-sum form of antidiagonal sums of a
  symmetric kernel (coefficients of squares of power series: [q^T] (Σ c_n q^n)² with F j k = c j·c k).

    anti_both     anti F (T+2) = F 0 (T+2) + F (T+2) 0 + anti (fun j k => F (j+1) (k+1)) T
    anti_even     F symmetric ⇒ anti F (m+m) = 2·Σ_{i<m} F i (m+m−i) + F m m
    anti_odd      F symmetric ⇒ anti F (m+m+1) = 2·Σ_{i<m+1} F i (m+m+1−i)
    anti_nn       F ≥ 0 ⇒ anti F T ≥ 0
    anti_le       F ≤ G termwise ⇒ anti F T ≤ anti G T
  (2·X is written X + X.)  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AntiSym
import lib.AbelSum

namespace LibAntiHalf
open DetChain LibRing YMChain LibA0Telescope LibAntiTri LibAntiSym

variable {R : Type} (K : CRing R)

theorem anti_both (F : Nat → Nat → R) (T : Nat) :
    anti K F (T + 2) = K.add (K.add (F 0 (T + 2)) (F (T + 2) 0)) (anti K (fun j k => F (j + 1) (k + 1)) T) := by
  show K.add (F 0 (T + 2)) (anti K (fun j k => F (j + 1) k) (T + 1)) = _
  rw [anti_last K T (fun j k => F (j + 1) k)]
  show K.add (F 0 (T + 2)) (K.add (anti K (fun j k => F (j + 1) (k + 1)) T) (F (T + 2) 0))
    = K.add (K.add (F 0 (T + 2)) (F (T + 2) 0)) (anti K (fun j k => F (j + 1) (k + 1)) T)
  generalize anti K (fun j k => F (j + 1) (k + 1)) T = A
  generalize F 0 (T + 2) = B; generalize F (T + 2) 0 = C
  lib_ring

theorem ssum_ext_lt (f g : Nat → R) : ∀ n, (∀ i, i < n → f i = g i) → ssum K f n = ssum K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (ssum K f n) (f n) = K.add (ssum K g n) (g n)
    rw [ssum_ext_lt f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem two_m (m : Nat) : m + 1 + (m + 1) = m + m + 2 := by
  lib_nat

theorem succ_sub' : ∀ (i n : Nat), i ≤ n → n + 1 - i = n - i + 1
  | 0, _, _ => rfl
  | i + 1, 0, h => absurd h (Nat.not_succ_le_zero i)
  | i + 1, n + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact succ_sub' i n (Nat.le_of_succ_le_succ h)

theorem idx (n i : Nat) (h : i ≤ n) : n + 2 - (i + 1) = n - i + 1 := by
  rw [Nat.succ_sub_succ]; exact succ_sub' i n h

theorem le_mm (m i : Nat) (h : i < m) : i ≤ m + m :=
  Nat.le_trans (Nat.le_of_lt h) (Nat.le_add_right m m)

/-- **Even antidiagonal of a symmetric kernel.** -/
theorem anti_even : ∀ m (F : Nat → Nat → R), (∀ j k, F j k = F k j) →
    anti K F (m + m) = K.add (K.add (ssum K (fun i => F i (m + m - i)) m) (ssum K (fun i => F i (m + m - i)) m)) (F m m)
  | 0, F, _ => by show F 0 0 = K.add (K.add K.zero K.zero) (F 0 0); lib_ring
  | m + 1, F, hs => by
    rw [two_m m, anti_both K F (m + m),
      anti_even m (fun j k => F (j + 1) (k + 1)) (fun j k => hs (j + 1) (k + 1)),
      ssum_front K (fun i => F i (m + m + 2 - i)) m,
      ssum_ext_lt K (fun i => F (i + 1) (m + m + 2 - (i + 1))) (fun i => F (i + 1) (m + m - i + 1)) m
        (fun i hi => by rw [idx (m + m) i (le_mm m i hi)]),
      hs (m + m + 2) 0]
    show K.add (K.add (F 0 (m + m + 2)) (F 0 (m + m + 2)))
        (K.add (K.add (ssum K (fun i => F (i + 1) (m + m - i + 1)) m) (ssum K (fun i => F (i + 1) (m + m - i + 1)) m))
          (F (m + 1) (m + 1)))
      = K.add (K.add (K.add (F 0 (m + m + 2)) (ssum K (fun i => F (i + 1) (m + m - i + 1)) m))
          (K.add (F 0 (m + m + 2)) (ssum K (fun i => F (i + 1) (m + m - i + 1)) m))) (F (m + 1) (m + 1))
    generalize ssum K (fun i => F (i + 1) (m + m - i + 1)) m = S
    generalize F 0 (m + m + 2) = a; generalize F (m + 1) (m + 1) = b
    lib_ring

theorem idx1 (n i : Nat) (h : i ≤ n) : n + 1 + 2 - (i + 1) = n + 1 - i + 1 :=
  idx (n + 1) i (Nat.le_succ_of_le h)

/-- **Odd antidiagonal of a symmetric kernel.** -/
theorem anti_odd : ∀ m (F : Nat → Nat → R), (∀ j k, F j k = F k j) →
    anti K F (m + m + 1) = K.add (ssum K (fun i => F i (m + m + 1 - i)) (m + 1)) (ssum K (fun i => F i (m + m + 1 - i)) (m + 1))
  | 0, F, hs => by
    show K.add (F 0 1) (F 1 0) = K.add (K.add K.zero (F 0 1)) (K.add K.zero (F 0 1))
    rw [hs 1 0]; lib_ring
  | m + 1, F, hs => by
    rw [show m + 1 + (m + 1) + 1 = m + m + 1 + 2 by rw [two_m m],
      anti_both K F (m + m + 1),
      anti_odd m (fun j k => F (j + 1) (k + 1)) (fun j k => hs (j + 1) (k + 1)),
      ssum_front K (fun i => F i (m + m + 1 + 2 - i)) (m + 1),
      ssum_ext_lt K (fun i => F (i + 1) (m + m + 1 + 2 - (i + 1))) (fun i => F (i + 1) (m + m + 1 - i + 1)) (m + 1)
        (fun i hi => by rw [idx1 (m + m) i (Nat.le_trans (Nat.le_of_lt_succ hi) (Nat.le_add_right m m))]),
      hs (m + m + 1 + 2) 0]
    show K.add (K.add (F 0 (m + m + 1 + 2)) (F 0 (m + m + 1 + 2)))
        (K.add (ssum K (fun i => F (i + 1) (m + m + 1 - i + 1)) (m + 1)) (ssum K (fun i => F (i + 1) (m + m + 1 - i + 1)) (m + 1)))
      = K.add (K.add (F 0 (m + m + 1 + 2)) (ssum K (fun i => F (i + 1) (m + m + 1 - i + 1)) (m + 1)))
          (K.add (F 0 (m + m + 1 + 2)) (ssum K (fun i => F (i + 1) (m + m + 1 - i + 1)) (m + 1)))
    generalize ssum K (fun i => F (i + 1) (m + m + 1 - i + 1)) (m + 1) = S
    generalize F 0 (m + m + 1 + 2) = a
    lib_ring

variable (O : ORing K)

theorem anti_nn : ∀ T (F : Nat → Nat → R), (∀ j k, O.le K.zero (F j k)) → O.le K.zero (anti K F T)
  | 0, F, h => h 0 0
  | T + 1, F, h => by
    have e := O.add_le_add _ _ _ _ (h 0 (T + 1)) (anti_nn T (fun j k => F (j + 1) k) (fun j k => h (j + 1) k))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at e
    exact e

theorem anti_le : ∀ T (F G : Nat → Nat → R), (∀ j k, O.le (F j k) (G j k)) → O.le (anti K F T) (anti K G T)
  | 0, _, _, h => h 0 0
  | T + 1, F, G, h =>
    O.add_le_add _ _ _ _ (h 0 (T + 1)) (anti_le T (fun j k => F (j + 1) k) (fun j k => G (j + 1) k) (fun j k => h (j + 1) k))

end LibAntiHalf

#print axioms LibAntiHalf.two_m
#print axioms LibAntiHalf.idx
#print axioms LibAntiHalf.anti_both
#print axioms LibAntiHalf.anti_even
#print axioms LibAntiHalf.anti_odd
#print axioms LibAntiHalf.anti_nn
#print axioms LibAntiHalf.anti_le

#print axioms LibAntiHalf.ssum_ext_lt
#print axioms LibAntiHalf.succ_sub'
#print axioms LibAntiHalf.le_mm
#print axioms LibAntiHalf.idx1
