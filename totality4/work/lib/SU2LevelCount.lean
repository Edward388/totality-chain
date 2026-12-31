/-
  lib/SU2LevelCount.lean — T46 shared library: closed level-k walks over all starts as an identity of natural numbers,
  proved by images alone (no root of unity, no ring); compare lib/SU2LevelPer.trace_all. K = 2k + 4.
    ad_self_add    |i − (i + x)| = x
    B_Fr           B(m, x) + P(m, i+x+2) = Σ_j Fr(m, |i − (x + jK)|)
    diag_term      i + i' = k  ->  V k i m i + P(2i'+2) + P(2i+2) = P(0) + P(K)
    diag_sum       Σ_(i≤k) V k i m i + 2 Σ_(i≤k) P(2i+2) = (k+1) (P(0) + P(K))
    Ev, Od         mass of the free walk on even and odd classes mod K
    mass_step      Ev(m+1) = 2 Od(m),  Od(m+1) = 2 Ev(m)
    mass           Ev(2u) = 4^u, Od(2u) = 0, Ev(2u+1) = 0
    count_E        2 Σ_(i≤k) V k i m i + 2 Ev(m) = K (P(0) + P(K))
    count_even     2 Σ_(i≤k) V k i (2u) i + 2 4^u = K (P(0) + P(K))
    count_odd      2 Σ_(i≤k) V k i (2u+1) i = K (P(0) + P(K))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelPer
import lib.SU2LevelFree

namespace LibSU2LevelCount
open LibSU2Walks LibSU2WalkImages LibSU2PathCK LibSU2PathRefl LibSU2LevelStart LibSU2LevelPer LibSU2LevelFree

theorem ad_self_add : ∀ i x, ad i (i + x) = x
  | 0, x => Nat.zero_add x
  | i + 1, x => by rw [show i + 1 + x = (i + x) + 1 by lib_nat]; exact ad_self_add i x

theorem B_Fr (k i J m x : Nat) :
    B k i J m x + P (k + k + 4) J m (i + x + 2) = sN (fun j => Fr m (ad i (x + j * (k + k + 4)))) J := by
  unfold B P
  rw [← sN_add]
  exact sN_congr _ _ (fun j => by
    rw [show i + x + 2 + j * (k + k + 4) = i + (x + j * (k + k + 4)) + 2 by lib_nat]; exact refl_path m i _) J

/-- Displacement form when the end point is i + x. -/
theorem B_up (k i J m x : Nat) :
    B k i J m (i + x) + P (k + k + 4) J m (i + i + x + 2) = P (k + k + 4) J m x := by
  have e := B_Fr k i J m (i + x)
  rw [show i + (i + x) + 2 = i + i + x + 2 by lib_nat] at e
  rw [e]
  exact sN_congr _ _ (fun j => by
    rw [show i + x + j * (k + k + 4) = i + (x + j * (k + k + 4)) by lib_nat, ad_self_add]) J

/-- **One diagonal entry.** -/
theorem diag_term (k i i' J m : Nat) (h : i + i' = k) (hJ : i + m + 2 ≤ J * (k + k + 4)) :
    V k i m i + P (k + k + 4) J m (i' + i' + 2) + P (k + k + 4) J m (i + i + 2)
      = P (k + k + 4) J m 0 + P (k + k + 4) J m (k + k + 4) := by
  have hi : i ≤ k := Nat.le.intro h
  have s := start_images k i J hi m i (i + (i' + i' + 2)) (by rw [← h]; lib_nat) (Nat.le_succ_of_le hi) hJ
  have a := B_up k i J m 0
  have b := B_up k i J m (i' + i' + 2)
  rw [show i + i + (i' + i' + 2) + 2 = k + k + 4 by rw [← h]; lib_nat] at b
  have a' : B k i J m i + P (k + k + 4) J m (i + i + 2) = P (k + k + 4) J m 0 := a
  rw [← a', ← b, ← s]
  generalize V k i m i = v; generalize B k i J m (i + (i' + i' + 2)) = c
  generalize P (k + k + 4) J m (k + k + 4) = d; generalize P (k + k + 4) J m (i + i + 2) = e
  lib_nat

theorem sN_const (c : Nat) : ∀ M, sN (fun _ => c) M = M * c
  | 0 => (Nat.zero_mul c).symm
  | M + 1 => by show sN (fun _ => c) M + c = (M + 1) * c; rw [sN_const c M, Nat.succ_mul]

/-- **The diagonal sum.** -/
theorem diag_sum (k J m : Nat) (hJ : k + m + 2 ≤ J * (k + k + 4)) :
    sN (fun i => V k i m i) (k + 1) + 2 * sN (fun i => P (k + k + 4) J m (i + i + 2)) (k + 1)
      = (k + 1) * (P (k + k + 4) J m 0 + P (k + k + 4) J m (k + k + 4)) := by
  have e := sN_rel (fun i' => P (k + k + 4) J m (i' + i' + 2)) (k + 1)
    (fun i => V k i m i + P (k + k + 4) J m (i + i + 2))
    (fun _ => P (k + k + 4) J m 0 + P (k + k + 4) J m (k + k + 4)) (fun i i' h => by
      have h' : i + i' = k := Nat.succ.inj h
      show V k i m i + P (k + k + 4) J m (i + i + 2) + P (k + k + 4) J m (i' + i' + 2) = _
      rw [← diag_term k i i' J m h' (Nat.le_trans
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le.intro h') m) 2) hJ)]
      exact Nat.add_right_comm _ _ _)
  rw [sN_const, sN_add] at e
  rw [← e]
  generalize sN (fun i => V k i m i) (k + 1) = a
  generalize sN (fun i => P (k + k + 4) J m (i + i + 2)) (k + 1) = b
  lib_nat

/-- Free walks ending in an even class mod 2k + 4. -/
def Ev (k J m : Nat) : Nat :=
  P (k + k + 4) J m 0 + P (k + k + 4) J m (k + k + 4) + 2 * sN (fun i => P (k + k + 4) J m (i + i + 2)) (k + 1)

/-- Free walks ending in an odd class mod 2k + 4. -/
def Od (k J m : Nat) : Nat := 2 * sN (fun i => P (k + k + 4) J m (i + i + 1)) (k + 2)

/-- **One step exchanges the classes and doubles the mass.** -/
theorem mass_step (k J m : Nat) (h : m < k + k + 3 + J * (k + k + 4)) :
    Ev k (J + 1) (m + 1) = 2 * Od k (J + 1) m ∧ Od k (J + 1) (m + 1) = 2 * Ev k (J + 1) m := by
  unfold Ev Od
  refine ⟨?_, ?_⟩
  · have b := P_bottom (k + k + 3) J m h
    have s1 : sN (fun i => P (k + k + 4) (J + 1) (m + 1) (i + i + 2)) (k + 1)
        = sN (fun i => P (k + k + 4) (J + 1) m (i + i + 1)) (k + 1)
          + sN (fun i => P (k + k + 4) (J + 1) m (i + 1 + (i + 1) + 1)) (k + 1) := by
      rw [← sN_add]
      exact sN_congr _ _ (fun i => by
        rw [show i + i + 2 = (i + i + 1) + 1 from rfl, P_step, show i + 1 + (i + 1) + 1 = i + i + 1 + 2 by lib_nat]) _
    have f : sN (fun i => P (k + k + 4) (J + 1) m (i + i + 1)) (k + 2)
        = P (k + k + 4) (J + 1) m 1 + sN (fun i => P (k + k + 4) (J + 1) m (i + 1 + (i + 1) + 1)) (k + 1) := sN_front _ (k + 1)
    have l : sN (fun i => P (k + k + 4) (J + 1) m (i + i + 1)) (k + 2)
        = sN (fun i => P (k + k + 4) (J + 1) m (i + i + 1)) (k + 1) + P (k + k + 4) (J + 1) m (k + k + 3) := by
      rw [show k + k + 3 = k + 1 + (k + 1) + 1 by lib_nat]; rfl
    have b' : P (k + k + 4) (J + 1) (m + 1) 0 + P (k + k + 4) (J + 1) (m + 1) (k + k + 4)
        = P (k + k + 4) (J + 1) m 1 + P (k + k + 4) (J + 1) m (k + k + 3)
          + (P (k + k + 4) (J + 1) m 1 + P (k + k + 4) (J + 1) m (k + k + 3)) := b
    rw [b', s1]
    have t : 2 * (2 * sN (fun i => P (k + k + 4) (J + 1) m (i + i + 1)) (k + 2))
        = 2 * (sN (fun i => P (k + k + 4) (J + 1) m (i + i + 1)) (k + 2)
          + sN (fun i => P (k + k + 4) (J + 1) m (i + i + 1)) (k + 2)) := by rw [two_mul' (sN _ (k + 2))]
    rw [t]
    conv => rhs; rw [Nat.mul_add]; arg 1; rw [f]
    rw [l]
    generalize P (k + k + 4) (J + 1) m 1 = a; generalize P (k + k + 4) (J + 1) m (k + k + 3) = c
    generalize sN (fun i => P (k + k + 4) (J + 1) m (i + i + 1)) (k + 1) = x
    generalize sN (fun i => P (k + k + 4) (J + 1) m (i + 1 + (i + 1) + 1)) (k + 1) = y
    lib_nat
  · have s1 : sN (fun i => P (k + k + 4) (J + 1) (m + 1) (i + i + 1)) (k + 2)
        = sN (fun i => P (k + k + 4) (J + 1) m (i + i)) (k + 2) + sN (fun i => P (k + k + 4) (J + 1) m (i + i + 2)) (k + 2) := by
      rw [← sN_add]; exact sN_congr _ _ (fun i => P_step _ _ _ _) _
    have f : sN (fun i => P (k + k + 4) (J + 1) m (i + i)) (k + 2)
        = P (k + k + 4) (J + 1) m 0 + sN (fun i => P (k + k + 4) (J + 1) m (i + i + 2)) (k + 1) := by
      rw [sN_front]
      exact congrArg (P (k + k + 4) (J + 1) m 0 + ·) (sN_congr _ _ (fun i => by
        rw [show i + 1 + (i + 1) = i + i + 2 by lib_nat]) (k + 1))
    have l : sN (fun i => P (k + k + 4) (J + 1) m (i + i + 2)) (k + 2)
        = sN (fun i => P (k + k + 4) (J + 1) m (i + i + 2)) (k + 1) + P (k + k + 4) (J + 1) m (k + k + 4) := by
      rw [show k + k + 4 = k + 1 + (k + 1) + 2 by lib_nat]; rfl
    rw [s1, f, l]
    generalize P (k + k + 4) (J + 1) m 0 = a; generalize P (k + k + 4) (J + 1) m (k + k + 4) = c
    generalize sN (fun i => P (k + k + 4) (J + 1) m (i + i + 2)) (k + 1) = x
    lib_nat

theorem mass_zero (k J : Nat) : Ev k (J + 1) 0 = 1 ∧ Od k (J + 1) 0 = 0 := by
  unfold Ev Od
  refine ⟨?_, ?_⟩
  · rw [P_base0 (k + k + 3) J, P_base1 (k + k + 4) (J + 1) (k + k + 3),
      sN_zero _ (k + 1) (fun i _ => P_base1 (k + k + 4) (J + 1) (i + i + 1))]
  · rw [sN_zero _ (k + 2) (fun i _ => P_base1 (k + k + 4) (J + 1) (i + i))]

/-- **Mass by parity of the length.** -/
theorem mass (k J : Nat) : ∀ u, u + u < k + k + 4 + J * (k + k + 4) →
    Ev k (J + 1) (u + u) = 4 ^ u ∧ Od k (J + 1) (u + u) = 0
  | 0, _ => mass_zero k J
  | u + 1, h => by
    rw [show u + 1 + (u + 1) = u + u + 1 + 1 by lib_nat] at h ⊢
    have h1 : u + u + 1 < k + k + 3 + J * (k + k + 4) :=
      Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le h (Nat.le_of_eq (by lib_nat)))
    have ih := mass k J u (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))
    have s := mass_step k J (u + u) (Nat.lt_of_succ_lt h1)
    have s' := mass_step k J (u + u + 1) h1
    rw [s'.1, s'.2, s.1, s.2, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    show 2 * (2 * 4 ^ u) = 4 ^ u * 4
    generalize 4 ^ u = x; lib_nat

/-- **Closed walks and even mass.** -/
theorem count_E (k J m : Nat) (hJ : k + m + 2 ≤ J * (k + k + 4)) :
    2 * sN (fun i => V k i m i) (k + 1) + 2 * Ev k J m
      = (k + k + 4) * (P (k + k + 4) J m 0 + P (k + k + 4) J m (k + k + 4)) := by
  have d := diag_sum k J m hJ
  unfold Ev
  generalize P (k + k + 4) J m 0 + P (k + k + 4) J m (k + k + 4) = q at d ⊢
  generalize sN (fun i => V k i m i) (k + 1) = t at d ⊢
  generalize 2 * sN (fun i => P (k + k + 4) J m (i + i + 2)) (k + 1) = s at d ⊢
  rw [show 2 * t + 2 * (q + s) = 2 * (t + s) + 2 * q by lib_nat, d]; lib_nat

theorem reach (k m : Nat) : k + m + 2 ≤ (m + 1) * (k + k + 4) := by
  rw [show (m + 1) * (k + k + 4) = k + m + 2 + (m * (k + k + 3) + k + 2) by lib_nat]; exact Nat.le_add_right _ _

theorem reach' (k m : Nat) : m < k + k + 4 + m * (k + k + 4) := by
  rw [show k + k + 4 + m * (k + k + 4) = m + 1 + (m * (k + k + 3) + k + k + 3) by lib_nat]; exact Nat.le_add_right _ _

/-- **Even length 2u, every u.** -/
theorem count_even (k u : Nat) :
    2 * sN (fun i => V k i (u + u) i) (k + 1) + 2 * 4 ^ u
      = (k + k + 4) * (P (k + k + 4) (u + u + 1) (u + u) 0 + P (k + k + 4) (u + u + 1) (u + u) (k + k + 4)) := by
  rw [← count_E k (u + u + 1) (u + u) (reach k (u + u)), (mass k (u + u) u (reach' k (u + u))).1]

/-- **Odd length: both sides vanish with the even mass.** -/
theorem count_odd (k u : Nat) :
    2 * sN (fun i => V k i (u + u + 1) i) (k + 1)
      = (k + k + 4) * (P (k + k + 4) (u + u + 1 + 1) (u + u + 1) 0 + P (k + k + 4) (u + u + 1 + 1) (u + u + 1) (k + k + 4)) := by
  have hb := reach' k (u + u + 1)
  have hs : u + u < k + k + 3 + (u + u + 1) * (k + k + 4) :=
    Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hb (Nat.le_of_eq (by lib_nat)))
  have e : Ev k (u + u + 1 + 1) (u + u + 1) = 0 := by
    rw [(mass_step k (u + u + 1) (u + u) hs).1, (mass k (u + u + 1) u (Nat.lt_of_succ_lt hb)).2]
  rw [← count_E k (u + u + 1 + 1) (u + u + 1) (reach k (u + u + 1)), e]; rfl

/-- **Spot checks: 4 closed walks of length 2 and 8 of length 4 on three vertices.** -/
theorem count_check : sN (fun i => V 2 i 2 i) 3 = 4 ∧ sN (fun i => V 2 i 4 i) 3 = 8 ∧ Ev 2 2 4 = 16 ∧ Od 2 2 5 = 32 := by decide

end LibSU2LevelCount

#print axioms LibSU2LevelCount.ad_self_add
#print axioms LibSU2LevelCount.B_up
#print axioms LibSU2LevelCount.diag_term
#print axioms LibSU2LevelCount.diag_sum
#print axioms LibSU2LevelCount.mass_step
#print axioms LibSU2LevelCount.mass_zero
#print axioms LibSU2LevelCount.mass
#print axioms LibSU2LevelCount.count_E
#print axioms LibSU2LevelCount.count_even
#print axioms LibSU2LevelCount.count_odd
#print axioms LibSU2LevelCount.count_check

#print axioms LibSU2LevelCount.B_Fr
#print axioms LibSU2LevelCount.sN_const
#print axioms LibSU2LevelCount.reach
#print axioms LibSU2LevelCount.reach'
