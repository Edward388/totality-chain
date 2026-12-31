/-
  lib/SU2LevelPer.lean — T46 shared library: power sums of t_j = q^j + q'^j over all j < N (q a primitive N-th root of
  unity, q q' = 1, domain) for every exponent, as free walk counts Fr (lib/SU2PathRefl) summed over translates by N;
  closed level-k walks of every length.
    P N J m x      Σ_(j<J) Fr(m, x + jN)
    P_step, P_wrap, P_bottom   recursion inside, and at the origin when all translates in reach are kept
    L_per          Σ_j (q^j)^N t_j^m = Σ_j t_j^m
    L_images       a + b = N, m < (J+1) N  ->  Σ_(j<N) (q^j)^a t_j^m = N (P(m, a) + P(m, b)), J + 1 translates
    pow_all        Σ_(j<N) t_j^m = N (P(m, 0) + P(m, N)) for every m, with m + 1 translates
    trace_all      2 Σ_(i≤k) V k i m i + 2^m + (−2)^m = N (P(m, 0) + P(m, N)), N = 2k + 4, every m
    per_check      the same count in Nat at k = 1, m = 8 and k = 2, m = 10
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelShort

namespace LibSU2LevelPer
open DetChain LibRing LibCharOrth LibSU2SMatrix LibSU2VerlindeInv LibSU2Walks LibSU2WalkImages LibSU2PathCK
  LibSU2PathRefl LibSU2LevelStart LibSU2LevelTrace LibSU2LevelShort

/-- Σ_(j<J) Fr(m, x + jN). -/
def P (N J m x : Nat) : Nat := sN (fun j => Fr m (x + j * N)) J

theorem P_step (N J m x : Nat) : P N J (m + 1) (x + 1) = P N J m x + P N J m (x + 2) := by
  unfold P
  rw [← sN_add]
  exact sN_congr _ _ (fun j => by
    rw [show x + 1 + j * N = (x + j * N) + 1 by lib_nat, Fr_succ, show x + j * N + 2 = x + 2 + j * N by lib_nat]) J

/-- The translates of 1, with the first one split off. -/
theorem P_wrap (n J m : Nat) : P (n + 1) (J + 1) m 1 = Fr m 1 + P (n + 1) J m (n + 2) := by
  unfold P
  rw [sN_front, show 1 + 0 * (n + 1) = 1 by lib_nat]
  exact congrArg (Fr m 1 + ·) (sN_congr _ _ (fun j => by rw [show 1 + (j + 1) * (n + 1) = n + 2 + j * (n + 1) by lib_nat]) J)

theorem P_zero_up (n J m : Nat) :
    P (n + 1) (J + 1) (m + 1) 0 = 2 * Fr m 1 + (P (n + 1) J m n + P (n + 1) J m (n + 2)) := by
  rw [← P_step]
  unfold P
  rw [sN_front, show 0 + 0 * (n + 1) = 0 by lib_nat, Fr_succ0]
  exact congrArg (2 * Fr m 1 + ·) (sN_congr _ _ (fun j => by rw [show 0 + (j + 1) * (n + 1) = n + 1 + j * (n + 1) by lib_nat]) J)

theorem P_last (n J m x : Nat) (h : m < x + J * (n + 1)) : P (n + 1) (J + 1) m x = P (n + 1) J m x := by
  show sN (fun j => Fr m (x + j * (n + 1))) J + Fr m (x + J * (n + 1)) = _
  rw [Fr_far m _ h]; rfl

/-- **One step at the origin: both neighbours carry the same count.** -/
theorem P_bottom (n J m : Nat) (h : m < n + J * (n + 1)) :
    P (n + 1) (J + 1) (m + 1) 0 + P (n + 1) (J + 1) (m + 1) (n + 1)
      = P (n + 1) (J + 1) m 1 + P (n + 1) (J + 1) m n + (P (n + 1) (J + 1) m 1 + P (n + 1) (J + 1) m n) := by
  have h2 : m < n + 2 + J * (n + 1) := Nat.lt_of_lt_of_le h (Nat.le.intro (k := 2) (by lib_nat))
  rw [P_zero_up, P_step, P_wrap, P_last n J m n h, P_last n J m (n + 2) h2]
  generalize Fr m 1 = a; generalize P (n + 1) J m n = b; generalize P (n + 1) J m (n + 2) = c
  lib_nat

theorem P_base0 (n J : Nat) : P (n + 1) (J + 1) 0 0 = 1 := by
  unfold P
  rw [sN_front, sN_zero _ J (fun j _ => by
    show dl 0 (0 + (j + 1) * (n + 1)) = 0
    rw [show 0 + (j + 1) * (n + 1) = (n + j * (n + 1)) + 1 by lib_nat]; rfl),
    show 0 + 0 * (n + 1) = 0 by lib_nat]
  rfl

theorem P_base1 (N J x : Nat) : P N J 0 (x + 1) = 0 :=
  sN_zero _ J (fun j _ => by
    show dl 0 (x + 1 + j * N) = 0
    rw [show x + 1 + j * N = (x + j * N) + 1 by lib_nat]; rfl)

section
variable {R : Type} (K : CRing R)

theorem L_per (q q' p : R) (N m : Nat) (hN : pw K p N = K.one) : L K q q' p N N m = L K q q' p N 0 m :=
  sS_congr K _ _ (fun j => by rw [pw_swap, hN, pw_one']; rfl) N

theorem lt_pred {m n J : Nat} (h : m + 1 < (J + 1) * (n + 1)) : m < n + J * (n + 1) :=
  Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le h (Nat.le_of_eq (by lib_nat)))

/-- **Weighted power sums for every exponent: free walk counts on the N-periodic images of ±a.** -/
theorem L_images (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (n J : Nat)
    (hP : ∀ e, e + 1 < n + 1 → pw K q (e + 1) ≠ K.one) (hN : pw K q (n + 1) = K.one) :
    ∀ m a b, a + b = n + 1 → m < (J + 1) * (n + 1) →
    L K q q' q (n + 1) a m = K.mul (castN K (n + 1)) (castN K (P (n + 1) (J + 1) m a + P (n + 1) (J + 1) m b)) ∧
    L K q q' q' (n + 1) a m = K.mul (castN K (n + 1)) (castN K (P (n + 1) (J + 1) m a + P (n + 1) (J + 1) m b)) := by
  have hN' := inv_pow K q q' hq (n + 1) hN
  have b0 := L_short K hK q q' hq (n + 1) hP hN 0
  intro m
  induction m with
  | zero =>
    intro a b hab _
    match a, b with
    | 0, 0 => exact absurd hab (fun e => nomatch e)
    | 0, b + 1 =>
      rw [P_base0, P_base1]
      exact b0 0 (Nat.succ_le_succ (Nat.zero_le _))
    | a + 1, 0 =>
      have e : a + 1 = n + 1 := hab
      rw [P_base0, P_base1, e, L_per K q q' q (n + 1) 0 hN, L_per K q q' q' (n + 1) 0 hN']
      exact b0 0 (Nat.succ_le_succ (Nat.zero_le _))
    | a + 1, b + 1 =>
      rw [P_base1, P_base1]
      exact b0 (a + 1) (by rw [Nat.zero_add, ← hab]; exact Nat.le.intro (k := b) (by lib_nat))
  | succ m ih =>
    intro a b hab hm
    have hm' : m < (J + 1) * (n + 1) := Nat.lt_of_succ_lt hm
    have z : K.add (L K q q' q (n + 1) 1 m) (L K q q' q' (n + 1) 1 m)
        = K.mul (castN K (n + 1)) (castN K (P (n + 1) (J + 1) (m + 1) 0 + P (n + 1) (J + 1) (m + 1) (n + 1))) := by
      have i := ih 1 n (Nat.add_comm 1 n) hm'
      rw [i.1, i.2, P_bottom n J m (lt_pred hm),
        cadd K (P (n + 1) (J + 1) m 1 + P (n + 1) (J + 1) m n) (P (n + 1) (J + 1) m 1 + P (n + 1) (J + 1) m n)]
      generalize castN K (n + 1) = c; generalize castN K (P (n + 1) (J + 1) m 1 + P (n + 1) (J + 1) m n) = f; lib_ring
    match a, b with
    | 0, b =>
      have e : b = n + 1 := (Nat.zero_add b).symm.trans hab
      subst e
      exact ⟨(L_zero K q q' q (n + 1) m).trans z, (L_zero K q q' q' (n + 1) m).trans z⟩
    | a + 1, 0 =>
      have e : a + 1 = n + 1 := hab
      rw [e, L_per K q q' q (n + 1) (m + 1) hN, L_per K q q' q' (n + 1) (m + 1) hN',
        Nat.add_comm (P (n + 1) (J + 1) (m + 1) (n + 1))]
      exact ⟨(L_zero K q q' q (n + 1) m).trans z, (L_zero K q q' q' (n + 1) m).trans z⟩
    | x + 1, y + 1 =>
      have i2 := ih (x + 2) y (by rw [← hab]; lib_nat) hm'
      have i0 := ih x (y + 2) (by rw [← hab]; lib_nat) hm'
      have s := L_succ K q q' hq (n + 1) x m
      have e : P (n + 1) (J + 1) (m + 1) (x + 1) + P (n + 1) (J + 1) (m + 1) (y + 1)
          = (P (n + 1) (J + 1) m (x + 2) + P (n + 1) (J + 1) m y) + (P (n + 1) (J + 1) m x + P (n + 1) (J + 1) m (y + 2)) := by
        rw [P_step, P_step]
        generalize P (n + 1) (J + 1) m x = a; generalize P (n + 1) (J + 1) m (x + 2) = b
        generalize P (n + 1) (J + 1) m y = c; generalize P (n + 1) (J + 1) m (y + 2) = d
        lib_nat
      rw [s.1, s.2, i2.1, i2.2, i0.1, i0.2, e, cadd K (P (n + 1) (J + 1) m (x + 2) + P (n + 1) (J + 1) m y)]
      generalize castN K (n + 1) = c
      generalize castN K (P (n + 1) (J + 1) m (x + 2) + P (n + 1) (J + 1) m y) = f
      generalize castN K (P (n + 1) (J + 1) m x + P (n + 1) (J + 1) m (y + 2)) = g
      have r : K.add (K.mul c f) (K.mul c g) = K.mul c (K.add f g) := by lib_ring
      exact ⟨r, r⟩

/-- **Every exponent: Σ_(j<N) t_j^m = N (P(m, 0) + P(m, N)) with m + 1 translates.** -/
theorem pow_all (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (n : Nat)
    (hP : ∀ e, e + 1 < n + 1 → pw K q (e + 1) ≠ K.one) (hN : pw K q (n + 1) = K.one) (m : Nat) :
    sS K (fun j => pw K (tp K q q' j) m) (n + 1)
      = K.mul (castN K (n + 1)) (castN K (P (n + 1) (m + 1) m 0 + P (n + 1) (m + 1) m (n + 1))) := by
  rw [← (L_images K hK q q' hq n m hP hN m 0 (n + 1) (Nat.zero_add _)
    (Nat.le.intro (k := (m + 1) * n) (by lib_nat))).1]
  exact sS_congr K _ _ (fun j => by
    show _ = K.mul K.one (pw K (tp K q q' j) m)
    generalize pw K (tp K q q' j) m = x; lib_ring) (n + 1)

/-- **Closed level-k walks of every length over all starts, in free walk counts (N = 2k + 4).** -/
theorem trace_all (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (k : Nat)
    (hP : ∀ e, e + 1 < k + k + 4 → pw K q (e + 1) ≠ K.one) (hN : pw K q (k + k + 4) = K.one)
    (h0 : castN K (k + k + 4) ≠ K.zero) (m : Nat) :
    K.add (K.add (tr K k m) (tr K k m))
        (K.add (pw K (K.add K.one K.one) m) (pw K (K.add (K.neg K.one) (K.neg K.one)) m))
      = K.mul (castN K (k + k + 4)) (castN K (P (k + k + 4) (m + 1) m 0 + P (k + k + 4) (m + 1) m (k + k + 4))) :=
  (trace_formula K q q' hq k hP hN hK h0 m).trans (pow_all K hK q q' hq (k + k + 3) hP hN m)

end

/-- **The count in Nat beyond the period: k = 1, m = 8 (N = 6) and k = 2, m = 10 (N = 8).** -/
theorem per_check :
    2 * sN (fun i => V 1 i 8 i) 2 + 2 * 2 ^ 8 = 6 * (P 6 2 8 0 + P 6 2 8 6) ∧
    2 * sN (fun i => V 2 i 10 i) 3 + 2 * 2 ^ 10 = 8 * (P 8 2 10 0 + P 8 2 10 8) := by decide

end LibSU2LevelPer

#print axioms LibSU2LevelPer.P_step
#print axioms LibSU2LevelPer.P_wrap
#print axioms LibSU2LevelPer.P_zero_up
#print axioms LibSU2LevelPer.P_bottom
#print axioms LibSU2LevelPer.L_per
#print axioms LibSU2LevelPer.L_images
#print axioms LibSU2LevelPer.pow_all
#print axioms LibSU2LevelPer.trace_all
#print axioms LibSU2LevelPer.per_check

#print axioms LibSU2LevelPer.P_last
#print axioms LibSU2LevelPer.P_base0
#print axioms LibSU2LevelPer.P_base1
#print axioms LibSU2LevelPer.lt_pred
