/-
  lib/acc/AccW65Sum.lean — T46 shared library, P vs NP cell 5' (round 929f, W65 route (f), part 6). **Summing the
  survivors of one gate over the cross pairs.** Small gsum toolkit (gs_le, gs_add, gs_mulr, gs_mull, gs_pre, gs_shift,
  gs_swap, gs_pos) and pk: N (N + 1) <= 3 * 2^N. pair_j: for Fourier index j in {1, 2}, the survivors of a gate with
  weights below 6, summed over x < hh <= y < n, are at most 24 * S * 2^n with S the number of inputs of the gate;
  gate_sum: with j = 0, 1, 2 together at most 48 * S * 2^n. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSurvGate
namespace LibAccW65Sum
set_option autoImplicit false
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccSurvDP (sv)
open LibAccSurvGate (nz3 N3 gate_pair sv_j0)

theorem add_sub_l : ∀ (a b : Nat), a + b - a = b
  | 0, b => Nat.zero_add b
  | a + 1, b => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact add_sub_l a b

theorem gs_le (f g : Nat → Nat) : ∀ n, (∀ i, i < n → f i ≤ g i) → gsum f n ≤ gsum g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => Nat.add_le_add (gs_le f g n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem gs_add (f g : Nat → Nat) : ∀ n, gsum (fun i => f i + g i) n = gsum f n + gsum g n
  | 0 => rfl
  | n + 1 => by
    show gsum (fun i => f i + g i) n + (f n + g n) = gsum f n + f n + (gsum g n + g n)
    rw [gs_add f g n]
    generalize gsum f n = A; generalize gsum g n = B; generalize f n = p; generalize g n = q
    lib_nat

theorem gs_mulr (f : Nat → Nat) (c : Nat) : ∀ n, gsum (fun i => f i * c) n = gsum f n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show gsum (fun i => f i * c) n + f n * c = (gsum f n + f n) * c
    rw [gs_mulr f c n]
    generalize gsum f n = A; generalize f n = p
    lib_nat

theorem gs_mull (f : Nat → Nat) (c : Nat) : ∀ n, gsum (fun i => c * f i) n = c * gsum f n
  | 0 => rfl
  | n + 1 => by
    show gsum (fun i => c * f i) n + c * f n = c * (gsum f n + f n)
    rw [gs_mull f c n]
    generalize gsum f n = A; generalize f n = p
    lib_nat

theorem gs_pre (f : Nat → Nat) (hh : Nat) : ∀ m, gsum f hh ≤ gsum f (hh + m)
  | 0 => Nat.le_refl _
  | m + 1 => Nat.le_trans (gs_pre f hh m) (Nat.le_add_right _ _)

theorem gs_shift (f : Nat → Nat) (hh : Nat) : ∀ m, gsum (fun k => f (hh + k)) m + gsum f hh = gsum f (hh + m)
  | 0 => Nat.zero_add _
  | m + 1 => by
    show gsum (fun k => f (hh + k)) m + f (hh + m) + gsum f hh = gsum f (hh + m) + f (hh + m)
    rw [← gs_shift f hh m]
    generalize gsum (fun k => f (hh + k)) m = A; generalize gsum f hh = B; generalize f (hh + m) = p
    lib_nat

theorem gs_swap (f : Nat → Nat → Nat) (r : Nat) : ∀ X,
    gsum (fun x => gsum (fun g => f x g) r) X = gsum (fun g => gsum (fun x => f x g) X) r
  | 0 => by
    show 0 = gsum (fun g => 0) r
    rw [LibAccHashCnt.gsum_const 0 r, Nat.mul_zero]
  | X + 1 => by
    show gsum (fun x => gsum (fun g => f x g) r) X + gsum (fun g => f X g) r
      = gsum (fun g => gsum (fun x => f x g) X + f X g) r
    rw [gs_swap f r X, gs_add]

theorem gs_pos : ∀ k, 0 < 2 ^ k
  | 0 => Nat.lt_succ_self 0
  | k + 1 => Nat.mul_pos (gs_pos k) (Nat.succ_pos 1)

theorem pk : ∀ N, N * N + 2 * N + 3 ≤ 3 * 2 ^ N
  | 0 => Nat.le_refl 3
  | N + 1 => by
    have ih := pk N
    have e : (N + 1) * (N + 1) + 2 * (N + 1) + 3 + N * N = 2 * (N * N + 2 * N + 3) := by lib_nat
    have h2 : (N + 1) * (N + 1) + 2 * (N + 1) + 3 ≤ 2 * (N * N + 2 * N + 3) := by
      rw [← e]; exact Nat.le_add_right _ _
    refine Nat.le_trans h2 ?_
    show 2 * (N * N + 2 * N + 3) ≤ 3 * (2 ^ N * 2)
    have e2 : 3 * (2 ^ N * 2) = 2 * (3 * 2 ^ N) := by generalize 2 ^ N = q; lib_nat
    rw [e2]; exact Nat.mul_le_mul_left 2 ih

theorem pk1 (N : Nat) : N * (N + 1) ≤ 3 * 2 ^ N := by
  refine Nat.le_trans ?_ (pk N)
  have e : N * N + 2 * N + 3 = N * (N + 1) + (N + 3) := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

def S (a : Nat → Nat) (n : Nat) : Nat := gsum (fun i => ind (!Nat.beq (a i) 0)) n

theorem pair_j (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (hh n : Nat) (hhn : hh ≤ n) :
    gsum (fun x => gsum (fun k => sv a j x (hh + k) n) (n - hh)) hh ≤ 24 * S a n * 2 ^ n := by
  obtain ⟨m, hm⟩ := Nat.le.dest hhn
  have hnm : n - hh = m := by rw [← hm]; exact add_sub_l hh m
  rw [hnm]
  let ix : Nat → Nat := fun i => ind (nz3 (a i))
  let sx : Nat → Nat := fun i => ind (!Nat.beq (a i) 0)
  let Q : Nat := 2 ^ n * (4 * (N3 a n + 1))
  have pt : ∀ x, x < hh → ∀ k, k < m →
      sv a j x (hh + k) n * 2 ^ (N3 a n) ≤ Q * (ix x * sx (hh + k) + sx x * ix (hh + k)) := fun x hx k hk =>
    gate_pair a ha j hj x (hh + k) n (Nat.lt_of_lt_of_le hx (Nat.le_add_right hh k))
      (by rw [← hm]; exact Nat.add_lt_add_left hk hh)
  have step1 : gsum (fun x => gsum (fun k => sv a j x (hh + k) n) m) hh * 2 ^ (N3 a n)
      ≤ gsum (fun x => gsum (fun k => Q * (ix x * sx (hh + k) + sx x * ix (hh + k))) m) hh := by
    rw [← gs_mulr]
    refine gs_le _ _ hh (fun x hx => ?_)
    rw [← gs_mulr]
    exact gs_le _ _ m (fun k hk => pt x hx k hk)
  have prod : ∀ (f g : Nat → Nat), gsum (fun x => gsum (fun k => f x * g (hh + k)) m) hh
      = gsum f hh * gsum (fun k => g (hh + k)) m := fun f g => by
    rw [← gs_mulr]
    exact gsum_congr _ _ hh (fun x _ => gs_mull (fun k => g (hh + k)) (f x) m)
  have step2 : gsum (fun x => gsum (fun k => Q * (ix x * sx (hh + k) + sx x * ix (hh + k))) m) hh
      = Q * (gsum ix hh * gsum (fun k => sx (hh + k)) m + gsum sx hh * gsum (fun k => ix (hh + k)) m) := by
    rw [gsum_congr _ (fun x => Q * (gsum (fun k => ix x * sx (hh + k)) m + gsum (fun k => sx x * ix (hh + k)) m)) hh
      (fun x _ => by rw [gs_mull, gs_add]), gs_mull, gs_add, prod ix sx, prod sx ix]
  have bi : gsum ix hh ≤ N3 a n := by rw [← hm]; exact gs_pre ix hh m
  have bs : gsum sx hh ≤ S a n := by rw [← hm]; exact gs_pre sx hh m
  have bs2 : gsum (fun k => sx (hh + k)) m ≤ S a n := by
    unfold S; rw [← hm, ← gs_shift sx hh m]; exact Nat.le_add_right _ _
  have bi2 : gsum (fun k => ix (hh + k)) m ≤ N3 a n := by
    show _ ≤ gsum ix n
    rw [← hm, ← gs_shift ix hh m]; exact Nat.le_add_right _ _
  have step3 : Q * (gsum ix hh * gsum (fun k => sx (hh + k)) m + gsum sx hh * gsum (fun k => ix (hh + k)) m)
      ≤ Q * (N3 a n * S a n + S a n * N3 a n) :=
    Nat.mul_le_mul_left Q (Nat.add_le_add (Nat.mul_le_mul bi bs2) (Nat.mul_le_mul bs bi2))
  have step4 : Q * (N3 a n * S a n + S a n * N3 a n) ≤ 24 * S a n * 2 ^ n * 2 ^ (N3 a n) := by
    have e : Q * (N3 a n * S a n + S a n * N3 a n) = 2 ^ n * 8 * S a n * (N3 a n * (N3 a n + 1)) := by
      show 2 ^ n * (4 * (N3 a n + 1)) * (N3 a n * S a n + S a n * N3 a n) = _
      generalize 2 ^ n = P; generalize N3 a n = N; generalize S a n = s
      lib_nat
    have e2 : 24 * S a n * 2 ^ n * 2 ^ (N3 a n) = 2 ^ n * 8 * S a n * (3 * 2 ^ (N3 a n)) := by
      generalize 2 ^ n = P; generalize 2 ^ (N3 a n) = q; generalize S a n = s
      lib_nat
    rw [e, e2]
    exact Nat.mul_le_mul_left _ (pk1 _)
  have tot := Nat.le_trans step1 (Nat.le_trans (Nat.le_of_eq step2) (Nat.le_trans step3 step4))
  have tot' : 2 ^ (N3 a n) * gsum (fun x => gsum (fun k => sv a j x (hh + k) n) m) hh
      ≤ 2 ^ (N3 a n) * (24 * S a n * 2 ^ n) := by
    rw [Nat.mul_comm (2 ^ (N3 a n)), Nat.mul_comm (2 ^ (N3 a n))]; exact tot
  exact Nat.le_of_mul_le_mul_left tot' (gs_pos _)

theorem gate_sum (a : Nat → Nat) (ha : ∀ i, a i < 6) (hh n : Nat) (hhn : hh ≤ n) :
    gsum (fun x => gsum (fun k => gsum (fun j => sv a j x (hh + k) n) 3) (n - hh)) hh ≤ 48 * S a n * 2 ^ n := by
  obtain ⟨m, hm⟩ := Nat.le.dest hhn
  have hnm : n - hh = m := by rw [← hm]; exact add_sub_l hh m
  have p1 := pair_j a ha 1 (.inl rfl) hh n hhn
  have p2 := pair_j a ha 2 (.inr rfl) hh n hhn
  rw [hnm] at p1 p2 ⊢
  have e : gsum (fun x => gsum (fun k => gsum (fun j => sv a j x (hh + k) n) 3) m) hh
      = gsum (fun x => gsum (fun k => sv a 1 x (hh + k) n) m) hh + gsum (fun x => gsum (fun k => sv a 2 x (hh + k) n) m) hh := by
    rw [← gs_add]
    refine gsum_congr _ _ hh (fun x hx => ?_)
    rw [← gs_add]
    refine gsum_congr _ _ m (fun k hk => ?_)
    show 0 + sv a 0 x (hh + k) n + sv a 1 x (hh + k) n + sv a 2 x (hh + k) n = _
    rw [sv_j0 a x (hh + k) n (Nat.lt_of_lt_of_le hx (Nat.le_add_right hh k)) (by rw [← hm]; exact Nat.add_lt_add_left hk hh)]
    exact congrArg (· + sv a 2 x (hh + k) n) (Nat.zero_add _)
  rw [e]
  have e2 : 48 * S a n * 2 ^ n = 24 * S a n * 2 ^ n + 24 * S a n * 2 ^ n := by
    generalize S a n = s; generalize 2 ^ n = P; lib_nat
  rw [e2]
  exact Nat.add_le_add p1 p2

end LibAccW65Sum

#print axioms LibAccW65Sum.add_sub_l
#print axioms LibAccW65Sum.gs_le
#print axioms LibAccW65Sum.gs_add
#print axioms LibAccW65Sum.gs_mulr
#print axioms LibAccW65Sum.gs_mull
#print axioms LibAccW65Sum.gs_pre
#print axioms LibAccW65Sum.gs_shift
#print axioms LibAccW65Sum.gs_swap
#print axioms LibAccW65Sum.gs_pos
#print axioms LibAccW65Sum.pk
#print axioms LibAccW65Sum.pk1
#print axioms LibAccW65Sum.S
#print axioms LibAccW65Sum.pair_j
#print axioms LibAccW65Sum.gate_sum
