/-
  lib/SU2LevelTrace.lean — T46 shared library: the number of closed level-k walks of length m over all starts,
  as a plain power sum over the N = 2k + 4 points t_j = q^j + q'^j (q a primitive N-th root of unity, q q' = 1, domain).
    sS_split, first_only    splitting a finite sum; a sum whose terms vanish for n > 0
    s0_zero_sq     s_0(j) = 0  ->  q^(2j) = 1
    s0_ne          s_0(j) ≠ 0 for 0 < j < k + 2 and for j = k + 2 + n, 0 < n < k + 2
    q_half         q^(k+2) = −1 and q'^(k+2) = −1
    two_points     Σ_(j<N) (Σ_i s_i(j)^2 + N) t_j^m = N 2^m + N (−2)^m
    trace_N        N (2 Σ_(i≤k) V k i m i + 2^m + (−2)^m) = N Σ_(j<N) t_j^m
    trace_formula  N ≠ 0 in the ring  ->  2 Σ_(i≤k) V k i m i + 2^m + (−2)^m = Σ_(j<N) t_j^m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelSpec

namespace LibSU2LevelTrace
open DetChain LibRing LibCharOrth LibSU2SMatrix LibSU2VerlindeInv LibSU2VerlindeTrunc LibSU2WalkSpec LibSU2LevelStart
  LibSU2LevelSpec

variable {R : Type} (K : CRing R)

theorem sS_split (f : Nat → R) (a : Nat) : ∀ b, sS K f (a + b) = K.add (sS K f a) (sS K (fun r => f (a + r)) b)
  | 0 => by show sS K f a = K.add (sS K f a) K.zero; generalize sS K f a = x; lib_ring
  | b + 1 => by
    show K.add (f (a + b)) (sS K f (a + b)) = K.add (sS K f a) (K.add (f (a + b)) (sS K (fun r => f (a + r)) b))
    rw [sS_split f a b]
    generalize sS K f a = x; generalize f (a + b) = y; generalize sS K (fun r => f (a + r)) b = z; lib_ring

theorem first_only (f : Nat → R) : ∀ M, (∀ n, n + 1 < M + 1 → f (n + 1) = K.zero) → sS K f (M + 1) = f 0
  | 0, _ => by show K.add (f 0) K.zero = f 0; generalize f 0 = x; lib_ring
  | M + 1, h => by
    show K.add (f (M + 1)) (sS K f (M + 1)) = f 0
    rw [h M (Nat.lt_succ_self _), first_only f M (fun n hn => h n (Nat.lt_succ_of_lt hn))]
    generalize f 0 = x; lib_ring

theorem xy1 (q q' : R) (hq : K.mul q q' = K.one) (j : Nat) : K.mul (pw K q j) (pw K q' j) = K.one := by
  have e : K.mul (K.mul K.one (pw K q j)) (K.mul K.one (pw K q' j)) = K.one := xy_one K q q' hq j 1
  rw [← e]; generalize pw K q j = x; generalize pw K q' j = y; lib_ring

/-- **s_0(j) = 0 forces q^(2j) = 1.** -/
theorem s0_zero_sq (q q' : R) (hq : K.mul q q' = K.one) (j : Nat) (h : sv K q q' 0 j = K.zero) : pw K q (j + j) = K.one := by
  have e := xy1 K q q' hq j
  have h' : K.add (K.mul K.one (pw K q j)) (K.neg (K.mul K.one (pw K q' j))) = K.zero := h
  rw [pw_add]
  generalize pw K q j = x at e h' ⊢; generalize pw K q' j = y at e h'
  have r : K.mul x x = K.add (K.mul x y) (K.mul x (K.add (K.mul K.one x) (K.neg (K.mul K.one y)))) := by lib_ring
  rw [r, h', e]; lib_ring

section
variable (q q' : R) (hq : K.mul q q' = K.one) (k : Nat)
  (hP : ∀ e, e + 1 < k + k + 4 → pw K q (e + 1) ≠ K.one) (hN : pw K q (k + k + 4) = K.one)

theorem dbl_lt (n : Nat) (h : n + 1 < k + 2) : n + 1 + n + 1 < k + k + 4 := by
  have e := Nat.add_lt_add h h
  rw [show k + 2 + (k + 2) = k + k + 4 by lib_nat] at e
  exact e

include hq hP in
theorem s0_ne_low (n : Nat) (h : n + 1 < k + 2) : sv K q q' 0 (n + 1) ≠ K.zero := fun z =>
  hP (n + 1 + n) (dbl_lt k n h) (s0_zero_sq K q q' hq (n + 1) z)

include hq hP hN in
theorem s0_ne_high (n : Nat) (h : n + 1 < k + 2) : sv K q q' 0 (k + 2 + (n + 1)) ≠ K.zero := fun z => by
  have e := s0_zero_sq K q q' hq _ z
  rw [show k + 2 + (n + 1) + (k + 2 + (n + 1)) = (k + k + 4) + (n + 1 + n + 1) by lib_nat, pw_add, hN] at e
  refine hP (n + 1 + n) (dbl_lt k n h) ?_
  rw [← e]; generalize pw K q (n + 1 + n + 1) = x; lib_ring

theorem half_lt : k + 1 + 1 < k + k + 4 := by
  rw [show k + k + 4 = (k + 1 + 1) + 1 + (k + 1) by lib_nat]; exact Nat.le_add_right _ _

include hP hN in
/-- **q^(k+2) = −1.** -/
theorem q_half (hK : NoZD K) : pw K q (k + 2) = K.neg K.one := by
  have e : K.mul (pw K q (k + 2)) (pw K q (k + 2)) = K.one := by
    rw [← pw_add, show k + 2 + (k + 2) = k + k + 4 by lib_nat]; exact hN
  have ne : pw K q (k + 2) ≠ K.one := hP (k + 1) (half_lt k)
  generalize pw K q (k + 2) = x at e ne ⊢
  have z : K.mul (K.add x (K.neg K.one)) (K.add x K.one) = K.zero := by
    have r : K.mul (K.add x (K.neg K.one)) (K.add x K.one) = K.add (K.mul x x) (K.neg K.one) := by lib_ring
    rw [r, e]; lib_ring
  match hK _ _ z with
  | Or.inl h =>
    exact absurd (by rw [show x = K.add (K.add x (K.neg K.one)) K.one by lib_ring, h]; lib_ring) ne
  | Or.inr h => rw [show x = K.add (K.add x K.one) (K.neg K.one) by lib_ring, h]; lib_ring

include hq hP hN in
theorem q'_half (hK : NoZD K) : pw K q' (k + 2) = K.neg K.one := by
  have e := xy1 K q q' hq (k + 2)
  rw [q_half K q k hP hN hK] at e
  generalize pw K q' (k + 2) = y at e ⊢
  rw [← e]; lib_ring

theorem s0_at0 : sv K q q' 0 0 = K.zero := by
  show K.add (K.mul K.one K.one) (K.neg (K.mul K.one K.one)) = K.zero; lib_ring

include hq hP hN in
theorem s0_half (hK : NoZD K) : sv K q q' 0 (k + 2) = K.zero := by
  show K.add (K.mul K.one (pw K q (k + 2))) (K.neg (K.mul K.one (pw K q' (k + 2)))) = K.zero
  rw [q_half K q k hP hN hK, q'_half K q q' hq k hP hN hK]; lib_ring

/-- The summand of the two-point lemma. -/
def Ev (m j : Nat) : R := K.mul (K.add (rows K q q' k j) (castN K (k + k + 4))) (pw K (tp K q q' j) m)

include hq in
theorem Ev_zero (m j : Nat) (h : sv K q q' 0 j = K.zero) :
    Ev K q q' k m j = K.mul (castN K (k + k + 4)) (pw K (tp K q q' j) m) := by
  unfold Ev
  rw [sq_rows K q q' hq j k, h]
  generalize LibSU2Verlinde.sqS K (tp K q q' j) k = a; generalize castN K (k + k + 4) = c
  generalize pw K (tp K q q' j) m = p; lib_ring

include hq hN in
theorem Ev_off (hK : NoZD K) (m j : Nat) (h : sv K q q' 0 j ≠ K.zero) : Ev K q q' k m j = K.zero := by
  match sq_rows_val K hK q q' hq k hN j with
  | Or.inl z => exact absurd z h
  | Or.inr e =>
    unfold Ev
    rw [e, show 2 * (k + 2) = k + k + 4 by lib_nat]
    generalize castN K (k + k + 4) = c; generalize pw K (tp K q q' j) m = p; lib_ring

include hq hP hN in
/-- **Only j = 0 and j = k + 2 contribute.** -/
theorem two_points (hK : NoZD K) (m : Nat) :
    sS K (Ev K q q' k m) (k + k + 4)
      = K.add (K.mul (castN K (k + k + 4)) (pw K (K.add K.one K.one) m))
          (K.mul (castN K (k + k + 4)) (pw K (K.add (K.neg K.one) (K.neg K.one)) m)) := by
  have sp := sS_split K (Ev K q q' k m) (k + 2) (k + 2)
  rw [show k + 2 + (k + 2) = k + k + 4 by lib_nat] at sp
  have e1 : sS K (Ev K q q' k m) (k + 2) = Ev K q q' k m 0 :=
    first_only K _ (k + 1) (fun n hn => Ev_off K q q' hq k hN hK m (n + 1) (s0_ne_low K q q' hq k hP n hn))
  have e2 : sS K (fun r => Ev K q q' k m (k + 2 + r)) (k + 2) = Ev K q q' k m (k + 2) :=
    first_only K (fun r => Ev K q q' k m (k + 2 + r)) (k + 1)
      (fun n hn => Ev_off K q q' hq k hN hK m (k + 2 + (n + 1)) (s0_ne_high K q q' hq k hP hN n hn))
  rw [sp, e1, e2, Ev_zero K q q' hq k m 0 (s0_at0 K q q'), Ev_zero K q q' hq k m (k + 2) (s0_half K q q' hq k hP hN hK),
    show tp K q q' (k + 2) = K.add (K.neg K.one) (K.neg K.one) by
      show K.add (pw K q (k + 2)) (pw K q' (k + 2)) = _
      rw [q_half K q k hP hN hK, q'_half K q q' hq k hP hN hK]]
  rfl

/-- Number of closed level-k walks of length m over all starts. -/
def tr (k m : Nat) : R := sS K (fun i => castN K (V k i m i)) (k + 1)

include hq hP hN in
/-- **N (2 tr + 2^m + (−2)^m) = N Σ_(j<N) t_j^m.** -/
theorem trace_N (hK : NoZD K) (m : Nat) :
    K.mul (castN K (k + k + 4)) (K.add (K.add (tr K k m) (tr K k m))
        (K.add (pw K (K.add K.one K.one) m) (pw K (K.add (K.neg K.one) (K.neg K.one)) m)))
      = K.mul (castN K (k + k + 4)) (sS K (fun j => pw K (tp K q q' j) m) (k + k + 4)) := by
  have a := two_points K q q' hq k hP hN hK m
  have b := V_trace K hK q q' hq (k + k + 4) k rfl hP hN m
  have c : sS K (Ev K q q' k m) (k + k + 4)
      = K.add (sS K (fun j => K.mul (rows K q q' k j) (pw K (tp K q q' j) m)) (k + k + 4))
          (K.mul (castN K (k + k + 4)) (sS K (fun j => pw K (tp K q q' j) m) (k + k + 4))) := by
    rw [← sS_mul_left, ← sS_add]
    exact sS_congr K _ _ (fun j => by
      unfold Ev; generalize rows K q q' k j = x; generalize castN K (k + k + 4) = y
      generalize pw K (tp K q q' j) m = z; lib_ring) _
  have d : sS K (fun i => K.mul (castN K (V k i m i)) (K.neg (K.add (castN K (k + k + 4)) (castN K (k + k + 4))))) (k + 1)
      = K.mul (K.neg (K.add (castN K (k + k + 4)) (castN K (k + k + 4)))) (tr K k m) := by
    unfold tr; rw [← sS_mul_left]
    exact sS_congr K _ _ (fun i => by
      generalize castN K (V k i m i) = x; generalize castN K (k + k + 4) = y; lib_ring) _
  rw [c, ← b, d] at a
  generalize castN K (k + k + 4) = n at a ⊢
  generalize tr K k m = t at a ⊢
  generalize sS K (fun j => pw K (tp K q q' j) m) (k + k + 4) = S at a ⊢
  generalize pw K (K.add K.one K.one) m = u at a ⊢
  generalize pw K (K.add (K.neg K.one) (K.neg K.one)) m = v at a ⊢
  have r : K.mul n (K.add (K.add t t) (K.add u v)) = K.add (K.mul (K.add n n) t) (K.add (K.mul n u) (K.mul n v)) := by lib_ring
  rw [r, ← a]; lib_ring

include hq hP hN in
/-- **Closed walks over all starts: 2 tr + 2^m + (−2)^m = Σ_(j<N) t_j^m when N ≠ 0 in the ring.** -/
theorem trace_formula (hK : NoZD K) (h0 : castN K (k + k + 4) ≠ K.zero) (m : Nat) :
    K.add (K.add (tr K k m) (tr K k m))
        (K.add (pw K (K.add K.one K.one) m) (pw K (K.add (K.neg K.one) (K.neg K.one)) m))
      = sS K (fun j => pw K (tp K q q' j) m) (k + k + 4) := by
  have e := trace_N K q q' hq k hP hN hK m
  generalize castN K (k + k + 4) = n at e h0
  generalize K.add (K.add (tr K k m) (tr K k m))
        (K.add (pw K (K.add K.one K.one) m) (pw K (K.add (K.neg K.one) (K.neg K.one)) m)) = x at e ⊢
  generalize sS K (fun j => pw K (tp K q q' j) m) (k + k + 4) = y at e ⊢
  have z : K.mul n (K.add x (K.neg y)) = K.zero := by
    have r : K.mul n (K.add x (K.neg y)) = K.add (K.mul n x) (K.neg (K.mul n y)) := by lib_ring
    rw [r, e]; lib_ring
  match hK _ _ z with
  | Or.inl h => exact absurd h h0
  | Or.inr h => rw [show x = K.add (K.add x (K.neg y)) y by lib_ring, h]; lib_ring

end

end LibSU2LevelTrace

#print axioms LibSU2LevelTrace.sS_split
#print axioms LibSU2LevelTrace.first_only
#print axioms LibSU2LevelTrace.s0_zero_sq
#print axioms LibSU2LevelTrace.s0_ne_low
#print axioms LibSU2LevelTrace.s0_ne_high
#print axioms LibSU2LevelTrace.q_half
#print axioms LibSU2LevelTrace.q'_half
#print axioms LibSU2LevelTrace.two_points
#print axioms LibSU2LevelTrace.trace_N
#print axioms LibSU2LevelTrace.trace_formula

#print axioms LibSU2LevelTrace.xy1
#print axioms LibSU2LevelTrace.dbl_lt
#print axioms LibSU2LevelTrace.half_lt
#print axioms LibSU2LevelTrace.s0_at0
#print axioms LibSU2LevelTrace.s0_half
#print axioms LibSU2LevelTrace.Ev_zero
#print axioms LibSU2LevelTrace.Ev_off
