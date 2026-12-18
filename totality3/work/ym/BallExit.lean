/-
  ym/BallExit — T45C-g5 step g5-9c: shells by the first radius at which a plaquette enters the touch ball of the
  observable.  For the Cauchy estimate in a periodic box the added plaquette y gets the shell number
  sh(y) = the first k with y ∈ ball(k + 2), capped at |P| + Kk.  If y lies outside ball(Kk + 1) then Kk ≤ sh(y), no
  element of ball(sh(y)) touches y, and the number of y with sh(y) = j is at most s (Dg + 2)^j.  Plaquettes that never
  enter a ball (other components) all sit in the last shell, where their number is at most |P| ≤ (Dg + 2)^|P|; so no
  connectivity of the lattice is used, and the last radius enters only through a geometric tail.
    exitAt, exit_le, exit_false, exit_hit   the first index at which a Boolean sequence is true, capped
    ball_le                                 balls increase with the radius
    out_seed, far_out                       outside ball(k + 1): no touch with the seed, no touch with ball(k)
    shR, sh_far, sh_ge, sh_lt, sh_count     the shell number and its four properties
  Lean 4 core only, no axioms.
-/
import ym.ShellBall
import ym.LinePath

namespace BallExit

open YMChain Closure Factor Seeds Reach ShellSum BallSize InjCount

def exitAt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (f 0) 0 (exitAt (fun k => f (k + 1)) n + 1)

theorem exit_le : ∀ (n : Nat) (f : Nat → Bool), exitAt f n ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, f => by
    show cond (f 0) 0 (exitAt (fun k => f (k + 1)) n + 1) ≤ n + 1
    cases f 0
    · exact Nat.succ_le_succ (exit_le n _)
    · exact Nat.zero_le _

theorem exit_false : ∀ (n : Nat) (f : Nat → Bool) (k : Nat), k < exitAt f n → f k = false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, k, h => by
    have h' : k < cond (f 0) 0 (exitAt (fun k => f (k + 1)) n + 1) := h
    cases e : f 0 with
    | true => rw [e] at h'; exact absurd h' (Nat.not_lt_zero _)
    | false =>
      rw [e] at h'
      cases k with
      | zero => exact e
      | succ j => exact exit_false n (fun k => f (k + 1)) j (Nat.lt_of_succ_lt_succ h')

theorem exit_hit : ∀ (n : Nat) (f : Nat → Bool), exitAt f n < n → f (exitAt f n) = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, h => by
    have h' : cond (f 0) 0 (exitAt (fun k => f (k + 1)) n + 1) < n + 1 := h
    show f (cond (f 0) 0 (exitAt (fun k => f (k + 1)) n + 1)) = true
    cases e : f 0 with
    | true => exact e
    | false =>
      rw [e] at h'
      exact exit_hit n (fun k => f (k + 1)) (Nat.lt_of_succ_lt_succ h')

section
variable (σ : List Nat → Bool) (P : List (List Nat))

theorem ball_le (a b : Nat) (h : a ≤ b) : leB (ball σ P a) (ball σ P b) := by
  induction h with
  | refl => exact leB_refl _
  | step _ ih =>
    exact leB_trans _ _ _ ih (iter_succ_ge (Vs σ P) P.length (hV σ P) _ (AreaUpper.len_tr _) _)

theorem out_le (a b y : Nat) (h : a ≤ b) (hb : nthB (ball σ P b) y = false) : nthB (ball σ P a) y = false := by
  cases e : nthB (ball σ P a) y with
  | false => rfl
  | true =>
    have t := of_leB _ _ (ball_le σ P a b h) y e
    rw [t] at hb
    exact absurd hb Bool.noConfusion

/-- the recursion of the ball, for an element outside ball(k + 1) -/
theorem out_step (k y : Nat) (hy : y < P.length) (h : nthB (ball σ P (k + 1)) y = false) :
    σ (nthL P y) = false ∧ anyT P (ball σ P k) (nthL P y) = false := by
  have h' : nthB (iter (Vs σ P) P.length (AreaUpper.tr P.length) (k + 1)) y = false := h
  rw [iter_nth σ P (AreaUpper.tr P.length) (AreaUpper.len_tr _) k y hy, nth_tr _ _ hy] at h'
  show σ (nthL P y) = false ∧ anyT P (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) (nthL P y) = false
  cases e1 : σ (nthL P y) <;>
    cases e2 : anyT P (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) (nthL P y) <;>
    cases e3 : nthB (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) y <;>
    rw [e1, e2, e3] at h' <;>
    first
      | exact ⟨rfl, rfl⟩
      | exact absurd h' Bool.noConfusion

/-- **an element outside ball(k + 1) touches no element of ball(k)** -/
theorem far_out (k y : Nat) (hy : y < P.length) (h : nthB (ball σ P (k + 1)) y = false) :
    ∀ i, i < P.length → nthB (ball σ P k) i = true → touch (nthL P i) (nthL P y) = false := by
  intro i hi hb
  cases e : touch (nthL P i) (nthL P y) with
  | false => rfl
  | true =>
    have t : touch (nthL P y) (nthL P i) = true := by rw [LinePath.touch_symm]; exact e
    have a := anyT_of P (ball σ P k) (nthL P y) i hb t hi
    rw [(out_step σ P k y hy h).2] at a
    exact absurd a Bool.noConfusion

/-- the shell number: first k with y ∈ ball(k + 2), capped at |P| + Kk -/
def shR (Kk y : Nat) : Nat := exitAt (fun k => nthB (ball σ P (k + 2)) y) (P.length + Kk)

theorem sh_lt (Kk y : Nat) : shR σ P Kk y < P.length + Kk + 1 := Nat.lt_succ_of_le (exit_le _ _)

theorem sh_out (Kk y : Nat) (h : nthB (ball σ P (Kk + 1)) y = false) : nthB (ball σ P (shR σ P Kk y + 1)) y = false := by
  cases e : shR σ P Kk y with
  | zero => exact out_le σ P 1 (Kk + 1) y (Nat.succ_le_succ (Nat.zero_le _)) h
  | succ j =>
    have hj : j < shR σ P Kk y := by rw [e]; exact Nat.lt_succ_self j
    exact exit_false (P.length + Kk) (fun k => nthB (ball σ P (k + 2)) y) j hj

theorem sh_ge (Kk y : Nat) (h : nthB (ball σ P (Kk + 1)) y = false) : Kk ≤ shR σ P Kk y := by
  cases Nat.lt_or_ge (shR σ P Kk y) Kk with
  | inr g => exact g
  | inl g =>
    have t : nthB (ball σ P (shR σ P Kk y + 2)) y = true :=
      exit_hit (P.length + Kk) (fun k => nthB (ball σ P (k + 2)) y)
        (Nat.lt_of_lt_of_le g (Nat.le_add_left Kk P.length))
    rw [out_le σ P (shR σ P Kk y + 2) (Kk + 1) y (Nat.succ_le_succ g) h] at t
    exact absurd t Bool.noConfusion

theorem sh_far (Kk y : Nat) (hy : y < P.length) (h : nthB (ball σ P (Kk + 1)) y = false) :
    ∀ i, i < P.length → nthB (ball σ P (shR σ P Kk y)) i = true → touch (nthL P i) (nthL P y) = false :=
  far_out σ P _ y hy (sh_out σ P Kk y h)

theorem pow_up (b : Nat) (hb : 1 ≤ b) (m n : Nat) (h : m ≤ n) : b ^ m ≤ b ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hb)

theorem self_le_pow (d : Nat) : ∀ n, n ≤ (d + 2) ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by
    have a := self_le_pow d n
    have b := pow_ge_one (d + 2) (Nat.succ_le_succ (Nat.zero_le _)) n
    show n + 1 ≤ (d + 2) ^ n * (d + 2)
    refine Nat.le_trans (Nat.add_le_add a b) ?_
    rw [Nat.mul_succ, Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.le_add_left _ _) _

/-- **the number of elements of one shell** -/
theorem sh_count (Dg s0 : Nat) (hdeg : ∀ p, memL p P → cnt (P.map (fun q => touch q p)) ≤ Dg)
    (hs0 : cnt (P.map σ) ≤ s0) (Kk : Nat) (ys : List Nat) (hnd : nodupL ys) (hys : ∀ y, memL y ys → y < P.length) :
    ∀ j, ccount (shR σ P Kk) j ys ≤ (s0 * ((Dg + 2) * (Dg + 2)) + 1) * (Dg + 2) ^ j := by
  intro j
  have b1 : 1 ≤ Dg + 2 := Nat.succ_le_succ (Nat.zero_le _)
  rw [Nat.succ_mul]
  cases Nat.lt_or_ge j (P.length + Kk) with
  | inl g =>
    have c := shell_count (shR σ P Kk) j (ball σ P (j + 2)) ys hnd (fun y _ e => by
      have t := exit_hit (P.length + Kk) (fun k => nthB (ball σ P (k + 2)) y)
        (show shR σ P Kk y < P.length + Kk by rw [e]; exact g)
      have t' : nthB (ball σ P (shR σ P Kk y + 2)) y = true := t
      rw [e] at t'
      exact t')
    have b := Nat.le_trans (ball_size σ P Dg hdeg (j + 2)) (Nat.mul_le_mul_right _ hs0)
    have e : s0 * (Dg + 2) ^ (j + 2) = s0 * ((Dg + 2) * (Dg + 2)) * (Dg + 2) ^ j := by
      rw [Nat.pow_succ, Nat.pow_succ]
      generalize (Dg + 2) ^ j = A
      generalize Dg + 2 = B
      lib_nat
    rw [e] at b
    exact Nat.le_trans c (Nat.le_trans b (Nat.le_add_right _ _))
  | inr g =>
    have c := shell_count (shR σ P Kk) j (AreaUpper.tr P.length) ys hnd (fun y hy _ => nth_tr _ _ (hys y hy))
    rw [AreaUpper.cnt_tr] at c
    exact Nat.le_trans c (Nat.le_trans (self_le_pow Dg _)
      (Nat.le_trans (pow_up _ b1 _ _ (Nat.le_trans (Nat.le_add_right _ Kk) g)) (Nat.le_add_left _ _)))

end

end BallExit

#print axioms BallExit.exit_hit
#print axioms BallExit.ball_le
#print axioms BallExit.far_out
#print axioms BallExit.sh_ge
#print axioms BallExit.sh_far
#print axioms BallExit.sh_count
