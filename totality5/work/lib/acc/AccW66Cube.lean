/-
  lib/acc/AccW66Cube.lean — T46 shared library, P vs NP cell 5' (round 954, W66cls step 3 of 4). **Same-class
  distances against same-class pair counts.** cs: Cauchy–Schwarz for finite sums of naturals. lemA: if j marked
  points lie after x, their distances to x add up to at least j (j + 1) / 2 (distinct positive distances, with the
  bound jj_aux j + x + 1 <= N). step3: with j_x the number of same-class points after x,
  (sum_x j_x)^2 <= n * 2 * (sum of same-class distances), the left factor being the number of same-class pairs
  x < y. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW66Cls
namespace LibAccW66Cube
set_option autoImplicit false
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)

theorem gs_add (f g : Nat → Nat) : ∀ N, gsum (fun i => f i + g i) N = gsum f N + gsum g N
  | 0 => rfl
  | N + 1 => by
    show gsum (fun i => f i + g i) N + (f N + g N) = gsum f N + f N + (gsum g N + g N)
    rw [gs_add f g N]; lib_nat

theorem gs_le2 (f g : Nat → Nat) : ∀ n, (∀ i, i < n → f i ≤ g i) → gsum f n ≤ gsum g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => Nat.add_le_add (gs_le2 f g n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem gs_mulL (f : Nat → Nat) (c : Nat) : ∀ n, gsum (fun i => c * f i) n = c * gsum f n
  | 0 => (Nat.mul_zero c).symm
  | n + 1 => by
    show gsum (fun i => c * f i) n + c * f n = c * (gsum f n + f n)
    rw [gs_mulL f c n, Nat.left_distrib]

theorem gs_cst (c : Nat) : ∀ n, gsum (fun _ => c) n = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show gsum (fun _ => c) n + c = (n + 1) * c
    rw [gs_cst c n, Nat.succ_mul]

theorem two_ab (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  match Nat.le_total a b with
  | .inl h =>
    obtain ⟨d, hd⟩ := Nat.le.dest h
    rw [← hd]
    have : a * a + (a + d) * (a + d) = 2 * (a * (a + d)) + d * d := by lib_nat
    rw [this]; exact Nat.le_add_right _ _
  | .inr h =>
    obtain ⟨d, hd⟩ := Nat.le.dest h
    rw [← hd]
    have : (b + d) * (b + d) + b * b = 2 * ((b + d) * b) + d * d := by lib_nat
    rw [this]; exact Nat.le_add_right _ _


theorem gs_mulR (f : Nat → Nat) (c : Nat) : ∀ n, gsum (fun i => f i * c) n = gsum f n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show gsum (fun i => f i * c) n + f n * c = (gsum f n + f n) * c
    rw [gs_mulR f c n]
    generalize gsum f n = A; generalize f n = B; lib_nat

theorem gs_eq (f g : Nat → Nat) : ∀ N, (∀ i, i < N → f i = g i) → gsum f N = gsum g N
  | 0, _ => rfl
  | N + 1, h => by
    show gsum f N + f N = gsum g N + g N
    rw [gs_eq f g N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

/-- **Cauchy–Schwarz for finite sums of naturals.** -/
theorem cs (f : Nat → Nat) (n : Nat) : gsum f n * gsum f n ≤ n * gsum (fun x => f x * f x) n := by
  have e1 : gsum f n * gsum f n = gsum (fun x => gsum (fun y => f x * f y) n) n := by
    rw [← gs_mulR f (gsum f n) n]
    exact gs_eq _ _ n (fun x _ => (gs_mulL f (f x) n).symm)
  have e2 : 2 * gsum (fun x => gsum (fun y => f x * f y) n) n
      = gsum (fun x => gsum (fun y => 2 * (f x * f y)) n) n := by
    rw [← gs_mulL _ 2 n]
    exact gs_eq _ _ n (fun x _ => (gs_mulL _ 2 n).symm)
  have le : gsum (fun x => gsum (fun y => 2 * (f x * f y)) n) n
      ≤ gsum (fun x => gsum (fun y => f x * f x + f y * f y) n) n :=
    gs_le2 _ _ n (fun x _ => gs_le2 _ _ n (fun y _ => two_ab (f x) (f y)))
  have e3 : gsum (fun x => gsum (fun y => f x * f x + f y * f y) n) n
      = 2 * (n * gsum (fun x => f x * f x) n) := by
    rw [gs_eq _ (fun x => n * (f x * f x) + gsum (fun y => f y * f y) n) n
      (fun x _ => by rw [gs_add, gs_cst]), gs_add, gs_mulL, gs_cst]
    lib_nat
  have : 2 * (gsum f n * gsum f n) ≤ 2 * (n * gsum (fun x => f x * f x) n) := by
    rw [e1, e2, ← e3]; exact le
  exact Nat.le_of_mul_le_mul_left this (by decide)

theorem le_cancel_r (j d : Nat) : ∀ c, j + c ≤ d + c → j ≤ d
  | 0, h => h
  | c + 1, h => le_cancel_r j d c (Nat.le_of_succ_le_succ h)

/-- number of marked y after x. -/
def jj (x : Nat) (P : Nat → Bool) (N : Nat) : Nat := gsum (fun y => ind (Nat.blt x y && P y)) N

theorem jj_below (x : Nat) (P : Nat → Bool) (N : Nat) (h : N ≤ x + 1) : jj x P N = 0 :=
  LibAccW66Cls.gs_zero_below _ N (fun y hy => by
    have : Nat.blt x y = false := by
      cases hb : Nat.blt x y
      · rfl
      · exact absurd (Nat.lt_of_lt_of_le hy h) (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hb))
    show ind (Nat.blt x y && P y) = 0
    rw [this]; rfl)

theorem ind_le1 (b : Bool) : ind b ≤ 1 := by cases b <;> decide

theorem jj_aux (x : Nat) (P : Nat → Bool) : ∀ N, x < N → jj x P N + x + 1 ≤ N
  | 0, h => absurd h (Nat.not_lt_zero x)
  | N + 1, h => by
    show gsum (fun y => ind (Nat.blt x y && P y)) N + ind (Nat.blt x N && P N) + x + 1 ≤ N + 1
    match Nat.lt_or_ge x N with
    | .inl hl =>
      have ih := jj_aux x P N hl
      unfold jj at ih
      have := ind_le1 (Nat.blt x N && P N)
      generalize gsum (fun y => ind (Nat.blt x y && P y)) N = A at ih ⊢
      generalize ind (Nat.blt x N && P N) = B at this ⊢
      have q : A + B + x + 1 ≤ A + x + 1 + 1 := by
        rw [show A + B + x + 1 = A + x + 1 + B by lib_nat]; exact Nat.add_le_add_left this _
      exact Nat.le_trans q (Nat.succ_le_succ ih)
    | .inr hg =>
      have e : x = N := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      have z : gsum (fun y => ind (Nat.blt x y && P y)) N = 0 := jj_below x P N (by rw [e]; exact Nat.le_succ N)
      have bf : Nat.blt x N = false := by
        rw [e]; cases hb : Nat.blt N N
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_succ_le_self N)
      rw [z, bf]
      show 0 + 0 + x + 1 ≤ N + 1
      rw [e]; exact Nat.le_of_eq (by lib_nat)

/-- **Distinct distances.** If j marked points lie after x, their distances to x add up to at least
  j (j + 1) / 2. -/
theorem lemA (x : Nat) (P : Nat → Bool) : ∀ N,
    jj x P N * (jj x P N + 1) ≤ 2 * gsum (fun y => LibAccW66Cls.dd x y * ind (P y)) N
  | 0 => Nat.le_refl 0
  | N + 1 => by
    have ih := lemA x P N
    show (jj x P N + ind (Nat.blt x N && P N)) * (jj x P N + ind (Nat.blt x N && P N) + 1)
      ≤ 2 * (gsum (fun y => LibAccW66Cls.dd x y * ind (P y)) N + LibAccW66Cls.dd x N * ind (P N))
    cases hb : Nat.blt x N
    · have dz : LibAccW66Cls.dd x N = 0 := by unfold LibAccW66Cls.dd; rw [hb]; rfl
      rw [dz]
      show (jj x P N + 0) * (jj x P N + 0 + 1) ≤ 2 * (_ + 0 * ind (P N))
      rw [Nat.add_zero, Nat.add_zero, Nat.zero_mul, Nat.add_zero]; exact ih
    · have ax := jj_aux x P N (Nat.le_of_ble_eq_true hb)
      obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_ble_eq_true hb)
      have dN : LibAccW66Cls.dd x N = d + 1 := by
        unfold LibAccW66Cls.dd; rw [hb, ← hd]
        show x + 1 + d - x = d + 1
        rw [show x + 1 + d = x + (d + 1) by lib_nat]; exact LibAccW65Sum.add_sub_l x (d + 1)
      rw [dN]
      cases hP : P N
      · show (jj x P N + 0) * (jj x P N + 0 + 1) ≤ 2 * (_ + (d + 1) * 0)
        rw [Nat.add_zero, Nat.add_zero, Nat.mul_zero, Nat.add_zero]; exact ih
      · show (jj x P N + 1) * (jj x P N + 1 + 1) ≤ 2 * (_ + (d + 1) * 1)
        have ax' : jj x P N + x + 1 ≤ x + 1 + d := Nat.le_trans ax (Nat.le_of_eq hd.symm)
        clear ax
        generalize jj x P N = j at ih ax' ⊢
        generalize gsum (fun y => LibAccW66Cls.dd x y * ind (P y)) N = S at ih ⊢
        have jd : j ≤ d := by
          have : j + (x + 1) ≤ d + (x + 1) := by
            rw [show j + (x + 1) = j + x + 1 by lib_nat, show d + (x + 1) = x + 1 + d by lib_nat]; exact ax'
          exact le_cancel_r j d (x + 1) this
        have e1 : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by lib_nat
        have e2 : 2 * (S + (d + 1) * 1) = 2 * S + 2 * (d + 1) := by lib_nat
        rw [e1, e2]
        exact Nat.add_le_add ih (Nat.mul_le_mul_left 2 (Nat.succ_le_succ jd))

/-- same-class marking. -/
def sameC (cl : Nat → Nat) (x y : Nat) : Bool := Nat.beq (cl x) (cl y)

/-- **W66cls step 3.** With j_x same-class points after x, (Σ_x j_x)^2 ≤ n · 2 · (sum of same-class distances). -/
theorem step3 (cl : Nat → Nat) (n : Nat) :
    gsum (fun x => jj x (sameC cl x) n) n * gsum (fun x => jj x (sameC cl x) n) n
      ≤ n * (2 * gsum (fun x => gsum (fun y => LibAccW66Cls.dd x y * ind (sameC cl x y)) n) n) := by
  refine Nat.le_trans (cs _ n) (Nat.mul_le_mul_left n ?_)
  rw [← gs_mulL _ 2 n]
  exact gs_le2 _ _ n (fun x _ => Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (lemA x (sameC cl x) n))

end LibAccW66Cube

#print axioms LibAccW66Cube.gs_add
#print axioms LibAccW66Cube.gs_le2
#print axioms LibAccW66Cube.gs_mulL
#print axioms LibAccW66Cube.gs_cst
#print axioms LibAccW66Cube.two_ab
#print axioms LibAccW66Cube.gs_mulR
#print axioms LibAccW66Cube.gs_eq
#print axioms LibAccW66Cube.cs
#print axioms LibAccW66Cube.le_cancel_r
#print axioms LibAccW66Cube.jj_below
#print axioms LibAccW66Cube.ind_le1
#print axioms LibAccW66Cube.jj_aux
#print axioms LibAccW66Cube.lemA
#print axioms LibAccW66Cube.step3
