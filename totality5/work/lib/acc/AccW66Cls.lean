/-
  lib/acc/AccW66Cls.lean — T46 shared library, P vs NP cell 5' (round 952, W66cls step 1 of 4).
  **The marked wire count of AccW66E summed over all split points.** sum_hh: for a marking e of pairs (x, y),
  x < y < n, under which the product functional of the target is nonzero for every beta, the marked cross pairs
  summed over every split point hh <= n number at most (n + 1) 48 W. A pair (x, y) is crossed by exactly y - x split
  points (cross_cnt, total, cnt_dd), so dist_bound: the sum of y - x over marked pairs x < y < n is at most
  (n + 1) 48 W (step 2). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW66E
namespace LibAccW66Cls
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf)
open LibAccSurvDP (Jb)
open LibAccW65Sum (gs_le add_sub_l)
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum)
open LibAccW65Stmt (wiresM)
open LibAccW66E (main_genE)
/-- **main_genE at every split point.** With a marking of absolute pairs (x, y), x < y, summing over all split
  points hh ≤ n gives at most (n + 1) 48 W. -/
theorem sum_hh (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n : Nat)
    (ha : ∀ g i, a g i < 6) (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = T y)
    (e : Nat → Nat → Bool)
    (hT : ∀ x y β, x < y → y < n → e x y = true → Lf (Jb x y β) n T ≠ .z) :
    gsum (fun hh => gsum (fun x => gsum (fun k => ind (e x (hh + k))) (n - hh)) hh) (n + 1)
      ≤ gsum (fun _ => 48 * wiresM a r n) (n + 1) :=
  gs_le _ _ (n + 1) (fun hh hh1 => main_genE T h a r n hh ha (Nat.le_of_lt_succ hh1) hC (fun x k => e x (hh + k))
    (fun x k β hx hk he => hT x (hh + k) β (Nat.lt_of_lt_of_le hx (Nat.le_add_right hh k))
      (by
        obtain ⟨m, hm⟩ := Nat.le.dest (Nat.le_of_lt_succ hh1)
        have e1 : n - hh = m := by rw [← hm]; exact add_sub_l hh m
        rw [e1] at hk; rw [← hm]; exact Nat.add_lt_add_left hk hh) he))

theorem gs_zero_below (g : Nat → Nat) : ∀ N, (∀ i, i < N → g i = 0) → gsum g N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show gsum g N + g N = 0
    rw [gs_zero_below g N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

theorem ble_self_add (hh m : Nat) : Nat.ble hh (hh + m) = true := Nat.ble_eq_true_of_le (Nat.le_add_right hh m)

/-- shifting the range of a sum by an indicator. -/
theorem shift (f : Nat → Nat) (hh : Nat) : ∀ m,
    gsum (fun k => f (hh + k)) m = gsum (fun y => ind (Nat.ble hh y) * f y) (hh + m)
  | 0 => by
    show 0 = gsum (fun y => ind (Nat.ble hh y) * f y) hh
    refine (gs_zero_below _ hh (fun i hi => ?_)).symm
    have : Nat.ble hh i = false := by
      cases h : Nat.ble hh i
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_le_of_lt hi)
    rw [this]; exact Nat.zero_mul _
  | m + 1 => by
    show gsum (fun k => f (hh + k)) m + f (hh + m) = gsum (fun y => ind (Nat.ble hh y) * f y) (hh + m) + ind (Nat.ble hh (hh + m)) * f (hh + m)
    rw [shift f hh m, ble_self_add]
    show _ = _ + 1 * f (hh + m)
    rw [Nat.one_mul]

/-- a pfx sum as a full sum with an indicator. -/
theorem pfx (g : Nat → Nat) (hh : Nat) : ∀ m, gsum g hh = gsum (fun x => ind (Nat.blt x hh) * g x) (hh + m)
  | 0 => by
    show gsum g hh = gsum (fun x => ind (Nat.blt x hh) * g x) hh
    refine gs_eq hh (fun i hi => ?_)
    rw [show Nat.blt i hh = true from Nat.ble_eq_true_of_le hi]
    show g i = 1 * g i
    rw [Nat.one_mul]
  | m + 1 => by
    show gsum g hh = gsum (fun x => ind (Nat.blt x hh) * g x) (hh + m) + ind (Nat.blt (hh + m) hh) * g (hh + m)
    have : Nat.blt (hh + m) hh = false := by
      cases h : Nat.blt (hh + m) hh
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_le_of_lt (Nat.lt_succ_of_le (Nat.le_add_right hh m)))
    rw [this, ← pfx g hh m]
    show _ = _ + 0 * g (hh + m)
    rw [Nat.zero_mul]; rfl
where
  gs_eq : ∀ N, (∀ i, i < N → g i = ind (Nat.blt i hh) * g i) → gsum g N = gsum (fun x => ind (Nat.blt x hh) * g x) N
    | 0, _ => rfl
    | N + 1, h => by
      show gsum g N + g N = gsum (fun x => ind (Nat.blt x hh) * g x) N + ind (Nat.blt N hh) * g N
      rw [gs_eq N (fun i hi => h i (Nat.lt_succ_of_lt hi)), ← h N (Nat.lt_succ_self N)]

theorem ble_add (k d : Nat) : ∀ a, Nat.ble (k + a) (d + a) = Nat.ble k d
  | 0 => rfl
  | a + 1 => ble_add k d a

theorem ble_add' (a k d : Nat) : Nat.ble (a + k) (a + d) = Nat.ble k d := by
  rw [Nat.add_comm a k, Nat.add_comm a d]; exact ble_add k d a

theorem gs_ones : ∀ N, gsum (fun j => ind (Nat.ble j (N - 1 + 0))) N = N := by
  intro N; exact aux N N (Nat.le_refl N)
where
  aux : ∀ M N, M ≤ N → gsum (fun j => ind (Nat.ble j (N - 1 + 0))) M = M
    | 0, _, _ => rfl
    | M + 1, N, h => by
      show gsum (fun j => ind (Nat.ble j (N - 1 + 0))) M + ind (Nat.ble M (N - 1 + 0)) = M + 1
      rw [aux M N (Nat.le_of_succ_le h)]
      obtain ⟨t, ht⟩ := Nat.le.dest h
      have e : N - 1 + 0 = M + t := by
        rw [← ht, show M + 1 + t = (M + t) + 1 by lib_nat]; rfl
      rw [e, Nat.ble_eq_true_of_le (Nat.le_add_right M t)]; rfl

theorem gs_ble (d : Nat) : ∀ M, d < M → gsum (fun j => ind (Nat.ble j d)) M = d + 1
  | 0, h => absurd h (Nat.not_lt_zero d)
  | M + 1, h => by
    match Nat.lt_or_ge d M with
    | .inl hl =>
      show gsum (fun j => ind (Nat.ble j d)) M + ind (Nat.ble M d) = d + 1
      rw [gs_ble d M hl]
      have : Nat.ble M d = false := by
        cases hb : Nat.ble M d
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_lt hl)
      rw [this]; rfl
    | .inr hg =>
      have e : M = d := Nat.le_antisymm hg (Nat.le_of_lt_succ h)
      rw [e]
      have q := gs_ones (d + 1)
      exact q

/-- **Each pair x < y <= n is crossed by exactly y - x split points.** -/
theorem cross_cnt (x d n : Nat) (h : x + 1 + d ≤ n) :
    gsum (fun hh => ind (Nat.blt x hh && Nat.ble hh (x + 1 + d))) (n + 1) = d + 1 := by
  obtain ⟨m, hm⟩ := Nat.le.dest h
  have e1 : n + 1 = (x + 1) + (d + m + 1) := by rw [← hm]; lib_nat
  rw [e1]
  have pt : ∀ y, ind (Nat.blt x y && Nat.ble y (x + 1 + d))
      = ind (Nat.ble (x + 1) y) * ind (Nat.blt x y && Nat.ble y (x + 1 + d)) := fun y => by
    show ind (Nat.ble (x + 1) y && Nat.ble y (x + 1 + d)) = ind (Nat.ble (x + 1) y) * ind (Nat.ble (x + 1) y && Nat.ble y (x + 1 + d))
    cases Nat.ble (x + 1) y
    · rfl
    · show _ = 1 * _
      rw [Nat.one_mul]
  rw [cross_cnt.gs_eq' _ _ _ (fun y _ => pt y), ← shift (fun hh => ind (Nat.blt x hh && Nat.ble hh (x + 1 + d))) (x + 1) (d + m + 1)]
  · have e2 : ∀ k, ind (Nat.blt x (x + 1 + k) && Nat.ble (x + 1 + k) (x + 1 + d)) = ind (Nat.ble k d) := fun k => by
      rw [show Nat.blt x (x + 1 + k) = true from Nat.ble_eq_true_of_le (Nat.le_add_right (x + 1) k), ble_add']; rfl
    rw [gs_eq' _ _ (d + m + 1) (fun k _ => e2 k)]
    exact gs_ble d (d + m + 1) (Nat.lt_succ_of_le (Nat.le_add_right d m))
where
  gs_eq' (f g : Nat → Nat) : ∀ N, (∀ i, i < N → f i = g i) → gsum f N = gsum g N
    | 0, _ => rfl
    | N + 1, h => by
      show gsum f N + f N = gsum g N + g N
      rw [gs_eq' f g N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

theorem ind_and (a b : Bool) (v : Nat) : ind a * (ind b * v) = ind (a && b) * v := by
  cases a <;> cases b
  · show 0 * (0 * v) = 0 * v; rw [Nat.zero_mul, Nat.zero_mul]
  · show 0 * (1 * v) = 0 * v; rw [Nat.zero_mul, Nat.zero_mul]
  · show 1 * (0 * v) = 0 * v; rw [Nat.one_mul]
  · show 1 * (1 * v) = 1 * v; rw [Nat.one_mul]

theorem per_hh (f : Nat → Nat → Nat) (hh m : Nat) :
    gsum (fun x => gsum (fun k => f x (hh + k)) m) hh
      = gsum (fun x => gsum (fun y => ind (Nat.blt x hh && Nat.ble hh y) * f x y) (hh + m)) (hh + m) := by
  rw [pfx _ hh m]
  refine cross_cnt.gs_eq' _ _ (hh + m) (fun x _ => ?_)
  show ind (Nat.blt x hh) * gsum (fun k => f x (hh + k)) m = _
  rw [shift (f x) hh m, ← LibAccW65Sum.gs_mull]
  exact cross_cnt.gs_eq' _ _ (hh + m) (fun y _ => ind_and _ _ _)

/-- **Summing over split points weights each pair by the number of split points crossing it.** -/
theorem total (f : Nat → Nat → Nat) (n : Nat) :
    gsum (fun hh => gsum (fun x => gsum (fun k => f x (hh + k)) (n - hh)) hh) (n + 1)
      = gsum (fun x => gsum (fun y => gsum (fun hh => ind (Nat.blt x hh && Nat.ble hh y)) (n + 1) * f x y) n) n := by
  have s1 : gsum (fun hh => gsum (fun x => gsum (fun k => f x (hh + k)) (n - hh)) hh) (n + 1)
      = gsum (fun hh => gsum (fun x => gsum (fun y => ind (Nat.blt x hh && Nat.ble hh y) * f x y) n) n) (n + 1) :=
    cross_cnt.gs_eq' _ _ (n + 1) (fun hh hh1 => by
      obtain ⟨m, hm⟩ := Nat.le.dest (Nat.le_of_lt_succ hh1)
      have e1 : n - hh = m := by rw [← hm]; exact LibAccW65Sum.add_sub_l hh m
      show gsum (fun x => gsum (fun k => f x (hh + k)) (n - hh)) hh = _
      rw [e1, per_hh f hh m, hm])
  rw [s1, LibAccW65Sum.gs_swap (fun hh x => gsum (fun y => ind (Nat.blt x hh && Nat.ble hh y) * f x y) n) n (n + 1)]
  refine cross_cnt.gs_eq' _ _ n (fun x _ => ?_)
  show gsum (fun hh => gsum (fun y => ind (Nat.blt x hh && Nat.ble hh y) * f x y) n) (n + 1) = _
  rw [LibAccW65Sum.gs_swap (fun hh y => ind (Nat.blt x hh && Nat.ble hh y) * f x y) n (n + 1)]
  exact cross_cnt.gs_eq' _ _ n (fun y _ => LibAccW65Sum.gs_mulr (fun hh => ind (Nat.blt x hh && Nat.ble hh y)) (f x y) (n + 1))

/-- distance of a pair x < y, 0 otherwise. -/
def dd (x y : Nat) : Nat := cond (Nat.blt x y) (y - x) 0

theorem cnt_dd (x y n : Nat) (hy : y < n) :
    gsum (fun hh => ind (Nat.blt x hh && Nat.ble hh y)) (n + 1) = dd x y := by
  unfold dd
  cases hb : Nat.blt x y
  · show _ = 0
    refine gs_zero_below _ (n + 1) (fun hh _ => ?_)
    cases h1 : Nat.blt x hh
    · rfl
    · cases h2 : Nat.ble hh y
      · rfl
      · have : x < y := Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
        rw [show Nat.blt x y = true from Nat.ble_eq_true_of_le this] at hb
        exact Bool.noConfusion hb
  · show _ = y - x
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_ble_eq_true hb)
    rw [← hd, cross_cnt x d n (by rw [hd]; exact Nat.le_of_lt hy)]
    show d + 1 = x + 1 + d - x
    rw [show x + 1 + d = x + (d + 1) by lib_nat]
    exact (LibAccW65Sum.add_sub_l x (d + 1)).symm

/-- **W66cls step 2: the distances of marked pairs.** -/
theorem dist_bound (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n : Nat)
    (ha : ∀ g i, a g i < 6) (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = T y)
    (e : Nat → Nat → Bool)
    (hT : ∀ x y β, x < y → y < n → e x y = true → Lf (Jb x y β) n T ≠ .z) :
    gsum (fun x => gsum (fun y => dd x y * ind (e x y)) n) n ≤ (n + 1) * (48 * wiresM a r n) := by
  have s := sum_hh T h a r n ha hC e hT
  rw [total (fun x y => ind (e x y)) n, LibAccHashCnt.gsum_const] at s
  refine Nat.le_trans (Nat.le_of_eq ?_) s
  refine cross_cnt.gs_eq' _ _ n (fun x _ => cross_cnt.gs_eq' _ _ n (fun y hy => ?_))
  show dd x y * ind (e x y) = gsum (fun hh => ind (Nat.blt x hh && Nat.ble hh y)) (n + 1) * ind (e x y)
  rw [cnt_dd x y n hy]

end LibAccW66Cls
#print axioms LibAccW66Cls.sum_hh
#print axioms LibAccW66Cls.gs_zero_below
#print axioms LibAccW66Cls.ble_self_add
#print axioms LibAccW66Cls.shift
#print axioms LibAccW66Cls.pfx
#print axioms LibAccW66Cls.ble_add
#print axioms LibAccW66Cls.ble_add'
#print axioms LibAccW66Cls.gs_ones
#print axioms LibAccW66Cls.gs_ble
#print axioms LibAccW66Cls.cross_cnt
#print axioms LibAccW66Cls.ind_and
#print axioms LibAccW66Cls.per_hh
#print axioms LibAccW66Cls.total
#print axioms LibAccW66Cls.cnt_dd
#print axioms LibAccW66Cls.dist_bound
