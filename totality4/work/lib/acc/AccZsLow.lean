/-
  lib/acc/AccZsLow.lean — T46 shared library, P vs NP cell 5' (round 1387, ladder P1b of zs4 route Z1). Lower bound
  for the number of subfamilies hitting a target in (Z/6)^B. Assume the Davenport property for masks below n with
  constant D: every mask of size at least D contains a nonempty zero-sum subfamily. Then for every mask M of size k and
  every target h hit by some subfamily inside M, 2^k <= 2^(2D) * F M n h (fg_low). Proof: shrink a hitting subfamily U0
  to size < D by removing zero-sum pieces (shrink); the rest of the mask still has size >= D, so it contains a nonempty
  zero-sum T; for a in T both h and h - g a are hit inside M - a (by U0 and by U0 + T - a), and F_remove doubles.
  In particular the number of zero-sum subfamilies of n vectors is at least 2^(n - 2D).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZsCount
namespace LibAccZsLow
set_option autoImplicit false
open LibMod (md)
open LibAccF2Enum (upd upd_lt upd_self)
open LibAccZsCount (sv F F_remove F_pos F_wit sv_agree md_shift md_six h6)

/-- number of j < n with M j. -/
def msz (M : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => msz M n + cond (M n) 1 0

theorem msz_agree (x y : Nat → Bool) : ∀ n, (∀ j, j < n → x j = y j) → msz x n = msz y n
  | 0, _ => rfl
  | n + 1, e => by
    show msz x n + cond (x n) 1 0 = msz y n + cond (y n) 1 0
    rw [msz_agree x y n (fun j hj => e j (Nat.lt_succ_of_lt hj)), e n (Nat.lt_succ_self n)]

/-- disjoint below n. -/
def Dsj (n : Nat) (x y : Nat → Bool) : Prop := ∀ j, j < n → x j = true → y j = false

theorem sv_or (g : Nat → Nat → Nat) (x y : Nat → Bool) (t : Nat) : ∀ n, Dsj n x y →
    sv g (fun j => x j || y j) t n = sv g x t n + sv g y t n
  | 0, _ => rfl
  | n + 1, d => by
    show sv g (fun j => x j || y j) t n + cond (x n || y n) (g n t) 0 =
      sv g x t n + cond (x n) (g n t) 0 + (sv g y t n + cond (y n) (g n t) 0)
    rw [sv_or g x y t n (fun j hj => d j (Nat.lt_succ_of_lt hj))]
    generalize sv g x t n = p; generalize sv g y t n = q
    cases ex : x n with
    | true => rw [d n (Nat.lt_succ_self n) ex]; show p + q + g n t = p + g n t + (q + 0); lib_nat
    | false =>
      cases y n with
      | true => show p + q + g n t = p + 0 + (q + g n t); lib_nat
      | false => show p + q + 0 = p + 0 + (q + 0); lib_nat

theorem msz_or (x y : Nat → Bool) : ∀ n, Dsj n x y → msz (fun j => x j || y j) n = msz x n + msz y n
  | 0, _ => rfl
  | n + 1, d => by
    show msz (fun j => x j || y j) n + cond (x n || y n) 1 0 = msz x n + cond (x n) 1 0 + (msz y n + cond (y n) 1 0)
    rw [msz_or x y n (fun j hj => d j (Nat.lt_succ_of_lt hj))]
    generalize msz x n = p; generalize msz y n = q
    cases ex : x n with
    | true => rw [d n (Nat.lt_succ_self n) ex]; show p + q + 1 = p + 1 + (q + 0); lib_nat
    | false =>
      cases y n with
      | true => show p + q + 1 = p + 0 + (q + 1); lib_nat
      | false => show p + q + 0 = p + 0 + (q + 0); lib_nat

/-- x inside M below n. -/
def Sub (n : Nat) (x M : Nat → Bool) : Prop := ∀ j, j < n → x j = true → M j = true

/-- split M into M minus x and x, when x is inside M. -/
theorem split_or (n : Nat) (x M : Nat → Bool) (hs : Sub n x M) :
    ∀ j, j < n → M j = ((M j && !x j) || x j) := fun j hj => by
  cases ex : x j with
  | true => rw [hs j hj ex]; rfl
  | false => cases M j <;> rfl

theorem dsj_diff (n : Nat) (x M : Nat → Bool) : Dsj n (fun j => M j && !x j) x := fun j _ h => by
  have h' : (M j && !x j) = true := h
  revert h'; cases x j <;> cases M j <;> intro h' <;> first | rfl | exact Bool.noConfusion h'

theorem msz_split (n : Nat) (x M : Nat → Bool) (hs : Sub n x M) :
    msz M n = msz (fun j => M j && !x j) n + msz x n := by
  rw [msz_agree M (fun j => (M j && !x j) || x j) n (split_or n x M hs)]
  exact msz_or _ x n (dsj_diff n x M)

theorem sv_split (g : Nat → Nat → Nat) (t n : Nat) (x M : Nat → Bool) (hs : Sub n x M) :
    sv g M t n = sv g (fun j => M j && !x j) t n + sv g x t n := by
  rw [sv_agree g M (fun j => (M j && !x j) || x j) t n (split_or n x M hs)]
  exact sv_or g _ x t n (dsj_diff n x M)

theorem msz_pos (x : Nat → Bool) : ∀ n, (Exists fun j => j < n ∧ x j = true) → 1 ≤ msz x n
  | 0, ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)
  | n + 1, ⟨j, hj, hx⟩ => by
    show 1 ≤ msz x n + cond (x n) 1 0
    cases Nat.lt_or_ge j n with
    | inl hl => exact Nat.le_trans (msz_pos x n ⟨j, hl, hx⟩) (Nat.le_add_right _ _)
    | inr hg =>
      rw [← Nat.le_antisymm (Nat.le_of_lt_succ hj) hg, hx]; exact Nat.le_add_left 1 _

theorem md_add_zero (a b : Nat) (hb : md 6 b = 0) : md 6 (a + b) = md 6 a := by
  rw [← LibMod.md_add_r h6 a b, hb, Nat.add_zero]

/-- the Davenport property for masks below n with constant D. -/
def Dav (n B D : Nat) (g : Nat → Nat → Nat) : Prop :=
  ∀ M : Nat → Bool, D ≤ msz M n → Exists fun T : Nat → Bool => Sub n T M ∧ (Exists fun j => j < n ∧ T j = true) ∧
    ∀ t, t < B → md 6 (sv g T t n) = 0

/-- hits h. -/
def Hit (n B : Nat) (g : Nat → Nat → Nat) (x : Nat → Bool) (h : Nat → Nat) : Prop :=
  ∀ t, t < B → md 6 (sv g x t n) = md 6 (h t)

theorem sub_trans (n : Nat) (x y z : Nat → Bool) (h1 : Sub n x y) (h2 : Sub n y z) : Sub n x z :=
  fun j hj hx => h2 j hj (h1 j hj hx)

/-- shrink a hitting subfamily below size D. -/
theorem shrink (n B D : Nat) (g : Nat → Nat → Nat) (HD : Dav n B D g) (M : Nat → Bool) (h : Nat → Nat) :
    ∀ s (x : Nat → Bool), msz x n ≤ s → Sub n x M → Hit n B g x h →
      Exists fun x' : Nat → Bool => Sub n x' M ∧ Hit n B g x' h ∧ msz x' n < D
  | s, x, hs, hsub, hh => by
    cases Nat.lt_or_ge (msz x n) D with
    | inl hl => exact ⟨x, hsub, hh, hl⟩
    | inr hg =>
      have ⟨T, hT, hne, hz⟩ := HD x hg
      have e := msz_split n T x hT
      have h1 := msz_pos T n hne
      match s with
      | 0 =>
        have : msz x n = 0 := Nat.le_antisymm hs (Nat.zero_le _)
        rw [this] at e
        exact absurd (Nat.le_trans h1 (Nat.le_add_left _ _)) (by rw [← e]; exact Nat.not_succ_le_zero 0)
      | s + 1 =>
        have hs' : msz (fun j => x j && !T j) n ≤ s := by
          have : msz (fun j => x j && !T j) n + 1 ≤ s + 1 :=
            Nat.le_trans (Nat.add_le_add_left h1 _) (e ▸ hs)
          exact Nat.le_of_succ_le_succ this
        refine shrink n B D g HD M h s _ hs' (fun j hj hx => hsub j hj ?_) (fun t ht => ?_)
        · revert hx; cases x j <;> intro hx <;> first | rfl | exact Bool.noConfusion hx
        · rw [← hh t ht, sv_split g t n T x hT, md_add_zero _ _ (hz t ht)]

theorem single_one' (a : Nat) : ∀ n, a < n → msz (fun j => Nat.beq j a) n = 1
  | 0, ha => absurd ha (Nat.not_lt_zero a)
  | n + 1, ha => by
    show msz (fun j => Nat.beq j a) n + cond (Nat.beq n a) 1 0 = 1
    cases Nat.lt_or_ge a n with
    | inl hl =>
      have : Nat.beq n a = false := by
        cases e : Nat.beq n a with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true e) (Nat.ne_of_gt hl)
      rw [single_one' a n hl, this]; rfl
    | inr hg =>
      have han : a = n := Nat.le_antisymm (Nat.le_of_lt_succ ha) hg
      subst han
      rw [msz_zero a (fun j hj => by
        cases e : Nat.beq j a with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true e) (Nat.ne_of_lt hj)), LibAccF2Enum.beq_self a]; rfl
where
  msz_zero (m : Nat) (h : ∀ j, j < m → Nat.beq j a = false) : msz (fun j => Nat.beq j a) m = 0 :=
    (msz_agree _ (fun _ => false) m h).trans (mz m)
  mz : ∀ m, msz (fun _ => false) m = 0
    | 0 => rfl
    | m + 1 => by show msz (fun _ => false) m + 0 = 0; rw [mz m]

theorem single_split' (g : Nat → Nat → Nat) (T : Nat → Bool) (a t : Nat) : ∀ n, a < n → T a = true →
    sv g T t n = sv g (upd a false T) t n + g a t
  | 0, ha, _ => absurd ha (Nat.not_lt_zero a)
  | n + 1, ha, hT => by
    show sv g T t n + cond (T n) (g n t) 0 = sv g (upd a false T) t n + cond (upd a false T n) (g n t) 0 + g a t
    cases Nat.lt_or_ge a n with
    | inl hl =>
      have hn : upd a false T n = T n := by
        show cond (Nat.beq n a) false (T n) = T n
        have : Nat.beq n a = false := by
          cases e : Nat.beq n a with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true e) (Nat.ne_of_gt hl)
        rw [this]; rfl
      rw [hn, single_split' g T a t n hl hT]
      generalize sv g (upd a false T) t n = p; generalize cond (T n) (g n t) 0 = q; lib_nat
    | inr hg =>
      have han : a = n := Nat.le_antisymm (Nat.le_of_lt_succ ha) hg
      subst han
      rw [upd_self, hT, sv_agree g (upd a false T) T t a (fun j hj => upd_lt a false T j hj)]
      show sv g T t a + g a t = sv g T t a + 0 + g a t
      rfl

/-- **fg_low**: 2^k <= 2^(2D) F M n h when M has size k and h is hit inside M. -/
theorem fg_low (n B D : Nat) (g : Nat → Nat → Nat) (HD : Dav n B D g) : ∀ k (M : Nat → Bool) (h : Nat → Nat),
    msz M n = k → (Exists fun x : Nat → Bool => Sub n x M ∧ Hit n B g x h) → 2 ^ k ≤ 2 ^ (2 * D) * F B g M n h
  | 0, M, h, _, ⟨x, hs, hh⟩ => by
    have := F_pos B g M n h x hs hh
    exact Nat.le_trans (Nat.le_trans (Nat.le_refl 1) (two_pow_pos (2 * D))) (Nat.le_mul_of_pos_right _ this)
  | k + 1, M, h, hk, ⟨x, hs, hh⟩ => by
    have hF1 := F_pos B g M n h x hs hh
    cases Nat.lt_or_ge (k + 1) (2 * D + 1) with
    | inl hl =>
      exact Nat.le_trans (pow_mono (Nat.le_of_lt_succ hl)) (Nat.le_mul_of_pos_right _ hF1)
    | inr hg =>
      have ⟨U, hU, hUh, hUs⟩ := shrink n B D g HD M h (msz x n) x (Nat.le_refl _) hs hh
      -- the rest of the mask
      have eM := msz_split n U M hU
      have hR : D ≤ msz (fun j => M j && !U j) n := by
        rw [hk] at eM
        -- k + 1 = r + u, u < D, k + 1 >= 2D + 1
        generalize msz (fun j => M j && !U j) n = r at eM ⊢
        generalize msz U n = u at eM hUs
        cases Nat.lt_or_ge r D with
        | inr q => exact q
        | inl q =>
          have : k + 1 < D + D := eM ▸ Nat.add_lt_add q hUs
          exact absurd (Nat.lt_of_lt_of_le this (by rw [show D + D = 2 * D by lib_nat]; exact Nat.le_of_succ_le_succ hg |> Nat.le_succ_of_le))
            (Nat.lt_irrefl _)
      have ⟨T, hT, ⟨a, ha, hTa⟩, hz⟩ := HD _ hR
      have hMU : (M a && !U a) = true := hT a ha hTa
      have hMa : M a = true := by
        revert hMU; cases M a <;> intro q <;> first | rfl | exact Bool.noConfusion q
      have hUa : U a = false := by
        revert hMU; cases U a <;> cases M a <;> intro q <;> first | rfl | exact Bool.noConfusion q
      have eF := F_remove B g M a hMa n h ha
      let M' := upd a false M
      have hk' : msz M' n = k := by
        have e2 := msz_split n (upd a false (fun _ => false) |> fun _ => fun j => Nat.beq j a) M (fun j _ hj => by
          have : j = a := Nat.eq_of_beq_eq_true hj
          rw [this]; exact hMa)
        have e3 : msz (fun j => Nat.beq j a) n = 1 := single_one a n ha
        have e4 : msz (fun j => M j && !Nat.beq j a) n = msz M' n :=
          msz_agree _ _ n (fun j _ => by
            show (M j && !Nat.beq j a) = cond (Nat.beq j a) false (M j)
            cases Nat.beq j a <;> cases M j <;> rfl)
        rw [e3, e4, hk] at e2
        exact Nat.succ.inj e2.symm |> fun q => q.symm |> fun q => q.symm
      -- witness for h inside M'
      have w1 : Exists fun x : Nat → Bool => Sub n x M' ∧ Hit n B g x h := ⟨U, fun j hj hx => by
          show cond (Nat.beq j a) false (M j) = true
          have hja : Nat.beq j a = false := by
            cases e : Nat.beq j a with
            | false => rfl
            | true => rw [Nat.eq_of_beq_eq_true e, hUa] at hx; exact Bool.noConfusion hx
          rw [hja]; exact hU j hj hx, hUh⟩
      -- witness for h - g a inside M'
      let T' := upd a false T
      have w2 : Exists fun x : Nat → Bool => Sub n x M' ∧ Hit n B g x (fun t => h t + 5 * g a t) := by
        refine ⟨fun j => U j || T' j, fun j hj hx => ?_, fun t ht => ?_⟩
        · have hx2 : (U j || T' j) = true := hx
          show cond (Nat.beq j a) false (M j) = true
          cases e : Nat.beq j a with
          | true =>
            have hj' : j = a := Nat.eq_of_beq_eq_true e
            subst hj'
            have : T' j = false := upd_self j false T
            rw [hUa, this] at hx2; exact Bool.noConfusion hx2
          | false =>
            show M j = true
            cases eU : U j with
            | true => exact hU j hj eU
            | false =>
              rw [eU] at hx2
              have hx' : cond (Nat.beq j a) false (T j) = true := hx2
              rw [e] at hx'
              have h3 : (M j && !U j) = true := hT j hj hx'
              revert h3; cases M j <;> intro q <;> first | rfl | exact Bool.noConfusion q
        · have dUT : Dsj n U T' := fun j hj hu => by
            show cond (Nat.beq j a) false (T j) = false
            cases Nat.beq j a
            · have hq : T j = true → (M j && !U j) = true := hT j hj
              revert hq; cases T j <;> intro q
              · rfl
              · have h4 := q rfl; rw [hu] at h4; revert h4; cases M j <;> intro h4 <;> exact nomatch h4
            · rfl
          rw [sv_or g U T' t n dUT]
          -- sv T = sv T' + g a
          have eT : sv g T t n = sv g T' t n + g a t := single_split g T a t n ha hTa
          have hzT := hz t ht
          rw [eT] at hzT
          -- md (sv U + sv T') = md (h + 5 g a)
          have e5 := md_shift _ _ (5 * g a t) (show md 6 (sv g U t n + (sv g T' t n + g a t)) = md 6 (h t) by
            rw [md_add_zero_r _ _ hzT]; exact hUh t ht)
          rw [show sv g U t n + (sv g T' t n + g a t) + 5 * g a t = sv g U t n + sv g T' t n + g a t + 5 * g a t by lib_nat,
            md_six] at e5
          exact e5
      have i1 := fg_low n B D g HD k M' h hk' w1
      have i2 := fg_low n B D g HD k M' _ hk' w2
      rw [eF, Nat.left_distrib]
      show 2 ^ k * 2 ≤ _
      calc 2 ^ k * 2 = 2 ^ k + 2 ^ k := by lib_nat
        _ ≤ _ := Nat.add_le_add i1 i2
where
  two_pow_pos : ∀ a, 1 ≤ 2 ^ a
    | 0 => Nat.le_refl 1
    | a + 1 => Nat.le_trans (two_pow_pos a) (by show 2 ^ a ≤ 2 ^ a * 2; exact Nat.le_mul_of_pos_right _ (by decide))
  pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  single_one (a : Nat) : ∀ n, a < n → msz (fun j => Nat.beq j a) n = 1 := fun n ha => by
    exact single_one' a n ha
  md_add_zero_r (a b : Nat) (hb : md 6 b = 0) : md 6 (a + b) = md 6 a := md_add_zero a b hb
  single_split (g : Nat → Nat → Nat) (T : Nat → Bool) (a t : Nat) : ∀ n, a < n → T a = true →
      sv g T t n = sv g (upd a false T) t n + g a t := fun n ha hT => single_split' g T a t n ha hT

theorem msz_all : ∀ n, msz (fun _ => true) n = n
  | 0 => rfl
  | n + 1 => by show msz (fun _ => true) n + 1 = n + 1; rw [msz_all n]

/-- **zs_count**: n vectors with the Davenport property have at least 2^(n - 2D) zero-sum subfamilies
    (empty one included): 2^n <= 2^(2D) F (all) n 0. -/
theorem zs_count (n B D : Nat) (g : Nat → Nat → Nat) (HD : Dav n B D g) :
    2 ^ n ≤ 2 ^ (2 * D) * F B g (fun _ => true) n (fun _ => 0) :=
  fg_low n B D g HD n (fun _ => true) (fun _ => 0) (msz_all n)
    ⟨fun _ => false, fun _ _ h => Bool.noConfusion h, fun t _ => by
      show md 6 (sv g (fun _ => false) t n) = md 6 0
      rw [sv_none g t n]⟩
where
  sv_none (g : Nat → Nat → Nat) (t : Nat) : ∀ n, sv g (fun _ => false) t n = 0
    | 0 => rfl
    | n + 1 => by show sv g (fun _ => false) t n + 0 = 0; rw [sv_none g t n]

end LibAccZsLow

#print axioms LibAccZsLow.zs_count
#print axioms LibAccZsLow.fg_low
#print axioms LibAccZsLow.shrink
#print axioms LibAccZsLow.single_one'
#print axioms LibAccZsLow.single_split'
#print axioms LibAccZsLow.msz_all
#print axioms LibAccZsLow.sv_or
#print axioms LibAccZsLow.msz_or
#print axioms LibAccZsLow.msz_split
#print axioms LibAccZsLow.sv_split
#print axioms LibAccZsLow.msz_pos
#print axioms LibAccZsLow.md_add_zero
#print axioms LibAccZsLow.split_or
#print axioms LibAccZsLow.dsj_diff
#print axioms LibAccZsLow.sub_trans
#print axioms LibAccZsLow.msz_agree
