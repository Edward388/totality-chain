/-
  lib/acc/AccZsCount.lean — T46 shared library, P vs NP cell 5' (round 1386, ladder P1a of zs4 route Z1). Counting
  subfamilies with a prescribed sum in (Z/6)^B. For vectors g j (coordinates g j t, t < B) and a mask M, F M n h is the
  number of x below n inside M whose sum is congruent to h mod 6 in every coordinate, defined by recursion on the last
  index (take n or not; the target moves to h + 5 g n = h - g n). Proved: F depends on h only mod 6 (F_congr) and on M
  only below n (F_agree); removing any index a of the mask splits the count (F_remove:
  F M n h = F (M - a) n h + F (M - a) n (h - g a)); F is positive exactly when some x inside M hits h (F_pos, F_wit).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2Enum
import lib.ModN
namespace LibAccZsCount
set_option autoImplicit false
open LibMod (md)
open LibAccF2Enum (upd upd_lt upd_self)

section
variable (B : Nat) (g : Nat → Nat → Nat)

/-- coordinate t of the sum of the g j with j < n and x j. -/
def sv (x : Nat → Bool) (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sv x t n + cond (x n) (g n t) 0

/-- a and b agree mod 6 in every coordinate below B. -/
def eqB (a b : Nat → Nat) : Nat → Bool
  | 0 => true
  | t + 1 => eqB a b t && Nat.beq (md 6 (a t)) (md 6 (b t))

/-- number of x inside M below n with sum = h (mod 6, coordinates below B). -/
def F (M : Nat → Bool) : Nat → (Nat → Nat) → Nat
  | 0, h => cond (eqB h (fun _ => 0) B) 1 0
  | n + 1, h => F M n h + cond (M n) (F M n (fun t => h t + 5 * g n t)) 0

end

theorem h6 : (0 : Nat) < 6 := by decide

theorem eqB_t (a b : Nat → Nat) : ∀ B, eqB a b B = true → ∀ t, t < B → md 6 (a t) = md 6 (b t)
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | B + 1, h, t, ht => by
    have h' : (eqB a b B && Nat.beq (md 6 (a B)) (md 6 (b B))) = true := h
    cases e1 : eqB a b B with
    | false => rw [e1] at h'; exact Bool.noConfusion h'
    | true =>
      rw [e1] at h'
      cases Nat.lt_or_ge t B with
      | inl hl => exact eqB_t a b B e1 t hl
      | inr hg =>
        rw [Nat.le_antisymm (Nat.le_of_lt_succ ht) hg]
        exact LibMod.beq_true h'

theorem eqB_of (a b : Nat → Nat) : ∀ B, (∀ t, t < B → md 6 (a t) = md 6 (b t)) → eqB a b B = true
  | 0, _ => rfl
  | B + 1, h => by
    show (eqB a b B && Nat.beq (md 6 (a B)) (md 6 (b B))) = true
    rw [eqB_of a b B (fun t ht => h t (Nat.lt_succ_of_lt ht)), h B (Nat.lt_succ_self B), LibMod.beq_self]; rfl

theorem eqB_congr (a a' b : Nat → Nat) (B : Nat) (h : ∀ t, t < B → md 6 (a t) = md 6 (a' t)) : eqB a b B = eqB a' b B := by
  cases e : eqB a b B with
  | true =>
    have := eqB_t a b B e
    exact (eqB_of a' b B (fun t ht => (h t ht).symm.trans (this t ht))).symm
  | false =>
    cases e' : eqB a' b B with
    | false => rfl
    | true =>
      have := eqB_t a' b B e'
      have := eqB_of a b B (fun t ht => (h t ht).trans (this t ht))
      rw [e] at this; exact Bool.noConfusion this

theorem md_shift (a a' c : Nat) (h : md 6 a = md 6 a') : md 6 (a + c) = md 6 (a' + c) := by
  rw [← LibMod.md_add_l h6 a c, h, LibMod.md_add_l h6 a' c]

/-- F depends on the target only mod 6. -/
theorem F_congr (B : Nat) (g : Nat → Nat → Nat) (M : Nat → Bool) : ∀ n (h h' : Nat → Nat),
    (∀ t, t < B → md 6 (h t) = md 6 (h' t)) → F B g M n h = F B g M n h'
  | 0, h, h', e => by show cond (eqB h _ B) 1 0 = cond (eqB h' _ B) 1 0; rw [eqB_congr h h' _ B e]
  | n + 1, h, h', e => by
    show F B g M n h + cond (M n) (F B g M n (fun t => h t + 5 * g n t)) 0 =
      F B g M n h' + cond (M n) (F B g M n (fun t => h' t + 5 * g n t)) 0
    rw [F_congr B g M n h h' e, F_congr B g M n (fun t => h t + 5 * g n t) (fun t => h' t + 5 * g n t)
      (fun t ht => md_shift _ _ _ (e t ht))]

/-- F reads the mask only below n. -/
theorem F_agree (B : Nat) (g : Nat → Nat → Nat) (M M' : Nat → Bool) : ∀ n (h : Nat → Nat),
    (∀ j, j < n → M j = M' j) → F B g M n h = F B g M' n h
  | 0, _, _ => rfl
  | n + 1, h, e => by
    show F B g M n h + cond (M n) (F B g M n (fun t => h t + 5 * g n t)) 0 =
      F B g M' n h + cond (M' n) (F B g M' n (fun t => h t + 5 * g n t)) 0
    have e' : ∀ j, j < n → M j = M' j := fun j hj => e j (Nat.lt_succ_of_lt hj)
    rw [F_agree B g M M' n h e', F_agree B g M M' n _ e', e n (Nat.lt_succ_self n)]

theorem cond_add (b : Bool) (p q : Nat) : cond b (p + q) 0 = cond b p 0 + cond b q 0 := by cases b <;> rfl

/-- **removal**: splitting the count at any index a of the mask. -/
theorem F_remove (B : Nat) (g : Nat → Nat → Nat) (M : Nat → Bool) (a : Nat) (hM : M a = true) : ∀ n (h : Nat → Nat),
    a < n → F B g M n h = F B g (upd a false M) n h + F B g (upd a false M) n (fun t => h t + 5 * g a t)
  | 0, _, ha => absurd ha (Nat.not_lt_zero a)
  | n + 1, h, ha => by
    show F B g M n h + cond (M n) (F B g M n (fun t => h t + 5 * g n t)) 0 =
      (F B g (upd a false M) n h + cond (upd a false M n) (F B g (upd a false M) n (fun t => h t + 5 * g n t)) 0) +
      (F B g (upd a false M) n (fun t => h t + 5 * g a t) +
        cond (upd a false M n) (F B g (upd a false M) n (fun t => h t + 5 * g a t + 5 * g n t)) 0)
    cases Nat.lt_or_ge a n with
    | inl hl =>
      have hn : upd a false M n = M n := by
        show cond (Nat.beq n a) false (M n) = M n
        rw [beqF (Nat.ne_of_gt hl)]; rfl
      rw [hn, F_remove B g M a hM n h hl, F_remove B g M a hM n _ hl, cond_add,
        F_congr B g (upd a false M) n (fun t => h t + 5 * g n t + 5 * g a t) (fun t => h t + 5 * g a t + 5 * g n t)
          (fun t _ => congrArg (md 6) (by lib_nat))]
      generalize F B g (upd a false M) n h = p
      generalize F B g (upd a false M) n (fun t => h t + 5 * g a t) = q
      generalize cond (M n) (F B g (upd a false M) n (fun t => h t + 5 * g n t)) 0 = r
      generalize cond (M n) (F B g (upd a false M) n (fun t => h t + 5 * g a t + 5 * g n t)) 0 = s
      lib_nat
    | inr hg =>
      have han : a = n := Nat.le_antisymm (Nat.le_of_lt_succ ha) hg
      subst han
      rw [upd_self, hM]
      have ag : ∀ j, j < a → upd a false M j = M j := fun j hj => upd_lt a false M j hj
      rw [F_agree B g (upd a false M) M a h ag, F_agree B g (upd a false M) M a _ ag]
      show _ = F B g M a h + 0 + (F B g M a (fun t => h t + 5 * g a t) + 0)
      rfl
where
  beqF {i j : Nat} (h : i ≠ j) : Nat.beq i j = false := by
    cases e : Nat.beq i j with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem sv_agree (g : Nat → Nat → Nat) (x y : Nat → Bool) (t : Nat) : ∀ n, (∀ j, j < n → x j = y j) → sv g x t n = sv g y t n
  | 0, _ => rfl
  | n + 1, e => by
    show sv g x t n + cond (x n) (g n t) 0 = sv g y t n + cond (y n) (g n t) 0
    rw [sv_agree g x y t n (fun j hj => e j (Nat.lt_succ_of_lt hj)), e n (Nat.lt_succ_self n)]

theorem md_six (a c : Nat) : md 6 (a + c + 5 * c) = md 6 a := by
  rw [show a + c + 5 * c = a + 6 * c by lib_nat, LibMod.md_add_mul h6]

/-- a subfamily inside the mask hitting the target makes the count positive. -/
theorem F_pos (B : Nat) (g : Nat → Nat → Nat) (M : Nat → Bool) : ∀ n (h : Nat → Nat) (x : Nat → Bool),
    (∀ j, j < n → x j = true → M j = true) → (∀ t, t < B → md 6 (sv g x t n) = md 6 (h t)) → 1 ≤ F B g M n h
  | 0, h, x, _, hh => by
    show 1 ≤ cond (eqB h (fun _ => 0) B) 1 0
    rw [eqB_of h (fun _ => 0) B (fun t ht => (hh t ht).symm)]; exact Nat.le_refl 1
  | n + 1, h, x, hs, hh => by
    show 1 ≤ F B g M n h + cond (M n) (F B g M n (fun t => h t + 5 * g n t)) 0
    cases ex : x n with
    | false =>
      have hh' : ∀ t, t < B → md 6 (sv g x t n) = md 6 (h t) := fun t ht => by
        have := hh t ht
        rw [show sv g x t (n + 1) = sv g x t n + cond (x n) (g n t) 0 from rfl, ex] at this
        exact this
      exact Nat.le_trans (F_pos B g M n h x (fun j hj => hs j (Nat.lt_succ_of_lt hj)) hh') (Nat.le_add_right _ _)
    | true =>
      have hMn := hs n (Nat.lt_succ_self n) ex
      have hh' : ∀ t, t < B → md 6 (sv g x t n) = md 6 (h t + 5 * g n t) := fun t ht => by
        have := hh t ht
        rw [show sv g x t (n + 1) = sv g x t n + cond (x n) (g n t) 0 from rfl, ex] at this
        have e2 := md_shift _ _ (5 * g n t) this
        rw [show sv g x t n + cond true (g n t) 0 + 5 * g n t = sv g x t n + g n t + 5 * g n t from rfl, md_six] at e2
        exact e2
      rw [hMn]
      exact Nat.le_trans (F_pos B g M n _ x (fun j hj => hs j (Nat.lt_succ_of_lt hj)) hh') (Nat.le_add_left _ _)

/-- a positive count has a witness. -/
theorem F_wit (B : Nat) (g : Nat → Nat → Nat) (M : Nat → Bool) : ∀ n (h : Nat → Nat), 1 ≤ F B g M n h →
    Exists fun x : Nat → Bool => (∀ j, j < n → x j = true → M j = true) ∧ ∀ t, t < B → md 6 (sv g x t n) = md 6 (h t)
  | 0, h, hp => by
    have e : eqB h (fun _ => 0) B = true := by
      cases e : eqB h (fun _ => 0) B with
      | true => rfl
      | false => rw [show F B g M 0 h = cond (eqB h (fun _ => 0) B) 1 0 from rfl, e] at hp; exact absurd hp (by decide)
    exact ⟨fun _ => false, fun j hj => absurd hj (Nat.not_lt_zero j), fun t ht => (eqB_t _ _ B e t ht).symm⟩
  | n + 1, h, hp => by
    cases e : F B g M n h with
    | succ k =>
      have ⟨x, hs, hh⟩ := F_wit B g M n h (by rw [e]; exact Nat.succ_le_succ (Nat.zero_le k))
      refine ⟨upd n false x, fun j hj hx => ?_, fun t ht => ?_⟩
      · cases Nat.lt_or_ge j n with
        | inl hl => rw [upd_lt n false x j hl] at hx; exact hs j hl hx
        | inr hg =>
          rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) hg, upd_self] at hx; exact Bool.noConfusion hx
      · show md 6 (sv g (upd n false x) t n + cond (upd n false x n) (g n t) 0) = md 6 (h t)
        rw [upd_self, sv_agree g (upd n false x) x t n (fun j hj => upd_lt n false x j hj)]
        exact hh t ht
    | zero =>
      have hp' : 1 ≤ F B g M n h + cond (M n) (F B g M n (fun t => h t + 5 * g n t)) 0 := hp
      rw [e, Nat.zero_add] at hp'
      cases eM : M n with
      | false => rw [eM] at hp'; exact absurd hp' (fun q => Nat.not_succ_le_zero 0 q)
      | true =>
        rw [eM] at hp'
        have ⟨x, hs, hh⟩ := F_wit B g M n _ hp'
        refine ⟨upd n true x, fun j hj hx => ?_, fun t ht => ?_⟩
        · cases Nat.lt_or_ge j n with
          | inl hl => rw [upd_lt n true x j hl] at hx; exact hs j hl hx
          | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) hg]; exact eM
        · show md 6 (sv g (upd n true x) t n + cond (upd n true x n) (g n t) 0) = md 6 (h t)
          rw [upd_self, sv_agree g (upd n true x) x t n (fun j hj => upd_lt n true x j hj)]
          have := md_shift _ _ (g n t) (hh t ht)
          rw [show h t + 5 * g n t + g n t = h t + g n t + 5 * g n t by lib_nat, md_six] at this
          exact this

end LibAccZsCount

#print axioms LibAccZsCount.F_remove
#print axioms LibAccZsCount.F_congr
#print axioms LibAccZsCount.F_agree
#print axioms LibAccZsCount.F_pos
#print axioms LibAccZsCount.F_wit
#print axioms LibAccZsCount.sv_agree
#print axioms LibAccZsCount.md_six
#print axioms LibAccZsCount.md_shift
#print axioms LibAccZsCount.eqB_t
#print axioms LibAccZsCount.eqB_of
#print axioms LibAccZsCount.eqB_congr
#print axioms LibAccZsCount.cond_add
#print axioms LibAccZsCount.h6
