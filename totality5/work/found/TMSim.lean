/-
  Line Turing machines → register machines, part 4. found/TMSim — a
  register program simulating a Turing machine (found/TMReg):
  registers 0 = left half, 1 = right half, 2 = head bit, 3 = its negation,
  4 = "a rule fired", 5 = next head bit; scratch 7–19; the state is one-hot
  in S_q = 20 + 2q, the next state in N_q = 21 + 2q.  One step: clear the
  flag, dispatch over all (q, h) with a rule (guarded by S_q and the head
  register; the body writes and moves the tape and records the next state),
  then, if a rule fired, move N into S and the next head bit into place.
  Each step of the machine is simulated by one step program, a halted
  machine leaves the encoding unchanged with the flag 0, and so a halting
  run is simulated by `while flag (step)`.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.TMReg

namespace Found

namespace TMS

open RC TMR

/-! ## arithmetic on the layout -/

theorem lelit (a b : Nat) (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem ne_lt {a b : Nat} (h : a < b) : a ≠ b := fun e => by
  rw [e] at h
  exact Nat.lt_irrefl _ h

theorem ne_gt {a b : Nat} (h : a < b) : b ≠ a := fun e => ne_lt h e.symm

theorem two_inj : (a b : Nat) → 2 * a = 2 * b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (two_inj a b (Nat.succ.inj (Nat.succ.inj (show 2 * a + 1 + 1 = 2 * b + 1 + 1 from h))))

theorem odd_ne : (a b : Nat) → 2 * a + 1 ≠ 2 * b
  | 0, 0, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | 0, b + 1, h => Nat.noConfusion (Nat.succ.inj (show 0 + 1 = 2 * b + 1 + 1 from h))
  | a + 1, b + 1, h => odd_ne a b (Nat.succ.inj (Nat.succ.inj (show 2 * a + 1 + 1 + 1 = 2 * b + 1 + 1 from h)))

/-- the halves are determined by 2·rest + bit -/
theorem half_det (a b : Nat) (x y : Bool) (h : 2 * a + bit x = 2 * b + bit y) : a = b ∧ x = y := by
  cases x with
  | false => cases y with
    | false => exact ⟨two_inj a b h, rfl⟩
    | true => exact absurd h.symm (odd_ne b a)
  | true => cases y with
    | false => exact absurd h (odd_ne a b)
    | true => exact ⟨two_inj a b (Nat.succ.inj h), rfl⟩

def Sr (q : Nat) : Nat := 20 + 2 * q
def Nr (q : Nat) : Nat := 20 + (2 * q + 1)
def Hr (h : Bool) : Nat := cond h 2 3
def xd (d : Bool) : Nat := cond d 0 1
def yd (d : Bool) : Nat := cond d 1 0

/-- registers outside the scratch area 7–19 -/
def NS (q : Nat) : Prop := q < 7 ∨ 20 ≤ q

theorem sr_ne {k : Nat} (h : k < 20) (q : Nat) : k ≠ Sr q := lt_ne h _
theorem nr_ne {k : Nat} (h : k < 20) (q : Nat) : k ≠ Nr q := lt_ne h _

theorem sr_inj {a b : Nat} (h : Sr a = Sr b) : a = b := two_inj a b (add_cancel' 20 h)
theorem nr_inj {a b : Nat} (h : Nr a = Nr b) : a = b := two_inj a b (Nat.succ.inj (add_cancel' 20 h))
theorem sr_nr (a b : Nat) : Sr a ≠ Nr b := fun e => odd_ne b a (add_cancel' 20 e).symm

theorem sr_NS (q : Nat) : NS (Sr q) := Or.inr (Nat.le_add_right 20 _)
theorem nr_NS (q : Nat) : NS (Nr q) := Or.inr (Nat.le_add_right 20 _)

theorem ns_ne {q : Nat} (h : NS q) {k : Nat} (h1 : 7 ≤ k) (h2 : k < 20) : q ≠ k := fun e => by
  cases h with
  | inl h => rw [e] at h; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h h1)
  | inr h => rw [e] at h; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h)

theorem ns_out {q : Nat} (h : NS q) : Out 7 q := by
  cases h with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (Nat.le_trans (lelit (7 + 6) 20 rfl) h)

theorem out_big (q : Nat) (h : 20 ≤ q) : Out 7 q := Or.inr (Nat.le_trans (lelit (7 + 6) 20 rfl) h)

/-! ## the encoding of a configuration -/

structure Enc (M : TM) (c : Cfg) (s : Store) : Prop where
  lq : c.q < M.nq
  eL : s 0 = c.L
  eR : s 1 = c.R
  h1 : s 2 = bit c.h
  h0 : s 3 = bit (!c.h)
  sq : s (Sr c.q) = 1
  so : ∀ q, q ≠ c.q → s (Sr q) = 0
  n0 : ∀ q, s (Nr q) = 0

theorem hr_on (s : Store) (ch : Bool) (h1 : s 2 = bit ch) (h0 : s 3 = bit (!ch)) : s (Hr ch) ≠ 0 := by
  cases ch with
  | true => exact fun e => Nat.noConfusion (h1.symm.trans e)
  | false => exact fun e => Nat.noConfusion (h0.symm.trans e)

theorem hr_off (s : Store) (ch h : Bool) (h1 : s 2 = bit ch) (h0 : s 3 = bit (!ch)) (ne : h ≠ ch) : s (Hr h) = 0 :=
  match h, ch, h1, h0, ne with
  | true, true, _, _, ne => absurd rfl ne
  | true, false, h1, _, _ => h1
  | false, true, _, h0, _ => h0
  | false, false, _, _, ne => absurd rfl ne

theorem hr_lt (h : Bool) : Hr h < 7 := by
  cases h with
  | true => exact ltlit 2 7 rfl
  | false => exact ltlit 3 7 rfl

/-- a Turing machine whose rules stay among its states -/
def WF (M : TM) : Prop := ∀ q h q' w d, M.δ q h = some (q', w, d) → q' < M.nq

/-! ## the body of a rule -/

theorem body_gen (x y q' : Nat) (hx7 : x < 7) (hy7 : y < 7) (hxy : x ≠ y) (hx5 : x ≠ 5) (hy5 : y ≠ 5)
    (hx4 : x ≠ 4) (hy4 : y ≠ 4) (w : Bool) (s : Store) :
    ∃ t, Run (.seq (push x 13 w) (.seq (pop y 5 7) (.seq (.inc (Nr q')) (.inc 4)))) s t ∧
      t x = 2 * s x + bit w ∧ (∃ b, t 5 = bit b ∧ s y = 2 * t y + bit b) ∧
      t (Nr q') = s (Nr q') + 1 ∧ t 4 = s 4 + 1 ∧
      (∀ r, NS r → r ≠ x → r ≠ y → r ≠ 4 → r ≠ 5 → r ≠ Nr q' → t r = s r) ∧
      (∀ r, 14 ≤ r → r < 20 → t r = s r) :=
  match push_spec x 13 w (ne_lt (Nat.lt_trans hx7 (ltlit 7 13 rfl))) s with
  | ⟨s1, r1, h1x, f1⟩ =>
    match pop_spec y 5 7 hy7 (ltlit 5 7 rfl) hy5 s1 with
    | ⟨s2, r2, ⟨b, hb5, hby⟩, f2⟩ => by
      have n4N : (4 : Nat) ≠ Nr q' := nr_ne (ltlit 4 20 rfl) q'
      have xN : x ≠ Nr q' := nr_ne (Nat.lt_trans hx7 (ltlit 7 20 rfl)) q'
      have yN : y ≠ Nr q' := nr_ne (Nat.lt_trans hy7 (ltlit 7 20 rfl)) q'
      refine ⟨upd (upd s2 (Nr q') (s2 (Nr q') + 1)) 4 (upd s2 (Nr q') (s2 (Nr q') + 1) 4 + 1),
        .seq r1 (.seq r2 (.seq .inc .inc)), ?_, ⟨b, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [upd_ne _ _ _ _ hx4, upd_ne _ _ _ _ xN, f2 x hxy hx5 (Or.inl hx7), h1x]
      · rw [upd_ne _ _ _ _ (nelit 5 4 rfl), upd_ne _ _ _ _ (nr_ne (ltlit 5 20 rfl) q')]
        exact hb5
      · rw [upd_ne _ _ _ _ hy4, upd_ne _ _ _ _ yN,
          ← f1 y (fun e => hxy e.symm) (ne_lt (Nat.lt_trans hy7 (ltlit 7 13 rfl)))]
        exact hby
      · rw [upd_ne _ _ _ _ (fun e => n4N e.symm), upd_eq,
          f2 _ (fun e => yN e.symm) (fun e => nr_ne (ltlit 5 20 rfl) q' e.symm) (out_big _ (Nat.le_add_right 20 _)),
          f1 _ (fun e => xN e.symm) (fun e => nr_ne (ltlit 13 20 rfl) q' e.symm)]
      · rw [upd_eq, upd_ne _ _ _ _ n4N, f2 4 (fun e => hy4 e.symm) (nelit 4 5 rfl) (Or.inl (ltlit 4 7 rfl)),
          f1 4 (fun e => hx4 e.symm) (nelit 4 13 rfl)]
      · intro r hr rx ry r4 r5 rN
        rw [upd_ne _ _ _ _ r4, upd_ne _ _ _ _ rN, f2 r ry r5 (ns_out hr),
          f1 r rx (ns_ne hr (lelit 7 13 rfl) (ltlit 13 20 rfl))]
      · intro r h1 h2
        have rN : r ≠ Nr q' := nr_ne h2 q'
        have r4 : r ≠ 4 := ne_gt (Nat.lt_of_lt_of_le (ltlit 4 14 rfl) h1)
        rw [upd_ne _ _ _ _ r4, upd_ne _ _ _ _ rN,
          f2 r (ne_gt (Nat.lt_of_lt_of_le (Nat.lt_trans hy7 (ltlit 7 14 rfl)) h1))
            (ne_gt (Nat.lt_of_lt_of_le (ltlit 5 14 rfl) h1)) (Or.inr (Nat.le_trans (lelit (7 + 6) 14 rfl) h1)),
          f1 r (ne_gt (Nat.lt_of_lt_of_le (Nat.lt_trans hx7 (ltlit 7 14 rfl)) h1))
            (ne_gt (Nat.lt_of_lt_of_le (ltlit 13 14 rfl) h1))]

def body (q' : Nat) (w d : Bool) : Prog :=
  .seq (push (xd d) 13 w) (.seq (pop (yd d) 5 7) (.seq (.inc (Nr q')) (.inc 4)))

/-- the effect of a fired rule (q', w, d) -/
def Fired (q' : Nat) (w d : Bool) (s t : Store) : Prop :=
  t (xd d) = 2 * s (xd d) + bit w ∧ (∃ b, t 5 = bit b ∧ s (yd d) = 2 * t (yd d) + bit b) ∧
  t (Nr q') = s (Nr q') + 1 ∧ t 4 = s 4 + 1 ∧
  ∀ r, NS r → r ≠ 0 → r ≠ 1 → r ≠ 4 → r ≠ 5 → r ≠ Nr q' → t r = s r

theorem body_spec (q' : Nat) (w d : Bool) (s : Store) :
    ∃ t, Run (body q' w d) s t ∧ Fired q' w d s t ∧ ∀ r, 14 ≤ r → r < 20 → t r = s r := by
  cases d with
  | true =>
    match body_gen 0 1 q' (ltlit 0 7 rfl) (ltlit 1 7 rfl) (nelit 0 1 rfl) (nelit 0 5 rfl) (nelit 1 5 rfl)
        (nelit 0 4 rfl) (nelit 1 4 rfl) w s with
    | ⟨t, r, a, b, c, e, f, g⟩ => exact ⟨t, r, ⟨a, b, c, e, fun r' hr r0 r1 => f r' hr r0 r1⟩, g⟩
  | false =>
    match body_gen 1 0 q' (ltlit 1 7 rfl) (ltlit 0 7 rfl) (nelit 1 0 rfl) (nelit 1 5 rfl) (nelit 0 5 rfl)
        (nelit 1 4 rfl) (nelit 0 4 rfl) w s with
    | ⟨t, r, a, b, c, e, f, g⟩ => exact ⟨t, r, ⟨a, b, c, e, fun r' hr r0 r1 => f r' hr r1 r0⟩, g⟩

/-! ## stores agreeing outside the scratch area -/

def Agree (s t : Store) : Prop := ∀ r, NS r → t r = s r

theorem agree_trans {s t u : Store} (h1 : Agree s t) (h2 : Agree t u) : Agree s u :=
  fun r hr => (h2 r hr).trans (h1 r hr)

theorem agree_off (t0 : Nat) (h0 : 7 ≤ t0) (h1 : t0 + 1 < 20) {s s' : Store}
    (f : ∀ q, q ≠ t0 → q ≠ t0 + 1 → s' q = s q) : Agree s s' :=
  fun r hr => f r (ns_ne hr h0 (Nat.lt_trans (Nat.lt_succ_self t0) h1)) (ns_ne hr (Nat.le_trans h0 (Nat.le_succ t0)) h1)

theorem xd_lt (d : Bool) : xd d < 7 := by
  cases d with
  | true => exact ltlit 0 7 rfl
  | false => exact ltlit 1 7 rfl

theorem yd_lt (d : Bool) : yd d < 7 := by
  cases d with
  | true => exact ltlit 1 7 rfl
  | false => exact ltlit 0 7 rfl

theorem fired_pre {q' : Nat} {w d : Bool} {s s' t : Store} (ag : Agree s s') (F : Fired q' w d s' t) :
    Fired q' w d s t :=
  match F with
  | ⟨a, ⟨b, hb, hy⟩, n, g, f⟩ =>
    ⟨by rw [a, ag _ (Or.inl (xd_lt d))], ⟨b, hb, by rw [← ag _ (Or.inl (yd_lt d))]; exact hy⟩,
     by rw [n, ag _ (nr_NS q')], by rw [g, ag 4 (Or.inl (ltlit 4 7 rfl))],
     fun r hr r0 r1 r4 r5 rN => (f r hr r0 r1 r4 r5 rN).trans (ag r hr)⟩

theorem fired_post {q' : Nat} {w d : Bool} {s t t' : Store} (F : Fired q' w d s t) (ag : Agree t t') :
    Fired q' w d s t' :=
  match F with
  | ⟨a, ⟨b, hb, hy⟩, n, g, f⟩ =>
    ⟨by rw [ag _ (Or.inl (xd_lt d)), a], ⟨b, by rw [ag 5 (Or.inl (ltlit 5 7 rfl)), hb],
       by rw [ag _ (Or.inl (yd_lt d))]; exact hy⟩,
     by rw [ag _ (nr_NS q'), n], by rw [ag 4 (Or.inl (ltlit 4 7 rfl)), g],
     fun r hr r0 r1 r4 r5 rN => (ag r hr).trans (f r hr r0 r1 r4 r5 rN)⟩

/-- a fired rule keeps the state and head registers -/
theorem keep_fired {q' : Nat} {w d : Bool} {s t : Store} (F : Fired q' w d s t) :
    (∀ k, t (Sr k) = s (Sr k)) ∧ t 2 = s 2 ∧ t 3 = s 3 :=
  ⟨fun k => F.2.2.2.2 (Sr k) (sr_NS k) (fun e => sr_ne (ltlit 0 20 rfl) k e.symm)
      (fun e => sr_ne (ltlit 1 20 rfl) k e.symm) (fun e => sr_ne (ltlit 4 20 rfl) k e.symm)
      (fun e => sr_ne (ltlit 5 20 rfl) k e.symm) (sr_nr k q'),
   F.2.2.2.2 2 (Or.inl (ltlit 2 7 rfl)) (nelit 2 0 rfl) (nelit 2 1 rfl) (nelit 2 4 rfl) (nelit 2 5 rfl)
      (nr_ne (ltlit 2 20 rfl) q'),
   F.2.2.2.2 3 (Or.inl (ltlit 3 7 rfl)) (nelit 3 0 rfl) (nelit 3 1 rfl) (nelit 3 4 rfl) (nelit 3 5 rfl)
      (nr_ne (ltlit 3 20 rfl) q')⟩

/-! ## the guarded rules -/

def entry (M : TM) (q : Nat) (h : Bool) : Prog :=
  match M.δ q h with
  | none => clear 7
  | some (q', w, d) => ifNZ (Sr q) 14 (ifNZ (Hr h) 16 (body q' w d))

theorem entry_none (M : TM) (q : Nat) (h : Bool) (hd : M.δ q h = none) : entry M q h = clear 7 := by
  unfold entry
  rw [hd]

theorem entry_some (M : TM) (q : Nat) (h : Bool) (q' : Nat) (w d : Bool) (hd : M.δ q h = some (q', w, d)) :
    entry M q h = ifNZ (Sr q) 14 (ifNZ (Hr h) 16 (body q' w d)) := by
  unfold entry
  rw [hd]

theorem sr14 (q : Nat) : Sr q ≠ 14 := fun e => sr_ne (ltlit 14 20 rfl) q e.symm
theorem sr15 (q : Nat) : Sr q ≠ 14 + 1 := fun e => sr_ne (ltlit 15 20 rfl) q e.symm
theorem hr16 (h : Bool) : Hr h ≠ 16 := ne_lt (Nat.lt_trans (hr_lt h) (ltlit 7 16 rfl))
theorem hr17 (h : Bool) : Hr h ≠ 16 + 1 := ne_lt (Nat.lt_trans (hr_lt h) (ltlit 7 17 rfl))
theorem hr14 (h : Bool) : Hr h ≠ 14 := ne_lt (Nat.lt_trans (hr_lt h) (ltlit 7 14 rfl))
theorem hr15 (h : Bool) : Hr h ≠ 14 + 1 := ne_lt (Nat.lt_trans (hr_lt h) (ltlit 7 15 rfl))

theorem ag14 {s s' : Store} (f : ∀ q, q ≠ 14 → q ≠ 14 + 1 → s' q = s q) : Agree s s' :=
  agree_off 14 (lelit 7 14 rfl) (ltlit (14 + 1) 20 rfl) f
theorem ag16 {s s' : Store} (f : ∀ q, q ≠ 16 → q ≠ 16 + 1 → s' q = s q) : Agree s s' :=
  agree_off 16 (lelit 7 16 rfl) (ltlit (16 + 1) 20 rfl) f

theorem entry_skip (M : TM) (q : Nat) (h : Bool) (t : Store)
    (hz : M.δ q h = none ∨ t (Sr q) = 0 ∨ t (Hr h) = 0) : ∃ t', Run (entry M q h) t t' ∧ Agree t t' := by
  match hd : M.δ q h with
  | none =>
    rw [entry_none M q h hd]
    match clear_ex 7 t with
    | ⟨t', r, _, f⟩ => exact ⟨t', r, fun r' hr => f r' (ns_ne hr (lelit 7 7 rfl) (ltlit 7 20 rfl))⟩
  | some (q', w, d) =>
    rw [entry_some M q h q' w d hd]
    have hz' : t (Sr q) = 0 ∨ t (Hr h) = 0 := hz.elim (fun e => nomatch hd.symm.trans e) id
    cases hz' with
    | inl hz0 =>
      exact ifNZ_spec (Sr q) 14 _ (sr14 q) (sr15 q) t (Agree t) (fun hnz => absurd hz0 hnz)
        (fun _ _ f0 => ag14 f0)
    | inr hz0 =>
      exact ifNZ_spec (Sr q) 14 _ (sr14 q) (sr15 q) t (Agree t)
        (fun _ s0 h0 f0 _ =>
          match ifNZ_spec (Hr h) 16 (body q' w d) (hr16 h) (hr17 h) s0 (fun s1 => s1 14 = 0 ∧ Agree t s1)
            (fun hnz => absurd ((f0 (Hr h) (hr14 h) (hr15 h)).trans hz0) hnz)
            (fun _ _ f1 => ⟨(f1 14 (nelit 14 16 rfl) (nelit 14 17 rfl)).trans h0, agree_trans (ag14 f0) (ag16 f1)⟩) with
          | ⟨s1, r1, h14, ag⟩ => ⟨s1, r1, h14, ag⟩)
        (fun _ _ f0 => ag14 f0)

theorem entry_fire (M : TM) (q : Nat) (h : Bool) (q' : Nat) (w d : Bool) (hd : M.δ q h = some (q', w, d))
    (t : Store) (hs : t (Sr q) ≠ 0) (hh : t (Hr h) ≠ 0) : ∃ t', Run (entry M q h) t t' ∧ Fired q' w d t t' := by
  rw [entry_some M q h q' w d hd]
  exact ifNZ_spec (Sr q) 14 _ (sr14 q) (sr15 q) t (Fired q' w d t)
    (fun _ s0 h0 f0 _ =>
      match ifNZ_spec (Hr h) 16 (body q' w d) (hr16 h) (hr17 h) s0 (fun s1 => s1 14 = 0 ∧ Fired q' w d t s1)
        (fun _ s0' h0' f0' _ => match body_spec q' w d s0' with
          | ⟨s1, r1, F, rg⟩ => ⟨s1, r1, (rg 16 (lelit 14 16 rfl) (ltlit 16 20 rfl)).trans h0',
              (rg 14 (lelit 14 14 rfl) (ltlit 14 20 rfl)).trans ((f0' 14 (nelit 14 16 rfl) (nelit 14 17 rfl)).trans h0),
              fired_pre (agree_trans (ag14 f0) (ag16 f0')) F⟩)
        (fun _ hz _ => absurd ((f0 (Hr h) (hr14 h) (hr15 h)).symm.trans hz) hh) with
      | ⟨s1, r1, h14, F⟩ => ⟨s1, r1, h14, F⟩)
    (fun _ hz _ => absurd hz hs)

/-! ## the dispatch over all rules -/

/-- the outcome of the dispatch for the current configuration -/
def Res (M : TM) (c : Cfg) (s t : Store) : Prop :=
  match M.δ c.q c.h with
  | none => Agree s t
  | some (q', w, d) => Fired q' w d s t

theorem res_none {M : TM} {c : Cfg} {s t : Store} (hd : M.δ c.q c.h = none) (h : Agree s t) : Res M c s t := by
  unfold Res
  rw [hd]
  exact h

theorem res_some {M : TM} {c : Cfg} {s t : Store} {q' : Nat} {w d : Bool} (hd : M.δ c.q c.h = some (q', w, d))
    (h : Fired q' w d s t) : Res M c s t := by
  unfold Res
  rw [hd]
  exact h

theorem none_res {M : TM} {c : Cfg} {s t : Store} (hd : M.δ c.q c.h = none) (h : Res M c s t) : Agree s t := by
  unfold Res at h
  rw [hd] at h
  exact h

theorem some_res {M : TM} {c : Cfg} {s t : Store} {q' : Nat} {w d : Bool} (hd : M.δ c.q c.h = some (q', w, d))
    (h : Res M c s t) : Fired q' w d s t := by
  unfold Res at h
  rw [hd] at h
  exact h

theorem res_post {M : TM} {c : Cfg} {s t t' : Store} (h : Res M c s t) (ag : Agree t t') : Res M c s t' :=
  match hd : M.δ c.q c.h with
  | none => res_none hd (agree_trans (none_res hd h) ag)
  | some (_, _, _) => res_some hd (fired_post (some_res hd h) ag)

theorem keep_res {M : TM} {c : Cfg} {s t : Store} (h : Res M c s t) :
    (∀ k, t (Sr k) = s (Sr k)) ∧ t 2 = s 2 ∧ t 3 = s 3 :=
  match hd : M.δ c.q c.h with
  | none => have A := none_res hd h
    ⟨fun k => A _ (sr_NS k), A 2 (Or.inl (ltlit 2 7 rfl)), A 3 (Or.inl (ltlit 3 7 rfl))⟩
  | some (_, _, _) => keep_fired (some_res hd h)

theorem pair_skip (M : TM) (n : Nat) (t : Store) (hz : ∀ h, M.δ n h = none ∨ t (Sr n) = 0 ∨ t (Hr h) = 0) :
    ∃ t', Run (.seq (entry M n false) (entry M n true)) t t' ∧ Agree t t' :=
  match entry_skip M n false t (hz false) with
  | ⟨t1, r1, a1⟩ =>
    match entry_skip M n true t1 ((hz true).elim Or.inl (fun h => Or.inr (h.elim
        (fun e => Or.inl ((a1 _ (sr_NS n)).trans e)) (fun e => Or.inr ((a1 _ (Or.inl (hr_lt true))).trans e))))) with
    | ⟨t2, r2, a2⟩ => ⟨t2, .seq r1 r2, agree_trans a1 a2⟩

theorem pair_fire (M : TM) (n : Nat) (ch : Bool) (q' : Nat) (w d : Bool) (hd : M.δ n ch = some (q', w, d))
    (t : Store) (hs : t (Sr n) ≠ 0) (hh : t (Hr ch) ≠ 0) (hoff : t (Hr (!ch)) = 0) :
    ∃ t', Run (.seq (entry M n false) (entry M n true)) t t' ∧ Fired q' w d t t' := by
  cases ch with
  | false =>
    match entry_fire M n false q' w d hd t hs hh with
    | ⟨t1, r1, F⟩ =>
      match entry_skip M n true t1 (Or.inr (Or.inr ((keep_fired F).2.1.trans hoff))) with
      | ⟨t2, r2, a2⟩ => exact ⟨t2, .seq r1 r2, fired_post F a2⟩
  | true =>
    match entry_skip M n false t (Or.inr (Or.inr hoff)) with
    | ⟨t1, r1, a1⟩ =>
      match entry_fire M n true q' w d hd t1 (fun e => hs ((a1 _ (sr_NS n)).symm.trans e))
          (fun e => hh ((a1 _ (Or.inl (hr_lt true))).symm.trans e)) with
      | ⟨t2, r2, F⟩ => exact ⟨t2, .seq r1 r2, fired_pre a1 F⟩

def disp (M : TM) : Nat → Prog
  | 0 => clear 7
  | n + 1 => .seq (disp M n) (.seq (entry M n false) (entry M n true))

theorem bool_cases : (a b : Bool) → a = b ∨ a ≠ b
  | true, true => Or.inl rfl
  | true, false => Or.inr (fun e => Bool.noConfusion e)
  | false, true => Or.inr (fun e => Bool.noConfusion e)
  | false, false => Or.inl rfl

theorem not_ne : (b : Bool) → (!b) ≠ b
  | true => fun e => Bool.noConfusion e
  | false => fun e => Bool.noConfusion e

theorem le_cases {n m : Nat} (h : n ≤ m) : n = m ∨ n < m := by
  induction h with
  | refl => exact Or.inl rfl
  | step h _ => exact Or.inr (Nat.lt_succ_of_le h)

theorem disp_spec (M : TM) (c : Cfg) (s : Store) (e : Enc M c s) : (n : Nat) →
    ∃ t, Run (disp M n) s t ∧ (n ≤ c.q → Agree s t) ∧ (c.q < n → Res M c s t)
  | 0 => match clear_ex 7 s with
    | ⟨t, r, _, f⟩ => ⟨t, r, fun _ r' hr => f r' (ns_ne hr (lelit 7 7 rfl) (ltlit 7 20 rfl)),
        fun h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => match disp_spec M c s e n with
    | ⟨t, r, hA, hR⟩ => (Nat.lt_or_ge c.q n).elim
      (fun hlt =>
        have R := hR hlt
        match pair_skip M n t (fun _ => Or.inr (Or.inl (((keep_res R).1 n).trans (e.so n (ne_gt hlt))))) with
        | ⟨t2, r2, a2⟩ => ⟨t2, .seq r r2,
            fun hle => absurd (Nat.lt_of_lt_of_le (Nat.lt_trans hlt (Nat.lt_succ_self n)) hle) (Nat.lt_irrefl _),
            fun _ => res_post R a2⟩)
      (fun hge =>
        have A := hA hge
        (le_cases hge).elim
          (fun heq => by
            refine match hd : M.δ c.q c.h with
              | none => ?_
              | some (q', w, d) => ?_
            · match pair_skip M n t (fun h => (bool_cases h c.h).elim
                  (fun eh => Or.inl (by rw [heq, eh]; exact hd))
                  (fun ne => Or.inr (Or.inr ((A (Hr h) (Or.inl (hr_lt h))).trans (hr_off s c.h h e.h1 e.h0 ne))))) with
              | ⟨t2, r2, a2⟩ =>
                exact ⟨t2, .seq r r2, fun hle => absurd (heq ▸ hle) (Nat.not_succ_le_self c.q),
                  fun _ => res_none hd (agree_trans A a2)⟩
            · have hd' : M.δ n c.h = some (q', w, d) := by rw [heq]; exact hd
              have hs : t (Sr n) ≠ 0 := by
                rw [heq, A _ (sr_NS c.q), e.sq]
                exact fun e => Nat.noConfusion e
              match pair_fire M n c.h q' w d hd' t hs
                  (fun z => hr_on s c.h e.h1 e.h0 ((A (Hr c.h) (Or.inl (hr_lt c.h))).symm.trans z))
                  ((A (Hr (!c.h)) (Or.inl (hr_lt _))).trans (hr_off s c.h (!c.h) e.h1 e.h0 (not_ne c.h))) with
              | ⟨t2, r2, F⟩ =>
                exact ⟨t2, .seq r r2, fun hle => absurd (heq ▸ hle) (Nat.not_succ_le_self c.q),
                  fun _ => res_some hd (fired_pre A F)⟩)
          (fun hlt =>
            match pair_skip M n t (fun _ => Or.inr (Or.inl ((A _ (sr_NS n)).trans (e.so n (ne_lt hlt))))) with
            | ⟨t2, r2, a2⟩ => ⟨t2, .seq r r2, fun _ => agree_trans A a2,
                fun h => absurd hlt (Nat.not_lt_of_le (Nat.le_of_lt_succ h))⟩))

/-! ## moving the next state and head into place -/

def tailS : Nat → Prog
  | 0 => clear 7
  | n + 1 => .seq (tailS n) (mv (Sr n) (Nr n))

theorem tailS_spec : (n : Nat) → (s : Store) → ∃ t, Run (tailS n) s t ∧
    (∀ k, k < n → t (Sr k) = s (Nr k) ∧ t (Nr k) = 0) ∧
    (∀ r, r ≠ 7 → (∀ k, k < n → r ≠ Sr k ∧ r ≠ Nr k) → t r = s r)
  | 0, s => match clear_ex 7 s with
    | ⟨t, r, _, f⟩ => ⟨t, r, fun _ h => absurd h (Nat.not_lt_zero _), fun r' h7 _ => f r' h7⟩
  | n + 1, s => match tailS_spec n s with
    | ⟨t, r, hv, hf⟩ => match mv_spec (Sr n) (Nr n) (sr_nr n n) t with
      | ⟨t', r', h1, h2, f'⟩ =>
        have n7 : Nr n ≠ 7 := fun e => nr_ne (ltlit 7 20 rfl) n e.symm
        ⟨t', .seq r r', fun k hk => (le_cases (Nat.le_of_lt_succ hk)).elim
          (fun e => by
            subst e
            exact ⟨h1.trans (hf _ n7 (fun j hj => ⟨fun e => sr_nr j k e.symm, fun e => ne_gt hj (nr_inj e)⟩)), h2⟩)
          (fun hlt =>
            have kn : k ≠ n := ne_lt hlt
            ⟨(f' _ (fun e => kn (sr_inj e)) (sr_nr k n)).trans (hv k hlt).1,
             (f' _ (fun e => sr_nr n k e.symm) (fun e => kn (nr_inj e))).trans (hv k hlt).2⟩),
         fun r0 h7 hn => (f' r0 (hn n (Nat.lt_succ_self n)).1 (hn n (Nat.lt_succ_self n)).2).trans
           (hf r0 h7 (fun k hk => hn k (Nat.lt_trans hk (Nat.lt_succ_self n))))⟩

def tail (M : TM) : Prog :=
  .seq (tailS M.nq) (.seq (mv 2 5) (.seq (clear 3) (.seq (.inc 3) (ifNZ 2 16 (.dec 3)))))

theorem bit_pos : (b : Bool) → bit b ≠ 0 → bit (!b) = 0
  | true, _ => rfl
  | false, h => absurd rfl h

theorem bit_zero : (b : Bool) → bit b = 0 → bit (!b) = 1
  | true, h => Nat.noConfusion h
  | false, _ => rfl

theorem tail_spec (M : TM) (s0 : Store) (q' : Nat) (b : Bool) (hq : q' < M.nq) (hN1 : s0 (Nr q') = 1)
    (hN0 : ∀ k, k ≠ q' → s0 (Nr k) = 0) (hS0 : ∀ k, M.nq ≤ k → s0 (Sr k) = 0) (h5 : s0 5 = bit b) :
    ∃ s2, Run (tail M) s0 s2 ∧ Enc M ⟨q', s0 0, b, s0 1⟩ s2 ∧ s2 4 = s0 4 ∧ s2 14 = s0 14 :=
  match tailS_spec M.nq s0 with
  | ⟨t1, r1, hv, hf⟩ => match mv_spec 2 5 (nelit 2 5 rfl) t1 with
    | ⟨t2, r2, h22, _, f2⟩ => match clear_ex 3 t2 with
      | ⟨t3, r3, h33, f3⟩ =>
        have v2 : upd t3 3 (t3 3 + 1) 2 = bit b := by
          rw [upd_ne _ _ _ _ (nelit 2 3 rfl), f3 2 (nelit 2 3 rfl), h22,
            hf 5 (nelit 5 7 rfl) (fun k _ => ⟨sr_ne (ltlit 5 20 rfl) k, nr_ne (ltlit 5 20 rfl) k⟩), h5]
        have v3 : upd t3 3 (t3 3 + 1) 3 = 1 := by rw [upd_eq, h33]
        match ifNZ_spec 2 16 (.dec 3) (nelit 2 16 rfl) (nelit 2 17 rfl) (upd t3 3 (t3 3 + 1))
            (fun u => u 3 = bit (!b) ∧ ∀ q, q ≠ 3 → q ≠ 16 → q ≠ 16 + 1 → u q = upd t3 3 (t3 3 + 1) q)
            (fun hnz s0' h0 f0 _ => ⟨upd s0' 3 (s0' 3 - 1), .dec,
              by rw [upd_ne _ _ _ _ (nelit 16 3 rfl)]; exact h0,
              by rw [upd_eq, f0 3 (nelit 3 16 rfl) (nelit 3 17 rfl), v3, bit_pos b (fun z => hnz (v2.trans z))],
              fun q q3 q16 q17 => by rw [upd_ne _ _ _ _ q3, f0 q q16 q17]⟩)
            (fun s0' hz f0 => ⟨by rw [f0 3 (nelit 3 16 rfl) (nelit 3 17 rfl), v3, bit_zero b (v2.symm.trans hz)],
              fun q _ q16 q17 => f0 q q16 q17⟩) with
        | ⟨u, ru, hu3, fu⟩ => by
          have fr' : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 16 → r ≠ 17 → u r = t1 r := fun r r2 r3 r5 r16 r17 => by
            rw [fu r r3 r16 r17, upd_ne _ _ _ _ r3, f3 r r3, f2 r r2 r5]
          have big : ∀ k, (Sr k ≠ 2 ∧ Sr k ≠ 3 ∧ Sr k ≠ 5 ∧ Sr k ≠ 16 ∧ Sr k ≠ 17) ∧
              (Nr k ≠ 2 ∧ Nr k ≠ 3 ∧ Nr k ≠ 5 ∧ Nr k ≠ 16 ∧ Nr k ≠ 17) := fun k =>
            ⟨⟨fun e => sr_ne (ltlit 2 20 rfl) k e.symm, fun e => sr_ne (ltlit 3 20 rfl) k e.symm,
              fun e => sr_ne (ltlit 5 20 rfl) k e.symm, fun e => sr_ne (ltlit 16 20 rfl) k e.symm,
              fun e => sr_ne (ltlit 17 20 rfl) k e.symm⟩,
             ⟨fun e => nr_ne (ltlit 2 20 rfl) k e.symm, fun e => nr_ne (ltlit 3 20 rfl) k e.symm,
              fun e => nr_ne (ltlit 5 20 rfl) k e.symm, fun e => nr_ne (ltlit 16 20 rfl) k e.symm,
              fun e => nr_ne (ltlit 17 20 rfl) k e.symm⟩⟩
          have uS : ∀ k, u (Sr k) = t1 (Sr k) := fun k =>
            fr' _ (big k).1.1 (big k).1.2.1 (big k).1.2.2.1 (big k).1.2.2.2.1 (big k).1.2.2.2.2
          have uN : ∀ k, u (Nr k) = t1 (Nr k) := fun k =>
            fr' _ (big k).2.1 (big k).2.2.1 (big k).2.2.2.1 (big k).2.2.2.2.1 (big k).2.2.2.2.2
          have low : ∀ r, r < 20 → r ≠ 7 → r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 16 → r ≠ 17 → u r = s0 r :=
            fun r h20 r7 r2 r3 r5 r16 r17 => (fr' r r2 r3 r5 r16 r17).trans
              (hf r r7 (fun k _ => ⟨sr_ne h20 k, nr_ne h20 k⟩))
          refine ⟨u, .seq r1 (.seq r2 (.seq r3 (.seq .inc ru))), ⟨hq, ?_, ?_, ?_, hu3, ?_, ?_, ?_⟩, ?_, ?_⟩
          · exact low 0 (ltlit 0 20 rfl) (nelit 0 7 rfl) (nelit 0 2 rfl) (nelit 0 3 rfl) (nelit 0 5 rfl)
              (nelit 0 16 rfl) (nelit 0 17 rfl)
          · exact low 1 (ltlit 1 20 rfl) (nelit 1 7 rfl) (nelit 1 2 rfl) (nelit 1 3 rfl) (nelit 1 5 rfl)
              (nelit 1 16 rfl) (nelit 1 17 rfl)
          · rw [fu 2 (nelit 2 3 rfl) (nelit 2 16 rfl) (nelit 2 17 rfl)]
            exact v2
          · show u (Sr q') = 1
            rw [uS, (hv q' hq).1, hN1]
          · intro k hk
            rw [uS]
            exact (Nat.lt_or_ge k M.nq).elim (fun hlt => (hv k hlt).1.trans (hN0 k hk))
              (fun hge => (hf _ (fun e => sr_ne (ltlit 7 20 rfl) k e.symm)
                (fun j hj => ⟨fun e => ne_gt (Nat.lt_of_lt_of_le hj hge) (sr_inj e), sr_nr k j⟩)).trans (hS0 k hge))
          · intro k
            rw [uN]
            exact (Nat.lt_or_ge k M.nq).elim (fun hlt => (hv k hlt).2)
              (fun hge => (hf _ (fun e => nr_ne (ltlit 7 20 rfl) k e.symm)
                (fun j _ => ⟨fun e => sr_nr j k e.symm, fun e => ne_gt (Nat.lt_of_lt_of_le ‹j < M.nq› hge) (nr_inj e)⟩)).trans
                (hN0 k (fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (e ▸ hq) hge))))
          · exact low 4 (ltlit 4 20 rfl) (nelit 4 7 rfl) (nelit 4 2 rfl) (nelit 4 3 rfl) (nelit 4 5 rfl)
              (nelit 4 16 rfl) (nelit 4 17 rfl)
          · exact low 14 (ltlit 14 20 rfl) (nelit 14 7 rfl) (nelit 14 2 rfl) (nelit 14 3 rfl) (nelit 14 5 rfl)
              (nelit 14 16 rfl) (nelit 14 17 rfl)

/-! ## one step and the run -/

def step (M : TM) : Prog := .seq (clear 4) (.seq (disp M M.nq) (ifNZ 4 14 (tail M)))

theorem enc_frame {M : TM} {c : Cfg} {s t : Store} (e : Enc M c s) (f : ∀ r, NS r → r ≠ 4 → r ≠ 5 → t r = s r) :
    Enc M c t :=
  ⟨e.lq,
   (f 0 (Or.inl (ltlit 0 7 rfl)) (nelit 0 4 rfl) (nelit 0 5 rfl)).trans e.eL,
   (f 1 (Or.inl (ltlit 1 7 rfl)) (nelit 1 4 rfl) (nelit 1 5 rfl)).trans e.eR,
   (f 2 (Or.inl (ltlit 2 7 rfl)) (nelit 2 4 rfl) (nelit 2 5 rfl)).trans e.h1,
   (f 3 (Or.inl (ltlit 3 7 rfl)) (nelit 3 4 rfl) (nelit 3 5 rfl)).trans e.h0,
   (f _ (sr_NS _) (fun z => sr_ne (ltlit 4 20 rfl) _ z.symm) (fun z => sr_ne (ltlit 5 20 rfl) _ z.symm)).trans e.sq,
   fun q hq => (f _ (sr_NS q) (fun z => sr_ne (ltlit 4 20 rfl) _ z.symm) (fun z => sr_ne (ltlit 5 20 rfl) _ z.symm)).trans (e.so q hq),
   fun q => (f _ (nr_NS q) (fun z => nr_ne (ltlit 4 20 rfl) _ z.symm) (fun z => nr_ne (ltlit 5 20 rfl) _ z.symm)).trans (e.n0 q)⟩

/-- a halted machine: the step program leaves the encoding and lowers the flag -/
theorem step_halt (M : TM) (c : Cfg) (s : Store) (e : Enc M c s) (hd : M.δ c.q c.h = none) :
    ∃ s', Run (step M) s s' ∧ Enc M c s' ∧ s' 4 = 0 :=
  match clear_ex 4 s with
  | ⟨s1, r1, h14, f1⟩ =>
    have e1 : Enc M c s1 := enc_frame e (fun r _ r4 _ => f1 r r4)
    match disp_spec M c s1 e1 M.nq with
    | ⟨t, rt, _, hR⟩ =>
      have A := none_res hd (hR e1.lq)
      have t4 : t 4 = 0 := (A 4 (Or.inl (ltlit 4 7 rfl))).trans h14
      match ifNZ_spec 4 14 (tail M) (nelit 4 14 rfl) (nelit 4 15 rfl) t (fun u => Agree t u)
          (fun hnz => absurd t4 hnz) (fun _ _ f => ag14 f) with
      | ⟨u, ru, au⟩ => ⟨u, .seq r1 (.seq rt ru),
          enc_frame e1 (fun r hr _ _ => (au r hr).trans (A r hr)),
          (au 4 (Or.inl (ltlit 4 7 rfl))).trans t4⟩

theorem cond_x (t : Store) (d : Bool) : t (xd d) = cond d (t 0) (t 1) := by
  cases d with
  | true => rfl
  | false => rfl

/-- the tape relation of a fired rule is a machine step -/
theorem step_of {M : TM} {c : Cfg} {q' : Nat} {w d : Bool} (hd : M.δ c.q c.h = some (q', w, d))
    (s1 t : Store) (b : Bool) (eL : s1 0 = c.L) (eR : s1 1 = c.R)
    (hx : t (xd d) = 2 * s1 (xd d) + bit w) (hy : s1 (yd d) = 2 * t (yd d) + bit b) :
    Step M c ⟨q', t 0, b, t 1⟩ := by
  cases d with
  | true =>
    have hx' : t 0 = 2 * c.L + bit w := by rw [← eL]; exact hx
    have hy' : c.R = 2 * t 1 + bit b := by rw [← eR]; exact hy
    rw [hx']
    exact Step.right hd hy'
  | false =>
    have hx' : t 1 = 2 * c.R + bit w := by rw [← eR]; exact hx
    have hy' : c.L = 2 * t 0 + bit b := by rw [← eL]; exact hy
    rw [hx']
    exact Step.left hd hy'

/-- a rule fires: the step program simulates the machine step -/
theorem step_fire (M : TM) (wf : WF M) (c : Cfg) (s : Store) (e : Enc M c s) (q' : Nat) (w d : Bool)
    (hd : M.δ c.q c.h = some (q', w, d)) :
    ∃ c', Step M c c' ∧ ∃ s', Run (step M) s s' ∧ Enc M c' s' ∧ s' 4 ≠ 0 :=
  match clear_ex 4 s with
  | ⟨s1, r1, h14, f1⟩ =>
    have e1 : Enc M c s1 := enc_frame e (fun r _ r4 _ => f1 r r4)
    match disp_spec M c s1 e1 M.nq with
    | ⟨t, rt, _, hR⟩ =>
      have F := some_res hd (hR e1.lq)
      match F with
      | ⟨hx, ⟨b, hb5, hy⟩, hn, h4, fF⟩ =>
        have t4 : t 4 ≠ 0 := fun z => Nat.noConfusion (h4.symm.trans z)
        have kp := keep_fired F
        match ifNZ_spec 4 14 (tail M) (nelit 4 14 rfl) (nelit 4 15 rfl) t
            (fun u => Enc M ⟨q', t 0, b, t 1⟩ u ∧ u 4 ≠ 0)
            (fun _ s0 h0 f0 _ =>
              have ag : Agree t s0 := ag14 f0
              match tail_spec M s0 q' b (wf _ _ _ _ _ hd)
                  (by rw [ag _ (nr_NS q'), hn, e1.n0 q'])
                  (fun k hk => by
                    rw [ag _ (nr_NS k), fF _ (nr_NS k) (fun z => nr_ne (ltlit 0 20 rfl) k z.symm)
                      (fun z => nr_ne (ltlit 1 20 rfl) k z.symm) (fun z => nr_ne (ltlit 4 20 rfl) k z.symm)
                      (fun z => nr_ne (ltlit 5 20 rfl) k z.symm) (fun z => hk (nr_inj z)), e1.n0 k])
                  (fun k hk => by
                    rw [ag _ (sr_NS k), kp.1 k]
                    exact e1.so k (fun z => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (z ▸ e1.lq) hk)))
                  (by rw [ag 5 (Or.inl (ltlit 5 7 rfl)), hb5]) with
              | ⟨s2, r2, E, h24, h214⟩ => by
                rw [ag 0 (Or.inl (ltlit 0 7 rfl)), ag 1 (Or.inl (ltlit 1 7 rfl))] at E
                exact ⟨s2, r2, h214.trans h0, E, by rw [h24, ag 4 (Or.inl (ltlit 4 7 rfl))]; exact t4⟩)
            (fun _ hz _ => absurd hz t4) with
        | ⟨u, ru, E, hu4⟩ => ⟨⟨q', t 0, b, t 1⟩, step_of hd s1 t b e1.eL e1.eR hx hy, u, .seq r1 (.seq rt ru), E, hu4⟩

theorem step_det {M : TM} {c c1 c2 : Cfg} (h1 : Step M c c1) (h2 : Step M c c2) : c1 = c2 := by
  cases h1 with
  | @right q1 w1 b1 R1 hd1 hr1 => cases h2 with
    | @right q2 w2 b2 R2 hd2 hr2 =>
      have e := Option.some.inj (hd1.symm.trans hd2)
      have eq : q1 = q2 := congrArg Prod.fst e
      have ew : w1 = w2 := congrArg (fun p => p.2.1) e
      have hh := half_det R1 R2 b1 b2 (hr1.symm.trans hr2)
      rw [eq, ew, hh.1, hh.2]
    | @left q2 w2 b2 L2 hd2 _ =>
      exact Bool.noConfusion (congrArg (fun p => p.2.2) (Option.some.inj (hd1.symm.trans hd2)))
  | @left q1 w1 b1 L1 hd1 hl1 => cases h2 with
    | @right q2 w2 b2 R2 hd2 _ =>
      exact Bool.noConfusion (congrArg (fun p => p.2.2) (Option.some.inj (hd1.symm.trans hd2)))
    | @left q2 w2 b2 L2 hd2 hl2 =>
      have e := Option.some.inj (hd1.symm.trans hd2)
      have eq : q1 = q2 := congrArg Prod.fst e
      have ew : w1 = w2 := congrArg (fun p => p.2.1) e
      have hh := half_det L1 L2 b1 b2 (hl1.symm.trans hl2)
      rw [eq, ew, hh.1, hh.2]

theorem step_rule {M : TM} {a b : Cfg} (h : Step M a b) : ∃ q' w d, M.δ a.q a.h = some (q', w, d) := by
  cases h with
  | right hd _ => exact ⟨_, _, _, hd⟩
  | left hd _ => exact ⟨_, _, _, hd⟩

/-- a halting run of the machine is simulated by `while flag (step)` -/
theorem run_sim (M : TM) (wf : WF M) {c c' : Cfg} (hr : Reach M c c') (hh : Halted M c') :
    ∀ s, Enc M c s → s 4 ≠ 0 → ∃ s', Run (.loop 4 (step M)) s s' ∧ Enc M c' s' := by
  induction hr with
  | refl c =>
    intro s e h4
    match step_halt M c s e hh with
    | ⟨s1, r1, e1, z⟩ => exact ⟨s1, .loopS h4 r1 (.loopZ z), e1⟩
  | @step a b _ hab _ ih =>
    intro s e h4
    match step_rule hab with
    | ⟨q', w, d, hd⟩ =>
      match step_fire M wf a s e q' w d hd with
      | ⟨c'', hs, s1, r1, e1, h41⟩ =>
        have eb : c'' = b := step_det hs hab
        rw [eb] at e1
        match ih hh s1 e1 h41 with
        | ⟨s', r', e'⟩ => exact ⟨s', .loopS h4 r1 r', e'⟩

/-- the simulating register program -/
def prog (M : TM) : Prog := .seq (.inc 4) (.loop 4 (step M))

/-- Turing machines → register machines: every halting run of a (well-formed) Turing machine is
  simulated by the register program, from any store encoding the start configuration to a store
  encoding the halting configuration -/
theorem tm_to_register (M : TM) (wf : WF M) {c c' : Cfg} (hr : Reach M c c') (hh : Halted M c')
    (s : Store) (e : Enc M c s) : ∃ s', Run (prog M) s s' ∧ Enc M c' s' :=
  match run_sim M wf hr hh (upd s 4 (s 4 + 1)) (enc_frame e (fun r _ r4 _ => upd_ne s 4 _ r r4))
      (by rw [upd_eq]; exact fun z => Nat.noConfusion z) with
  | ⟨s', r', e'⟩ => ⟨s', .seq .inc r', e'⟩

end TMS

end Found

#print axioms Found.TMS.half_det
#print axioms Found.TMS.sr_inj
#print axioms Found.TMS.nr_inj
#print axioms Found.TMS.sr_nr
#print axioms Found.TMS.hr_on
#print axioms Found.TMS.hr_off
#print axioms Found.TMS.body_gen
#print axioms Found.TMS.body_spec
#print axioms Found.TMS.fired_pre
#print axioms Found.TMS.fired_post
#print axioms Found.TMS.keep_fired
#print axioms Found.TMS.entry_skip
#print axioms Found.TMS.entry_fire
#print axioms Found.TMS.res_post
#print axioms Found.TMS.keep_res
#print axioms Found.TMS.pair_skip
#print axioms Found.TMS.pair_fire
#print axioms Found.TMS.le_cases
#print axioms Found.TMS.disp_spec
#print axioms Found.TMS.tailS_spec
#print axioms Found.TMS.tail_spec
#print axioms Found.TMS.enc_frame
#print axioms Found.TMS.step_halt
#print axioms Found.TMS.step_of
#print axioms Found.TMS.step_fire
#print axioms Found.TMS.step_det
#print axioms Found.TMS.step_rule
#print axioms Found.TMS.run_sim
#print axioms Found.TMS.tm_to_register
#print axioms Found.TMS.lelit
#print axioms Found.TMS.ne_lt
#print axioms Found.TMS.ne_gt
#print axioms Found.TMS.two_inj
#print axioms Found.TMS.odd_ne
#print axioms Found.TMS.sr_ne
#print axioms Found.TMS.nr_ne
#print axioms Found.TMS.sr_NS
#print axioms Found.TMS.nr_NS
#print axioms Found.TMS.ns_ne
#print axioms Found.TMS.ns_out
#print axioms Found.TMS.out_big
#print axioms Found.TMS.hr_lt
#print axioms Found.TMS.agree_trans
#print axioms Found.TMS.agree_off
#print axioms Found.TMS.xd_lt
#print axioms Found.TMS.yd_lt
#print axioms Found.TMS.entry_none
#print axioms Found.TMS.entry_some
#print axioms Found.TMS.sr14
#print axioms Found.TMS.sr15
#print axioms Found.TMS.hr16
#print axioms Found.TMS.hr17
#print axioms Found.TMS.hr14
#print axioms Found.TMS.hr15
#print axioms Found.TMS.ag14
#print axioms Found.TMS.ag16
#print axioms Found.TMS.res_none
#print axioms Found.TMS.res_some
#print axioms Found.TMS.none_res
#print axioms Found.TMS.some_res
#print axioms Found.TMS.bool_cases
#print axioms Found.TMS.not_ne
#print axioms Found.TMS.bit_pos
#print axioms Found.TMS.bit_zero
#print axioms Found.TMS.cond_x
