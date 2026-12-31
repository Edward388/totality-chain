/-
  Line automata ↔ MSO, part 3. found/Buchi3 — semantic tools for the
  converse: truth depends only on the positions of the word (sat_congr);
  stable formulas (¬¬φ → φ) — atoms, negations, conjunctions — so the
  derived ∀, → behave classically without any axiom; position quantifiers
  ∀Z (Sing Z → φ) read as ∀ i < |w|; first / last / successor positions;
  finite conjunctions and disjunctions over state indices; ∃X₀…X_{m−1}.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Buchi2
import found.RegComp1

namespace Found

namespace Bu

variable {α : Type}

theorem sat_congr : (φ : Fm α) → (w : List α) → (ν μ : Val) →
    (∀ j i, i < len w → ν j i = μ j i) → (sat w ν φ ↔ sat w μ φ)
  | .sub X Y, w, ν, μ, h => ⟨fun s i hi hx => (h Y i hi) ▸ s i hi ((h X i hi).symm ▸ hx),
      fun s i hi hx => (h Y i hi).symm ▸ s i hi ((h X i hi) ▸ hx)⟩
  | .sing X, w, ν, μ, h => ⟨fun ⟨i, hi, hx, hu⟩ => ⟨i, hi, (h X i hi) ▸ hx, fun j hj hxj => hu j hj ((h X j hj).symm ▸ hxj)⟩,
      fun ⟨i, hi, hx, hu⟩ => ⟨i, hi, (h X i hi).symm ▸ hx, fun j hj hxj => hu j hj ((h X j hj) ▸ hxj)⟩⟩
  | .lt X Y, w, ν, μ, h => ⟨fun s i j hi hj hx hy => s i j hi hj ((h X i hi).symm ▸ hx) ((h Y j hj).symm ▸ hy),
      fun s i j hi hj hx hy => s i j hi hj ((h X i hi) ▸ hx) ((h Y j hj) ▸ hy)⟩
  | .lab p X, w, ν, μ, h => ⟨fun s i a ha hx => s i a ha ((h X i (nthO_lt w i a ha)).symm ▸ hx),
      fun s i a ha hx => s i a ha ((h X i (nthO_lt w i a ha)) ▸ hx)⟩
  | .neg φ, w, ν, μ, h => ⟨fun s t => s ((sat_congr φ w ν μ h).2 t), fun s t => s ((sat_congr φ w ν μ h).1 t)⟩
  | .and φ ψ, w, ν, μ, h => ⟨fun ⟨a, b⟩ => ⟨(sat_congr φ w ν μ h).1 a, (sat_congr ψ w ν μ h).1 b⟩,
      fun ⟨a, b⟩ => ⟨(sat_congr φ w ν μ h).2 a, (sat_congr ψ w ν μ h).2 b⟩⟩
  | .ex φ, w, ν, μ, h => ⟨fun ⟨S, s⟩ => ⟨S, (sat_congr φ w _ _ (fun j i hi => by cases j <;> first | rfl | exact h _ i hi)).1 s⟩,
      fun ⟨S, s⟩ => ⟨S, (sat_congr φ w _ _ (fun j i hi => by cases j <;> first | rfl | exact h _ i hi)).2 s⟩⟩

/-! ## stability -/

def Stable (P : Prop) : Prop := ¬ ¬ P → P

theorem stable_neg (P : Prop) : Stable (¬ P) := fun h p => h (fun np => np p)
theorem stable_and {P R : Prop} (hp : Stable P) (hr : Stable R) : Stable (P ∧ R) :=
  fun h => ⟨hp (fun np => h (fun pr => np pr.1)), hr (fun nr => h (fun pr => nr pr.2))⟩
theorem stable_bool (b : Bool) : Stable (b = true) := fun h => by
  cases b with
  | true => rfl
  | false => exact absurd (fun e => Bool.noConfusion e) h
theorem stable_imp {P R : Prop} (hr : Stable R) : Stable (P → R) := fun h p => hr (fun nr => h (fun f => nr (f p)))
theorem stable_all {β : Type} {P : β → Prop} (h : ∀ b, Stable (P b)) : Stable (∀ b, P b) :=
  fun nn b => h b (fun np => nn (fun f => np (f b)))
theorem stable_eq_false (b : Bool) : Stable (b = false) := fun h => by
  cases b with
  | false => rfl
  | true => exact absurd (fun e => Bool.noConfusion e) h

/-- formulas built from atoms, negations and conjunctions are stable -/
def SF : Fm α → Prop
  | .sub _ _ => True
  | .sing _ => True
  | .lt _ _ => True
  | .lab _ _ => True
  | .neg _ => True
  | .and φ ψ => SF φ ∧ SF ψ
  | .ex _ => False

/-- decidable facts about Booleans at positions are stable -/
theorem stable_sing (w : List α) (ν : Val) (X : Nat) : Stable (sat w ν (.sing X)) := by
  intro nn
  -- search the first position in X
  have key : ∀ n, n ≤ len w → (∃ i, i < n ∧ ν X i = true) ∨ (∀ i, i < n → ν X i = false) := by
    intro n
    induction n with
    | zero => intro _; exact Or.inr (fun i h => absurd h (Nat.not_lt_zero _))
    | succ n ih =>
      intro hn
      cases ih (Nat.le_of_succ_le hn) with
      | inl h => match h with
        | ⟨i, hi, hx⟩ => exact Or.inl ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), hx⟩
      | inr h =>
        cases e : ν X n with
        | true => exact Or.inl ⟨n, Nat.lt_succ_self n, e⟩
        | false => exact Or.inr (fun i hi => (le_cases (Nat.le_of_lt_succ hi)).elim (fun e' => e' ▸ e) (h i))
  cases key (len w) (Nat.le_refl _) with
  | inr h => exact absurd (fun ⟨i, hi, hx, _⟩ => Bool.noConfusion ((h i hi).symm.trans hx)) nn
  | inl h =>
    match h with
    | ⟨i0, hi0, hx0⟩ =>
      -- the least position i in X, then check uniqueness among the rest
      have least : ∀ n, n ≤ len w → ∀ i, i < n → ν X i = true → ∃ i', i' < len w ∧ ν X i' = true ∧ ∀ j, j < i' → ν X j = false := by
        intro n
        induction n with
        | zero => intro _ i h; exact absurd h (Nat.not_lt_zero _)
        | succ n ih =>
          intro hn i hi hx
          cases key n (Nat.le_of_succ_le hn) with
          | inl h' => match h' with
            | ⟨i', hi', hx'⟩ => exact ih (Nat.le_of_succ_le hn) i' hi' hx'
          | inr h' =>
            have e : i = n := (le_cases (Nat.le_of_lt_succ hi)).elim id (fun hl => absurd ((h' i hl).symm.trans hx) (fun e => Bool.noConfusion e))
            exact ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn, e ▸ hx, h'⟩
      match least (len w) (Nat.le_refl _) i0 hi0 hx0 with
      | ⟨i, hi, hx, hb⟩ =>
        refine ⟨i, hi, hx, fun j hj hxj => ?_⟩
        cases Nat.lt_or_ge j i with
        | inl hl => exact absurd ((hb j hl).symm.trans hxj) (fun e => Bool.noConfusion e)
        | inr hg =>
          cases le_cases hg with
          | inl e => exact e.symm
          | inr hl =>
            -- a second position j > i in X contradicts ¬¬Sing
            exact absurd (fun ⟨k, _, _, hu⟩ => Nat.lt_irrefl _ ((hu i hi hx) ▸ (hu j hj hxj) ▸ hl)) nn

theorem stable_sat : (φ : Fm α) → SF φ → (w : List α) → (ν : Val) → Stable (sat w ν φ)
  | .sub _ _, _, _, _ => stable_all (fun _ => stable_imp (stable_imp (stable_bool _)))
  | .sing X, _, w, ν => stable_sing w ν X
  | .lt _ _, _, _, _ => stable_all (fun _ => stable_all (fun _ => stable_imp (stable_imp (stable_imp (stable_imp
      (fun nn => match Nat.lt_or_ge _ _ with
        | Or.inl h => h
        | Or.inr h => absurd (Nat.not_lt_of_le h) nn))))))
  | .lab _ _, _, _, _ => stable_all (fun _ => stable_all (fun _ => stable_imp (stable_imp (stable_bool _))))
  | .neg _, _, _, _ => stable_neg _
  | .and φ ψ, ⟨h1, h2⟩, w, ν => stable_and (stable_sat φ h1 w ν) (stable_sat ψ h2 w ν)

/-! ## derived connectives -/

def tt : Fm α := .ex (.sub 0 0)
def imp (a b : Fm α) : Fm α := .neg (.and a (.neg b))
def all (φ : Fm α) : Fm α := .neg (.ex (.neg φ))
/-- ∀ position Z (Z is variable 0 in φ) -/
def pos (φ : Fm α) : Fm α := all (imp (.sing 0) φ)

theorem sat_tt (w : List α) (ν : Val) : sat w ν (tt : Fm α) := ⟨fun _ => true, fun _ _ h => h⟩

theorem sat_imp (w : List α) (ν : Val) (a b : Fm α) (hb : Stable (sat w ν b)) :
    sat w ν (imp a b) ↔ (sat w ν a → sat w ν b) :=
  ⟨fun h ha => hb (fun nb => h ⟨ha, nb⟩), fun h ⟨ha, nb⟩ => nb (h ha)⟩

/-- the singleton {i} -/
def pt (i : Nat) : Nat → Bool := fun j => RC.bq j i

theorem pt_self (i : Nat) : pt i i = true := RC.bq_self i
theorem pt_ne {i j : Nat} (h : j ≠ i) : pt i j = false := RC.bq_ne j i h
theorem pt_eq {i j : Nat} (h : pt i j = true) : j = i := RC.bq_true j i h

theorem sat_pos (w : List α) (ν : Val) (φ : Fm α) (hs : ∀ μ, Stable (sat w μ φ)) :
    sat w ν (pos φ) ↔ ∀ i, i < len w → sat w (cons (pt i) ν) φ := by
  constructor
  · intro h i hi
    exact hs _ (fun nφ => h ⟨pt i, fun nimp => nimp ⟨⟨i, hi, pt_self i, fun j _ hj => pt_eq hj⟩, nφ⟩⟩)
  · intro h ⟨S, hS⟩
    exact hS (fun ⟨⟨i, hi, hx, hu⟩, nφ⟩ => nφ ((sat_congr φ w _ _ (fun j k hk => by
      cases j with
      | zero =>
        show pt i k = S k
        cases e : S k with
        | true => rw [hu k hk e]; exact pt_self i
        | false => exact pt_ne (fun e' => Bool.noConfusion (e.symm.trans (e' ▸ hx)))
      | succ j => rfl)).1 (h i hi)))

theorem stable_pos (w : List α) (ν : Val) (φ : Fm α) : Stable (sat w ν (pos φ)) := stable_neg _

/-! ## finite conjunctions and disjunctions -/

def bigAnd (f : Nat → Fm α) : Nat → Fm α
  | 0 => tt
  | n + 1 => .and (bigAnd f n) (f n)

def bigOr (f : Nat → Fm α) (n : Nat) : Fm α := .neg (bigAnd (fun j => .neg (f j)) n)

theorem sat_bigAnd (w : List α) (ν : Val) (f : Nat → Fm α) : (n : Nat) → (sat w ν (bigAnd f n) ↔ ∀ j, j < n → sat w ν (f j))
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => sat_tt w ν⟩
  | n + 1 => ⟨fun ⟨a, b⟩ j hj => (le_cases (Nat.le_of_lt_succ hj)).elim (fun e => e ▸ b) ((sat_bigAnd w ν f n).1 a j),
      fun h => ⟨(sat_bigAnd w ν f n).2 (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)⟩⟩

theorem stable_bigAnd (w : List α) (ν : Val) (f : Nat → Fm α) (hf : ∀ j, Stable (sat w ν (f j))) :
    (n : Nat) → Stable (sat w ν (bigAnd f n))
  | 0 => fun _ => sat_tt w ν
  | n + 1 => stable_and (stable_bigAnd w ν f hf n) (hf n)

/-- a disjunction of Boolean facts -/
theorem sat_bigOr_bool (w : List α) (ν : Val) (f : Nat → Fm α) (b : Nat → Bool)
    (hb : ∀ j, sat w ν (f j) ↔ b j = true) (n : Nat) :
    sat w ν (bigOr f n) ↔ ∃ j, j < n ∧ b j = true := by
  unfold bigOr
  show ¬ sat w ν (bigAnd _ n) ↔ _
  constructor
  · intro h
    cases e : anyI b n with
    | true => exact anyI_t b n e
    | false =>
      exact absurd ((sat_bigAnd w ν (fun j => .neg (f j)) n).2 (fun j hj (hf : sat w ν (f j)) => by
        have := t_anyI b n j hj ((hb j).1 hf)
        rw [e] at this
        exact Bool.noConfusion this)) h
  · intro ⟨j, hj, hbj⟩ h
    exact ((sat_bigAnd w ν _ n).1 h j hj) ((hb j).2 hbj)

/-! ## ∃ X₀ … X_{m−1} -/

def consN : Nat → (Nat → Nat → Bool) → Val → Val
  | 0, _, ν => ν
  | n + 1, T, ν => consN n T (cons (T n) ν)

theorem consN_lt (T : Nat → Nat → Bool) : (n : Nat) → (ν : Val) → (j : Nat) → j < n → consN n T ν j = T j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, ν, j, h => (le_cases (Nat.le_of_lt_succ h)).elim
      (fun e => by
        subst e
        show consN j T (cons (T j) ν) j = T j
        exact consN_ge T j _ 0 ▸ rfl)
      (fun hl => consN_lt T n _ j hl)
where
  consN_ge (T : Nat → Nat → Bool) : (n : Nat) → (μ : Val) → (d : Nat) → consN n T μ (n + d) = μ d
    | 0, _, d => by rw [Nat.zero_add]; rfl
    | n + 1, μ, d => by
      show consN n T (cons (T n) μ) (n + 1 + d) = μ d
      rw [show n + 1 + d = n + (d + 1) by rw [Nat.add_assoc, Nat.add_comm 1 d]]
      exact consN_ge T n _ (d + 1)

def exs : Nat → Fm α → Fm α
  | 0, φ => φ
  | n + 1, φ => .ex (exs n φ)

theorem le_dest' {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => match ih with
    | ⟨d, e⟩ => exact ⟨d + 1, by rw [e]; rfl⟩

theorem sat_exs (w : List α) (φ : Fm α) : (n : Nat) → (ν : Val) →
    (sat w ν (exs n φ) ↔ ∃ T : Nat → Nat → Bool, sat w (consN n T ν) φ)
  | 0, ν => ⟨fun h => ⟨fun _ _ => false, h⟩, fun ⟨_, h⟩ => h⟩
  | n + 1, ν => by
    show (∃ S, sat w (cons S ν) (exs n φ)) ↔ _
    constructor
    · intro ⟨S, h⟩
      match (sat_exs w φ n (cons S ν)).1 h with
      | ⟨T, hT⟩ =>
        let T' : Nat → Nat → Bool := fun j i => cond (RC.bq j n) (S i) (T j i)
        refine ⟨T', ?_⟩
        show sat w (consN n T' (cons (T' n) ν)) φ
        refine (sat_congr φ w _ _ (fun j i _ => ?_)).1 hT
        cases Nat.lt_or_ge j n with
        | inl hl =>
          rw [consN_lt T n _ j hl, consN_lt T' n _ j hl]
          show T j i = cond (RC.bq j n) (S i) (T j i)
          rw [RC.bq_ne j n (fun e => Nat.lt_irrefl _ (e ▸ hl))]; rfl
        | inr hg =>
          obtain ⟨d, hd⟩ := le_dest' hg
          rw [hd, consN_lt.consN_ge, consN_lt.consN_ge]
          cases d with
          | zero => show S i = cond (RC.bq n n) (S i) (T n i); rw [RC.bq_self]; rfl
          | succ d => rfl
    · intro ⟨T, h⟩
      exact ⟨T n, (sat_exs w φ n _).2 ⟨T, h⟩⟩

end Bu

end Found

#print axioms Found.Bu.sat_congr
#print axioms Found.Bu.stable_sat
#print axioms Found.Bu.sat_pos
#print axioms Found.Bu.sat_bigAnd
#print axioms Found.Bu.sat_bigOr_bool
#print axioms Found.Bu.consN_lt
#print axioms Found.Bu.sat_exs
#print axioms Found.Bu.stable_neg
#print axioms Found.Bu.stable_and
#print axioms Found.Bu.stable_bool
#print axioms Found.Bu.stable_imp
#print axioms Found.Bu.stable_all
#print axioms Found.Bu.stable_eq_false
#print axioms Found.Bu.stable_sing
#print axioms Found.Bu.sat_tt
#print axioms Found.Bu.sat_imp
#print axioms Found.Bu.pt_self
#print axioms Found.Bu.pt_ne
#print axioms Found.Bu.pt_eq
#print axioms Found.Bu.stable_pos
#print axioms Found.Bu.stable_bigAnd
#print axioms Found.Bu.le_dest'
