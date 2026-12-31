/-
  Line automata ↔ MSO, part 4. found/Buchi4 — automata → MSO: for a finite
  automaton with m listed states, the sentence ∃X₀…X_{m−1} (every position in
  some X_j ∧ the first position's sets are reachable from a start state ∧
  consecutive positions follow transitions ∧ the last position's sets
  accept ∧ the empty word is accepted iff a start state accepts) holds in a
  word exactly when the automaton accepts it (fa_to_mso).  With
  found/Buchi2 (mso_to_fa) this is the Büchi–Elgot–Trakhtenbrot theorem:
  MSO-definable = recognised by a finite automaton.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Buchi3

namespace Found

namespace Bu

variable {α : Type} (A : FA α)

def initP (j : Nat) (a : α) : Bool := anyI (fun i => stAt A i && δAt A a i j) (len A.enum)
def cE : Bool := anyI (fun i => stAt A i && accAt A i) (len A.enum)

def partF : Fm α := pos (bigOr (fun j => .sub 0 (j + 1)) (len A.enum))
def firstF : Fm α := .neg (.ex (.and (.sing 0) (.lt 0 1)))
def lastF : Fm α := .neg (.ex (.and (.sing 0) (.lt 1 0)))
def initF : Fm α := pos (imp (firstF) (bigAnd (fun j => imp (.sub 0 (j + 1)) (.lab (initP A j) 0)) (len A.enum)))
def finF : Fm α := pos (imp (lastF) (bigAnd (fun j => imp (.sub 0 (j + 1)) (.lab (fun _ => accAt A j) 0)) (len A.enum)))
def succF : Fm α := .and (.lt 1 0) (.neg (.ex (.and (.sing 0) (.and (.lt 2 0) (.lt 0 1)))))
def transF : Fm α := pos (pos (imp succF (bigAnd (fun j => bigAnd (fun j' =>
  imp (.and (.sub 1 (j + 2)) (.sub 0 (j' + 2))) (.lab (fun a => δAt A a j j') 0)) (len A.enum)) (len A.enum))))
def emptyF : Fm α := imp (.neg (.ex (.sing 0))) (cond (cE A) tt (.neg tt))
def bodyF : Fm α := .and (partF A) (.and (initF A) (.and (transF A) (.and (finF A) (emptyF A))))

/-- the sentence describing accepting runs -/
def sentence : Fm α := exs (len A.enum) (bodyF A)

/-! ## atoms at singletons -/

variable {A}

theorem sub_pt (w : List α) (μ : Val) (i j : Nat) (hi : i < len w) :
    sat w (cons (pt i) μ) (.sub 0 (j + 1)) ↔ μ j i = true :=
  ⟨fun h => h i hi (pt_self i), fun h k _ hk => by rw [pt_eq hk]; exact h⟩

theorem lab_pt (w : List α) (μ : Val) (p : α → Bool) (i : Nat) :
    sat w (cons (pt i) μ) (.lab p 0) ↔ ∀ a, nthO w i = some a → p a = true :=
  ⟨fun h a ha => h i a ha (pt_self i), fun h k a ha hk => h a (by rw [← pt_eq hk]; exact ha)⟩

theorem first_pt (w : List α) (μ : Val) (i : Nat) (hi : i < len w) :
    sat w (cons (pt i) μ) firstF ↔ i = 0 := by
  constructor
  · intro h
    cases i with
    | zero => rfl
    | succ i => exact absurd ⟨pt 0, ⟨0, Nat.lt_trans (Nat.succ_pos i) hi, pt_self 0, fun j _ hj => pt_eq hj⟩,
        fun k l hk hl hx hy => (pt_eq hx) ▸ (pt_eq hy) ▸ Nat.succ_pos i⟩ h
  · intro e ⟨S, ⟨k, hk, hx, _⟩, hlt⟩
    exact Nat.not_lt_zero k (e ▸ hlt k i hk hi hx (pt_self i))

theorem last_pt (w : List α) (μ : Val) (i : Nat) (hi : i < len w) :
    sat w (cons (pt i) μ) lastF ↔ i + 1 = len w := by
  constructor
  · intro h
    cases le_cases (Nat.succ_le_of_lt hi) with
    | inl e => exact e
    | inr hl => exact absurd ⟨pt (i + 1), ⟨i + 1, hl, pt_self _, fun j _ hj => pt_eq hj⟩,
        fun k l hk hl' hx hy => (pt_eq hx) ▸ (pt_eq hy) ▸ Nat.lt_succ_self i⟩ h
  · intro e ⟨S, ⟨k, hk, hx, _⟩, hlt⟩
    have := hlt i k hi hk (pt_self i) hx
    rw [← e] at hk
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le this (Nat.le_of_lt_succ hk))

theorem succ_pt (w : List α) (μ : Val) (i i' : Nat) (hi : i < len w) (hi' : i' < len w) :
    sat w (cons (pt i') (cons (pt i) μ)) succF ↔ i' = i + 1 := by
  constructor
  · intro ⟨hlt, hn⟩
    have h1 : i < i' := hlt i i' hi hi' (pt_self i) (pt_self i')
    cases le_cases (Nat.succ_le_of_lt h1) with
    | inl e => exact e.symm
    | inr hl => exact absurd ⟨pt (i + 1), ⟨i + 1, Nat.lt_trans hl hi', pt_self _, fun j _ hj => pt_eq hj⟩,
        fun k l _ _ hx hy => (pt_eq hx) ▸ (pt_eq hy) ▸ Nat.lt_succ_self i,
        fun k l _ _ hx hy => (pt_eq hx) ▸ (pt_eq hy) ▸ hl⟩ hn
  · intro e
    refine ⟨fun k l _ _ hx hy => (pt_eq hx) ▸ (pt_eq hy) ▸ (e ▸ Nat.lt_succ_self i), ?_⟩
    intro ⟨S, ⟨k, hk, hx, _⟩, h1, h2⟩
    have a := h1 i k hi hk (pt_self i) hx
    have b := h2 k i' hk hi' hx (pt_self i')
    rw [e] at b
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le b (Nat.succ_le_of_lt a))

theorem empty_iff (w : List α) (ν : Val) : sat w ν (.neg (.ex (.sing 0))) ↔ len w = 0 := by
  constructor
  · intro h
    cases e : len w with
    | zero => rfl
    | succ n => exact absurd ⟨pt 0, 0, e ▸ Nat.succ_pos n, pt_self 0, fun j _ hj => pt_eq hj⟩ h
  · intro e ⟨_, k, hk, _⟩
    rw [e] at hk
    exact Nat.not_lt_zero k hk

theorem sat_cond (w : List α) (ν : Val) (c : Bool) : sat w ν (cond c tt (.neg tt) : Fm α) ↔ c = true := by
  cases c with
  | true => exact ⟨fun _ => rfl, fun _ => sat_tt w ν⟩
  | false => exact ⟨fun h => absurd (sat_tt w ν) h, fun h => Bool.noConfusion h⟩

/-! ## the body, read as conditions on the sets T j -/

def Meta (A : FA α) (w : List α) (T : Nat → Nat → Bool) : Prop :=
  (∀ i, i < len w → ∃ j, j < len A.enum ∧ T j i = true) ∧
  (∀ j, j < len A.enum → T j 0 = true → ∀ a, nthO w 0 = some a → initP A j a = true) ∧
  (∀ i, i + 1 < len w → ∀ j j', j < len A.enum → j' < len A.enum → T j i = true → T j' (i + 1) = true →
    ∀ a, nthO w (i + 1) = some a → δAt A a j j' = true) ∧
  (∀ j, j < len A.enum → ∀ i, i + 1 = len w → T j i = true → accAt A j = true) ∧
  (len w = 0 → cE A = true)

theorem nthO_some : (w : List α) → (i : Nat) → i < len w → ∃ a, nthO w i = some a
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: w, i + 1, h => nthO_some w i (Nat.lt_of_succ_lt_succ h)

theorem stab_lab (w : List α) (μ : Val) (p : α → Bool) (X : Nat) : Stable (sat w μ (.lab p X)) :=
  stable_sat (.lab p X) trivial w μ

theorem stab_imp (w : List α) (μ : Val) (a b : Fm α) : Stable (sat w μ (imp a b)) := stable_neg _

theorem body_meta (w : List α) (T : Nat → Nat → Bool) (ν : Val) :
    sat w (consN (len A.enum) T ν) (bodyF A) ↔ Meta A w T := by
  let m := len A.enum
  let μ := consN m T ν
  have hT : ∀ j, j < m → ∀ i, μ j i = T j i := fun j hj i => by
    show consN m T ν j i = T j i
    rw [consN_lt T m ν j hj]
  -- part
  have hP : sat w μ (partF A) ↔ ∀ i, i < len w → ∃ j, j < m ∧ T j i = true := by
    refine (sat_pos w μ (bigOr (fun j => (.sub 0 (j + 1) : Fm α)) m) (fun _ => stable_neg _)).trans ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · match (sat_bigOr_bool w _ _ (fun j => μ j i) (fun j => sub_pt w μ i j hi) m).1 (h i hi) with
      | ⟨j, hj, hb⟩ => exact ⟨j, hj, (hT j hj i) ▸ hb⟩
    · match h i hi with
      | ⟨j, hj, hb⟩ => exact (sat_bigOr_bool w _ _ (fun j => μ j i) (fun j => sub_pt w μ i j hi) m).2 ⟨j, hj, (hT j hj i).symm ▸ hb⟩
  -- init
  have hI : sat w μ (initF A) ↔ ∀ j, j < m → T j 0 = true → ∀ a, nthO w 0 = some a → initP A j a = true := by
    refine (sat_pos w μ _ (fun _ => stab_imp _ _ _ _)).trans ⟨fun h j hj h0 a ha => ?_, fun h i hi => ?_⟩
    · have hl : 0 < len w := nthO_lt w 0 a ha
      have h1 := (sat_imp w _ _ _ (stable_bigAnd w _ _ (fun _ => stab_imp _ _ _ _) m)).1 (h 0 hl) ((first_pt w μ 0 hl).2 rfl)
      have h2 := (sat_bigAnd w _ _ m).1 h1 j hj
      exact (lab_pt w μ _ 0).1 ((sat_imp w _ _ _ (stab_lab _ _ _ _)).1 h2 ((sub_pt w μ 0 j hl).2 ((hT j hj 0).symm ▸ h0))) a ha
    · refine (sat_imp w _ _ _ (stable_bigAnd w _ _ (fun _ => stab_imp _ _ _ _) m)).2 (fun hf => ?_)
      have e := (first_pt w μ i hi).1 hf
      subst e
      exact (sat_bigAnd w _ _ m).2 (fun j hj => (sat_imp w _ _ _ (stab_lab _ _ _ _)).2 (fun hs =>
        (lab_pt w μ _ 0).2 (h j hj ((hT j hj 0) ▸ (sub_pt w μ 0 j hi).1 hs))))
  -- final
  have hF : sat w μ (finF A) ↔ ∀ j, j < m → ∀ i, i + 1 = len w → T j i = true → accAt A j = true := by
    refine (sat_pos w μ _ (fun _ => stab_imp _ _ _ _)).trans ⟨fun h j hj i e hti => ?_, fun h i hi => ?_⟩
    · have hi : i < len w := e ▸ Nat.lt_succ_self i
      have h1 := (sat_imp w _ _ _ (stable_bigAnd w _ _ (fun _ => stab_imp _ _ _ _) m)).1 (h i hi) ((last_pt w μ i hi).2 e)
      have h2 := (sat_bigAnd w _ _ m).1 h1 j hj
      have h3 := (lab_pt w μ _ i).1 ((sat_imp w _ _ _ (stab_lab _ _ _ _)).1 h2 ((sub_pt w μ i j hi).2 ((hT j hj i).symm ▸ hti)))
      match nthO_some w i hi with
      | ⟨a, ha⟩ => exact h3 a ha
    · refine (sat_imp w _ _ _ (stable_bigAnd w _ _ (fun _ => stab_imp _ _ _ _) m)).2 (fun hl => ?_)
      have e := (last_pt w μ i hi).1 hl
      exact (sat_bigAnd w _ _ m).2 (fun j hj => (sat_imp w _ _ _ (stab_lab _ _ _ _)).2 (fun hs =>
        (lab_pt w μ _ i).2 (fun _ _ => h j hj i e ((hT j hj i) ▸ (sub_pt w μ i j hi).1 hs))))
  -- transitions
  have hTr : sat w μ (transF A) ↔ ∀ i, i + 1 < len w → ∀ j j', j < m → j' < m → T j i = true → T j' (i + 1) = true →
      ∀ a, nthO w (i + 1) = some a → δAt A a j j' = true := by
    refine (sat_pos w μ (pos (imp succF (bigAnd (fun j => bigAnd (fun j' =>
      imp (.and (.sub 1 (j + 2)) (.sub 0 (j' + 2))) (.lab (fun a => δAt A a j j') 0)) m) m)))
      (fun _ => stable_neg _)).trans ⟨fun h i hi1 j j' hj hj' h1 h2 a ha => ?_, fun h i hi => ?_⟩
    · have hi : i < len w := Nat.lt_trans (Nat.lt_succ_self i) hi1
      have hin := (sat_pos w _ _ (fun _ => stab_imp _ _ _ _)).1 (h i hi) (i + 1) hi1
      have hb := (sat_imp w _ _ _ (stable_bigAnd w _ _ (fun _ => stable_bigAnd w _ _ (fun _ => stab_imp _ _ _ _) m) m)).1 hin
        ((succ_pt w μ i (i + 1) hi hi1).2 rfl)
      have hb2 := (sat_bigAnd w _ _ m).1 ((sat_bigAnd w _ _ m).1 hb j hj) j' hj'
      have h1' : μ j i = true := by rw [hT j hj i]; exact h1
      have h2' : μ j' (i + 1) = true := by rw [hT j' hj' (i + 1)]; exact h2
      have h3 := (sat_imp w _ _ _ (stab_lab _ _ _ _)).1 hb2
        ⟨fun k _ hk => by rw [pt_eq hk]; exact h1', fun k _ hk => by rw [pt_eq hk]; exact h2'⟩
      exact (lab_pt w _ _ (i + 1)).1 h3 a ha
    · refine (sat_pos w _ _ (fun _ => stab_imp _ _ _ _)).2 (fun i' hi' => ?_)
      refine (sat_imp w _ _ _ (stable_bigAnd w _ _ (fun _ => stable_bigAnd w _ _ (fun _ => stab_imp _ _ _ _) m) m)).2 (fun hs => ?_)
      have e := (succ_pt w μ i i' hi hi').1 hs
      subst e
      exact (sat_bigAnd w _ _ m).2 (fun j hj => (sat_bigAnd w _ _ m).2 (fun j' hj' =>
        (sat_imp w _ _ _ (stab_lab _ _ _ _)).2 (fun ⟨s1, s2⟩ => (lab_pt w _ _ (i + 1)).2
          (h i hi' j j' hj hj' (by rw [← hT j hj i]; exact s1 i hi (pt_self i))
            (by rw [← hT j' hj' (i + 1)]; exact s2 (i + 1) hi' (pt_self (i + 1)))))))
  -- empty
  have hE : sat w μ (emptyF A) ↔ (len w = 0 → cE A = true) :=
    (sat_imp w _ _ _ (fun nn => (sat_cond w μ _).2 (stable_bool _ (fun nc => nn (fun s => nc ((sat_cond w μ _).1 s)))))).trans
      ⟨fun h e => (sat_cond w μ _).1 (h ((empty_iff w μ).2 e)), fun h s => (sat_cond w μ _).2 (h ((empty_iff w μ).1 s))⟩
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨hP.1 a, hI.1 b, hTr.1 c, hF.1 d, hE.1 e⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨hP.2 a, hI.2 b, hTr.2 c, hF.2 d, hE.2 e⟩⟩

end Bu

end Found

#print axioms Found.Bu.first_pt
#print axioms Found.Bu.last_pt
#print axioms Found.Bu.succ_pt
#print axioms Found.Bu.body_meta
#print axioms Found.Bu.sub_pt
#print axioms Found.Bu.lab_pt
#print axioms Found.Bu.empty_iff
#print axioms Found.Bu.sat_cond
#print axioms Found.Bu.nthO_some
#print axioms Found.Bu.stab_lab
#print axioms Found.Bu.stab_imp
