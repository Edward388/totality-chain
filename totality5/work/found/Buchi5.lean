/-
  Line automata ↔ MSO, part 5. found/Buchi5 — the run conditions on the sets
  are equivalent to acceptance (meta_acc, acc_meta), so the sentence of an
  automaton defines its language (fa_to_mso); the sentence is closed; and
  the Büchi–Elgot–Trakhtenbrot theorem for languages L of finite words:
  L is defined by an MSO sentence iff L is recognised by a finite automaton
  (buchi).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Buchi4

namespace Found

namespace Bu

variable {α : Type} {A : FA α}

theorem δAt_eq {a : α} {j j' : Nat} {p q : A.Q} (hj : nthO A.enum j = some p) (hj' : nthO A.enum j' = some q) :
    δAt A a j j' = A.δ p a q := by unfold δAt; rw [hj, hj']
theorem stAt_eq {j : Nat} {p : A.Q} (hj : nthO A.enum j = some p) : stAt A j = A.start p := by unfold stAt; rw [hj]
theorem accAt_eq {j : Nat} {p : A.Q} (hj : nthO A.enum j = some p) : accAt A j = A.acc p := by unfold accAt; rw [hj]

/-- the first index below n satisfying p -/
def firstJ (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (anyI p n) (firstJ p n) n

theorem firstJ_spec (p : Nat → Bool) : (n : Nat) → (∃ j, j < n ∧ p j = true) → firstJ p n < n ∧ p (firstJ p n) = true
  | 0, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | n + 1, ⟨j, hj, hp⟩ => by
    show cond (anyI p n) (firstJ p n) n < n + 1 ∧ p (cond (anyI p n) (firstJ p n) n) = true
    cases e : anyI p n with
    | true =>
      have := firstJ_spec p n (anyI_t p n e)
      exact ⟨Nat.lt_trans this.1 (Nat.lt_succ_self n), this.2⟩
    | false =>
      refine ⟨Nat.lt_succ_self n, ?_⟩
      cases le_cases (Nat.le_of_lt_succ hj) with
      | inl e' => exact e' ▸ hp
      | inr hl => have := t_anyI p n j hl hp; rw [e] at this; exact Bool.noConfusion this

theorem enum_some (i : Nat) (h : i < len A.enum) : ∃ p, nthO A.enum i = some p := nthO_some A.enum i h

/-- conditions ⟹ acceptance -/
theorem meta_acc (w : List α) (T : Nat → Nat → Bool) (h : Meta A w T) : accepts A w := by
  let m := len A.enum
  let Idx : Nat → Nat := fun i => firstJ (fun j => T j i) m
  have hIdx : ∀ i, i < len w → Idx i < m ∧ T (Idx i) i = true := fun i hi =>
    firstJ_spec (fun j => T j i) m (h.1 i hi)
  have suff : ∀ (u : List α) (o : Nat), (∀ k, nthO u k = nthO w (o + 1 + k)) → len u + o + 1 = len w →
      ∀ p, nthO A.enum (Idx o) = some p → AF A p u := by
    intro u
    induction u with
    | nil =>
      intro o _ hl p hp
      have ho : o + 1 = len w := by rw [← hl]; show o + 1 = 0 + o + 1; rw [Nat.zero_add]
      have hi := hIdx o (ho ▸ Nat.lt_succ_self o)
      exact (af_nil A p).2 ((accAt_eq hp) ▸ h.2.2.2.1 (Idx o) hi.1 o ho hi.2)
    | cons a u ih =>
      intro o hk hl p hp
      have ha : nthO w (o + 1) = some a := by rw [← Nat.add_zero (o + 1), ← hk 0]; rfl
      have hlt : o + 1 < len w := nthO_lt w (o + 1) a ha
      have h0 := hIdx o (Nat.lt_trans (Nat.lt_succ_self o) hlt)
      have h1 := hIdx (o + 1) hlt
      match enum_some (Idx (o + 1)) h1.1 with
      | ⟨q, hq⟩ =>
        refine (af_cons A p a u).2 ⟨q, ?_, ih (o + 1) (fun k => ?_) ?_ q hq⟩
        · rw [← δAt_eq hp hq]
          exact h.2.2.1 o hlt (Idx o) (Idx (o + 1)) h0.1 h1.1 h0.2 h1.2 a ha
        · rw [show o + 1 + 1 + k = o + 1 + (k + 1) by rw [Nat.add_assoc, Nat.add_comm 1 k]]
          exact hk (k + 1)
        · rw [← hl]; show len u + (o + 1) + 1 = len u + 1 + o + 1; rw [Nat.add_assoc (len u) 1 o, Nat.add_comm 1 o]
  match w, h with
  | [], h =>
    match anyI_t _ _ (h.2.2.2.2 rfl) with
    | ⟨i, hi, hb⟩ =>
      match enum_some i hi with
      | ⟨p, hp⟩ =>
        have hb' := and_t hb
        exact ⟨p, p, (stAt_eq hp) ▸ hb'.1, .nil p, (accAt_eq hp) ▸ hb'.2⟩
  | a :: u, h =>
    have h0 := hIdx 0 (Nat.succ_pos _)
    match anyI_t _ _ (h.2.1 (Idx 0) h0.1 h0.2 a rfl) with
    | ⟨i, hi, hb⟩ =>
      match enum_some i hi, enum_some (Idx 0) h0.1 with
      | ⟨s, hs⟩, ⟨q, hq⟩ =>
        have hb' := and_t hb
        have haf := suff u 0 (fun k => by rw [Nat.zero_add, Nat.add_comm]; rfl) (by rw [Nat.add_zero]; rfl) q hq
        match haf with
        | ⟨q', r, hac⟩ => exact ⟨s, q', (stAt_eq hs) ▸ hb'.1, .cons ((δAt_eq hs hq) ▸ hb'.2) r, hac⟩

/-- the states of a run -/
theorem run_seq : {q : A.Q} → {w : List α} → {q' : A.Q} → Run A q w q' →
    ∃ st : Nat → A.Q, st 0 = q ∧ st (len w) = q' ∧ ∀ i a, nthO w i = some a → A.δ (st i) a (st (i + 1)) = true
  | _, _, _, .nil q => ⟨fun _ => q, rfl, rfl, fun _ _ h => nomatch h⟩
  | q, _, _, @Run.cons _ _ _ q1 _ a w hd r => match run_seq r with
    | ⟨st, h0, hn, hs⟩ => ⟨fun i => match i with
        | 0 => q
        | i + 1 => st i, rfl, hn, fun i b hb => by
          match i, hb with
          | 0, hb =>
            have e : a = b := Option.some.inj hb
            show A.δ q b (st 0) = true
            rw [h0, ← e]; exact hd
          | i + 1, hb => exact hs i b hb⟩

/-- acceptance ⟹ conditions -/
theorem acc_meta (g : Good A) (w : List α) (h : accepts A w) : ∃ T, Meta A w T := by
  match h with
  | ⟨q, q', hs, r, ha⟩ =>
    match run_seq r with
    | ⟨st, h0, hn, hδ⟩ =>
      have inE : ∀ i, i ≤ len w → Mem (st i) A.enum := by
        intro i
        induction i with
        | zero => intro _; rw [h0]; exact g.st q hs
        | succ i ih =>
          intro hi
          match nthO_some w i (Nat.lt_of_succ_le hi) with
          | ⟨a, ha⟩ => exact g.cl _ a _ (ih (Nat.le_of_succ_le hi)) (hδ i a ha)
      have idx : ∀ n, ∃ Id : Nat → Nat, ∀ i, i < n → i ≤ len w → Id i < len A.enum ∧ nthO A.enum (Id i) = some (st i) := by
        intro n
        induction n with
        | zero => exact ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ n ih =>
          match ih with
          | ⟨Id, hId⟩ =>
            cases Nat.lt_or_ge (len w) n with
            | inl hl => exact ⟨Id, fun i hi hiw => hId i (Nat.lt_of_le_of_lt hiw hl) hiw⟩
            | inr hg =>
              match mem_idx (inE n hg) with
              | ⟨jn, hjn, ejn⟩ =>
                refine ⟨fun i => cond (RC.bq i n) jn (Id i), fun i hi hiw => ?_⟩
                cases le_cases (Nat.le_of_lt_succ hi) with
                | inl e => subst e; show cond (RC.bq i i) jn (Id i) < _ ∧ nthO A.enum (cond (RC.bq i i) jn (Id i)) = _; rw [RC.bq_self]; exact ⟨hjn, ejn⟩
                | inr hl =>
                  show cond (RC.bq i n) jn (Id i) < _ ∧ nthO A.enum (cond (RC.bq i n) jn (Id i)) = _
                  rw [RC.bq_ne i n (fun e => Nat.lt_irrefl _ (e ▸ hl))]
                  exact hId i hl hiw
      match idx (len w + 1) with
      | ⟨Id, hId⟩ =>
        have hI : ∀ i, i ≤ len w → Id i < len A.enum ∧ nthO A.enum (Id i) = some (st i) :=
          fun i hi => hId i (Nat.lt_succ_of_le hi) hi
        refine ⟨fun j i => RC.bq (Id (i + 1)) j, fun i hi => ⟨Id (i + 1), (hI (i + 1) hi).1, RC.bq_self _⟩,
          fun j _ hT a ha => ?_, fun i hi j j' _ _ h1 h2 a ha => ?_, fun j _ i hi hT => ?_, fun he => ?_⟩
        · have e : Id 1 = j := RC.bq_true _ _ hT
          have hl : 0 < len w := nthO_lt w 0 a ha
          have i0 := hI 0 (Nat.zero_le _)
          have i1 := hI 1 hl
          rw [← e]
          refine t_anyI _ _ (Id 0) i0.1 (and_i ?_ ?_)
          · rw [stAt_eq i0.2, h0]; exact hs
          · rw [δAt_eq i0.2 i1.2]; exact hδ 0 a ha
        · have e1 : Id (i + 1) = j := RC.bq_true _ _ h1
          have e2 : Id (i + 1 + 1) = j' := RC.bq_true _ _ h2
          have a1 := hI (i + 1) (Nat.le_of_lt hi)
          have a2 := hI (i + 1 + 1) (Nat.succ_le_of_lt hi)
          rw [← e1, ← e2, δAt_eq a1.2 a2.2]
          exact hδ (i + 1) a ha
        · have e : Id (i + 1) = j := RC.bq_true _ _ hT
          have a1 := hI (i + 1) (Nat.le_of_eq hi)
          rw [← e, accAt_eq a1.2, hi, hn]; exact ha
        · have i0 := hI 0 (Nat.zero_le _)
          have e : st 0 = st (len w) := by rw [he]
          refine t_anyI _ _ (Id 0) i0.1 (and_i ?_ ?_)
          · rw [stAt_eq i0.2, h0]; exact hs
          · rw [accAt_eq i0.2, e, hn]; exact ha

/-- automata → MSO: the sentence of a finite automaton defines its language -/
theorem fa_to_mso (g : Good A) (w : List α) (ν : Val) : sat w ν (sentence A) ↔ accepts A w :=
  (sat_exs w (bodyF A) (len A.enum) ν).trans
    ⟨fun ⟨T, h⟩ => meta_acc w T ((body_meta w T ν).1 h),
     fun h => match acc_meta g w h with
      | ⟨T, hm⟩ => ⟨T, (body_meta w T ν).2 hm⟩⟩

/-! ## the sentence is closed -/

theorem bnd_exs (φ : Fm α) : (n k : Nat) → Bnd φ (k + n) → Bnd (exs n φ) k
  | 0, _, h => h
  | n + 1, k, h => bnd_exs φ n (k + 1) (by rw [Nat.add_assoc, Nat.add_comm 1 n]; exact h)

theorem bnd_bigAnd (f : Nat → Fm α) (k : Nat) : (n : Nat) → (∀ j, j < n → Bnd (f j) k) → Bnd (bigAnd f n) k
  | 0, _ => ⟨Nat.succ_pos k, Nat.succ_pos k⟩
  | n + 1, h => ⟨bnd_bigAnd f k n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)⟩

theorem bnd_pos {φ : Fm α} {k : Nat} (h : Bnd φ (k + 1)) : Bnd (pos φ) k := ⟨Nat.succ_pos k, h⟩
theorem bnd_imp {a b : Fm α} {k : Nat} (ha : Bnd a k) (hb : Bnd b k) : Bnd (imp a b) k := ⟨ha, hb⟩
theorem bnd_tt (k : Nat) : Bnd (tt : Fm α) k := ⟨Nat.succ_pos k, Nat.succ_pos k⟩
theorem s2 (k : Nat) : 1 < k + 2 := Nat.succ_lt_succ (Nat.succ_pos k)
theorem s3 (k : Nat) : 2 < k + 3 := Nat.succ_lt_succ (s2 k)
theorem bnd_first (k : Nat) : Bnd (firstF : Fm α) (k + 1) := ⟨Nat.succ_pos _, Nat.succ_pos _, s2 k⟩
theorem bnd_last (k : Nat) : Bnd (lastF : Fm α) (k + 1) := ⟨Nat.succ_pos _, s2 k, Nat.succ_pos _⟩
theorem bnd_succ (k : Nat) : Bnd (succF : Fm α) (k + 2) :=
  ⟨⟨s2 k, Nat.succ_pos _⟩, Nat.succ_pos _, ⟨s3 k, Nat.succ_pos _⟩, ⟨Nat.succ_pos _, Nat.succ_lt_succ (Nat.succ_pos (k + 1))⟩⟩

theorem bnd_sentence (A : FA α) : Bnd (sentence A) 0 := by
  apply bnd_exs
  rw [Nat.zero_add]
  let m := len A.enum
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact bnd_pos (bnd_bigAnd _ _ m (fun j hj => ⟨Nat.succ_pos m, Nat.succ_lt_succ hj⟩))
  · exact bnd_pos (bnd_imp (bnd_first m) (bnd_bigAnd _ _ m (fun j hj =>
      bnd_imp ⟨Nat.succ_pos m, Nat.succ_lt_succ hj⟩ (Nat.succ_pos m))))
  · exact bnd_pos (bnd_pos (bnd_imp (bnd_succ m) (bnd_bigAnd _ _ m (fun j hj => bnd_bigAnd _ _ m (fun j' hj' =>
      bnd_imp ⟨⟨s2 m, Nat.succ_lt_succ (Nat.succ_lt_succ hj)⟩, ⟨Nat.succ_pos _, Nat.succ_lt_succ (Nat.succ_lt_succ hj')⟩⟩
        (Nat.succ_pos _))))))
  · exact bnd_pos (bnd_imp (bnd_last m) (bnd_bigAnd _ _ m (fun j hj =>
      bnd_imp ⟨Nat.succ_pos m, Nat.succ_lt_succ hj⟩ (Nat.succ_pos m))))
  · refine ⟨Nat.succ_pos m, ?_⟩
    cases cE A with
    | true => exact bnd_tt (α := α) m
    | false => exact bnd_tt (α := α) m

/-! ## plain alphabets and the theorem -/

def plain (A : FA (α × List Bool)) : FA α where
  Q := A.Q
  enum := A.enum
  start := A.start
  δ q a q' := A.δ q (a, []) q'
  acc := A.acc

def tag0 : List α → List (α × List Bool)
  | [] => []
  | a :: w => (a, []) :: tag0 w

theorem extW_zero : (w : List α) → (ν : Val) → extW w ν 0 = tag0 w
  | [], _ => rfl
  | a :: w, ν => congrArg ((a, []) :: ·) (extW_zero w (shv ν))

theorem run_plain1 (B : FA (α × List Bool)) : {q : B.Q} → {w : List α} → {q' : B.Q} →
    Run (plain B) q w q' → Run B q (tag0 w) q'
  | _, _, _, .nil q => Run.nil (A := B) q
  | _, _, _, .cons h r => Run.cons (A := B) h (run_plain1 B r)

theorem run_plain2 (B : FA (α × List Bool)) : (w : List α) → (q q' : B.Q) →
    Run B q (tag0 w) q' → Run (plain B) q w q'
  | [], q, q', r => by
    have e : q = q' := by
      have r' : Run B q [] q' := r
      cases r'; rfl
    rw [← e]; exact Run.nil (A := plain B) q
  | a :: w, q, q', r => by
    have r' : Run B q ((a, []) :: tag0 w) q' := r
    cases r' with
    | cons h r => exact Run.cons (A := plain B) h (run_plain2 B w _ q' r)

theorem accepts_plain (B : FA (α × List Bool)) (w : List α) : accepts (plain B) w ↔ accepts B (tag0 w) :=
  ⟨fun ⟨q, q', hs, r, ha⟩ => ⟨q, q', hs, run_plain1 B r, ha⟩,
   fun ⟨q, q', hs, r, ha⟩ => ⟨q, q', hs, run_plain2 B w q q' r, ha⟩⟩

/-- Büchi–Elgot–Trakhtenbrot: a language of finite words is MSO-definable iff it is recognised by a
  finite automaton -/
theorem buchi (L : List α → Prop) :
    (∃ φ : Fm α, Bnd φ 0 ∧ ∀ w, (sat w (fun _ _ => false) φ ↔ L w)) ↔
    (∃ A : FA α, Good A ∧ ∀ w, (accepts A w ↔ L w)) :=
  ⟨fun ⟨φ, hb, hφ⟩ => match mso_to_fa φ 0 hb with
    | ⟨A, g, hA⟩ => ⟨plain A, ⟨g.st, fun q a q' m h => g.cl q (a, []) q' m h⟩, fun w =>
        (accepts_plain A w).trans (by rw [← extW_zero w (fun _ _ => false)]; exact (hA w _).symm.trans (hφ w))⟩,
   fun ⟨A, g, hA⟩ => ⟨sentence A, bnd_sentence A, fun w => (fa_to_mso g w _).trans (hA w)⟩⟩

end Bu

end Found

#print axioms Found.Bu.firstJ_spec
#print axioms Found.Bu.meta_acc
#print axioms Found.Bu.run_seq
#print axioms Found.Bu.acc_meta
#print axioms Found.Bu.fa_to_mso
#print axioms Found.Bu.bnd_sentence
#print axioms Found.Bu.accepts_plain
#print axioms Found.Bu.buchi
#print axioms Found.Bu.δAt_eq
#print axioms Found.Bu.stAt_eq
#print axioms Found.Bu.accAt_eq
#print axioms Found.Bu.enum_some
#print axioms Found.Bu.bnd_exs
#print axioms Found.Bu.bnd_bigAnd
#print axioms Found.Bu.bnd_pos
#print axioms Found.Bu.bnd_imp
#print axioms Found.Bu.bnd_tt
#print axioms Found.Bu.s2
#print axioms Found.Bu.s3
#print axioms Found.Bu.bnd_first
#print axioms Found.Bu.bnd_last
#print axioms Found.Bu.bnd_succ
#print axioms Found.Bu.extW_zero
#print axioms Found.Bu.run_plain1
#print axioms Found.Bu.run_plain2
