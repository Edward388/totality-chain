/-
  T168, the line AC ⟂ AD. found/ADChoice — in the classical point (choice
  and excluded middle as data), there is a non-determined infinite game on
  Bool (Mycielski–Steinhaus direction: choice refutes determinacy).
  * Plays are sequences of rounds (I's bit, II's bit); a strategy maps the
    opponent's previous bits (for II: and I's current bit) to a bit.
  * Strategies are well-ordered so that every initial segment is smaller
    than the set of strategies (least segment of Zermelo's well-order that
    is not, or the whole order); strategies are compared up to pointwise
    equality, so no extensionality is used.
  * Along this order each strategy receives a fresh play consistent with it
    (fewer earlier plays than plays consistent with it); plays of
    II-strategies form the payoff set A.  No strategy of I wins A and no
    strategy of II wins its complement.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Cardinal
import found.EffectiveK1

namespace Found

namespace ADC

open CP WO Card

abbrev Strat : Type := List Bool → Bool
abbrev Cd : Type := Bool × Strat
abbrev Play : Type := Nat → Bool × Bool

def CEq (c d : Cd) : Prop := c.1 = d.1 ∧ ∀ l, c.2 l = d.2 l
def PEq (p q : Play) : Prop := ∀ k, p k = q k

/-- the first k bits of a sequence, most recent first -/
def pre (y : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => y k :: pre y k

def playI (σ : Strat) (y : Nat → Bool) : Play := fun k => (σ (pre y k), y k)
def playII (τ : Strat) (x : Nat → Bool) : Play := fun k => (x k, τ (pre x (k + 1)))

/-- the play of a tagged strategy against an opponent sequence -/
def playC (c : Cd) (y : Nat → Bool) : Play := cond c.1 (playI c.2 y) (playII c.2 y)

def SEq (a b : Nat → Bool) : Prop := ∀ k, a k = b k

/-- S is small: the bit sequences do not inject into S (up to pointwise equality) -/
def Small (S : Type) : Prop := ¬ ∃ f : (Nat → Bool) → S, ∀ a b, f a = f b → SEq a b

theorem pre_ext {σ τ : Strat} (h : ∀ l, σ l = τ l) (c : Bool) (y : Nat → Bool) :
    PEq (playC (c, σ) y) (playC (c, τ) y) := fun k => by
  cases c with
  | true => show (σ (pre y k), y k) = (τ (pre y k), y k); rw [h]
  | false => show (y k, σ (pre y (k + 1))) = (y k, τ (pre y (k + 1))); rw [h]

/-- the opponent's bits are recovered from the play -/
theorem opp (c : Cd) (y : Nat → Bool) (k : Nat) : cond c.1 (playC c y k).2 (playC c y k).1 = y k := by
  cases h : c.1 with
  | true => show cond true _ _ = y k; show ((cond c.1 (playI c.2 y) (playII c.2 y)) k).2 = y k; rw [h]; rfl
  | false => show ((cond c.1 (playI c.2 y) (playII c.2 y)) k).1 = y k; rw [h]; rfl

/-- a strategy's consistent plays are not covered by a small family -/
theorem fresh (K : Classical') (S : Type) (hS : Small S) (prev : S → Play) (c : Cd) :
    ∃ y : Nat → Bool, ∀ i, ¬ PEq (playC c y) (prev i) := by
  refine dne K _ (fun hn => hS ?_)
  have hall : ∀ y : Nat → Bool, ∃ i, PEq (playC c y) (prev i) := fun y =>
    dne K _ (fun hy => hn ⟨y, fun i hi => hy ⟨i, hi⟩⟩)
  refine ⟨fun y => K.ch _ (hall y), fun a b e k => ?_⟩
  have ha := K.ch_spec _ (hall a)
  have hb := K.ch_spec _ (hall b)
  have e' : K.ch _ (hall a) = K.ch _ (hall b) := e
  rw [e'] at ha
  have hp : playC c a k = playC c b k := (ha k).trans (hb k).symm
  rw [← opp c a k, ← opp c b k, hp]

/-! ## coding strategies by bit sequences -/

def enc : List Bool → Nat
  | [] => 0
  | b :: l => K1.pr (cond b 1 0) (enc l)

def decF : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, m + 1 => ((K1.unpS (m + 1)).1 == 1) :: decF f (K1.unpS (m + 1)).2

theorem len_enc : (l : List Bool) → l.length ≤ enc l
  | [] => Nat.le_refl 0
  | b :: l => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (len_enc l)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (K1.pr_ge (cond b 1 0) (enc l))))

theorem decF_enc : (l : List Bool) → (f : Nat) → l.length ≤ f → decF f (enc l) = l
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | b :: l, f + 1, h => by
    have hpos : 0 < K1.pr (cond b 1 0) (enc l) :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (K1.pr_ge (cond b 1 0) (enc l))
    show decF (f + 1) (K1.pr (cond b 1 0) (enc l)) = b :: l
    match hm : K1.pr (cond b 1 0) (enc l) with
    | 0 => rw [hm] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
    | m + 1 =>
      show ((K1.unpS (m + 1)).1 == 1) :: decF f (K1.unpS (m + 1)).2 = b :: l
      have hm' : K1.pr (cond b 1 0) (enc l) = m + 1 := hm
      rw [← hm', K1.unpS_pr, decF_enc l f (Nat.le_of_succ_le_succ h)]
      cases b <;> rfl

def dec (k : Nat) : List Bool := decF k k

theorem dec_enc (l : List Bool) : dec (enc l) = l := decF_enc l (enc l) (len_enc l)

def code (c : Cd) : Nat → Bool
  | 0 => c.1
  | k + 1 => c.2 (dec k)

theorem code_inj (c d : Cd) (h : SEq (code c) (code d)) : CEq c d :=
  ⟨h 0, fun l => by
    have := h (enc l + 1)
    show c.2 l = d.2 l
    have e1 : code c (enc l + 1) = c.2 l := by show c.2 (dec (enc l)) = c.2 l; rw [dec_enc]
    have e2 : code d (enc l + 1) = d.2 l := by show d.2 (dec (enc l)) = d.2 l; rw [dec_enc]
    rw [← e1, ← e2, this]⟩

/-! ## a well-order of strategies with small initial segments -/

structure Stages where
  St : Type
  lt : St → St → Prop
  wf : WellFounded lt
  tri : ∀ a b, lt a b ∨ a = b ∨ lt b a
  st : Cd → St
  st_inj : ∀ c d, st c = st d → CEq c d
  small : ∀ ξ, Small {η // lt η ξ}

theorem triLt (K : Classical') (x y : Cd) : Lt' K x y ∨ x = y ∨ Lt' K y x :=
  (le_total K x y).elim
    (fun h => (K.lem (Le K y x)).elim (fun h' => Or.inr (Or.inl (le_antisymm K x y h h'))) (fun h' => Or.inl ⟨h, h'⟩))
    (fun h => (K.lem (Le K x y)).elim (fun h' => Or.inr (Or.inl (le_antisymm K x y h' h))) (fun h' => Or.inr (Or.inr ⟨h, h'⟩)))

theorem stages (K : Classical') : Nonempty Stages :=
  (K.lem (∃ ξ : Cd, ¬ Small {η // Lt' K η ξ})).elim
    (fun hb => match least K (fun ξ : Cd => ¬ Small {η // Lt' K η ξ}) hb with
      | ⟨ξ0, hbig, hmin⟩ =>
        match dne K _ hbig with
        | ⟨g, hg⟩ => ⟨{
            St := {η : Cd // Lt' K η ξ0}
            lt := fun a b => Lt' K a.val b.val
            wf := InvImage.wf (fun a : {η : Cd // Lt' K η ξ0} => a.val) (wf K Cd)
            tri := fun a b => (triLt K a.val b.val).elim Or.inl
              (fun h => h.elim (fun e => Or.inr (Or.inl (Subtype.ext e))) (fun h => Or.inr (Or.inr h)))
            st := fun c => g (code c)
            st_inj := fun c d e => code_inj c d (hg _ _ e)
            small := fun ξ ⟨f, hf⟩ => ξ.property.2 (hmin ξ.val (fun hs => hs
                ⟨fun a => ⟨(f a).val.val, (f a).property⟩, fun a b e => hf a b (Subtype.ext (Subtype.ext
                  (by have e' := congrArg Subtype.val e; exact e')))⟩)) }⟩)
    (fun hn => ⟨{
        St := Cd
        lt := Lt' K
        wf := wf K Cd
        tri := triLt K
        st := fun c => c
        st_inj := fun c d e => e ▸ ⟨rfl, fun _ => rfl⟩
        small := fun ξ => dne K _ (fun h => hn ⟨ξ, h⟩) }⟩)

/-! ## the diagonal construction -/

section Diag

variable (K : Classical') (S : Stages)

include K in
theorem code_ex (η : S.St) : ∃ c : Cd, (∃ c', S.st c' = η) → S.st c = η :=
  (K.lem (∃ c', S.st c' = η)).elim (fun ⟨c, h⟩ => ⟨c, fun _ => h⟩) (fun hn => ⟨(true, fun _ => true), fun h => (hn h).elim⟩)

/-- the strategy handled at stage η -/
def stCode (η : S.St) : Cd := K.ch _ (code_ex K S η)

def stepP (η : S.St) (rec : ∀ η', S.lt η' η → Play) : Play :=
  playC (stCode K S η) (K.ch (fun y => ∀ i : {η' // S.lt η' η}, ¬ PEq (playC (stCode K S η) y) (rec i.val i.property))
    (fresh K _ (S.small η) (fun i => rec i.val i.property) _))

/-- the plays chosen along the well-order -/
def plays : S.St → Play := S.wf.fix (stepP K S)

theorem plays_eq (η : S.St) : plays K S η = stepP K S η (fun η' _ => plays K S η') := S.wf.fix_eq _ η

theorem opp_seq (η : S.St) : ∃ y, plays K S η = playC (stCode K S η) y ∧
    ∀ η', S.lt η' η → ¬ PEq (playC (stCode K S η) y) (plays K S η') := by
  rw [plays_eq]
  exact ⟨_, rfl, fun η' h => K.ch_spec (fun y => ∀ i : {η' // S.lt η' η}, ¬ PEq (playC (stCode K S η) y) (plays K S i.val))
    (fresh K _ (S.small η) (fun i => plays K S i.val) _) ⟨η', h⟩⟩

theorem peq_symm {p q : Play} (h : PEq p q) : PEq q p := fun k => (h k).symm
theorem peq_trans {p q r : Play} (h : PEq p q) (h' : PEq q r) : PEq p r := fun k => (h k).trans (h' k)

theorem fresh_later (η η' : S.St) (h : S.lt η' η) : ¬ PEq (plays K S η) (plays K S η') :=
  match opp_seq K S η with
  | ⟨_, e, hn⟩ => by rw [e]; exact hn η' h

theorem distinct (η η' : S.St) (ne : η ≠ η') : ¬ PEq (plays K S η) (plays K S η') := fun hp =>
  (S.tri η η').elim (fun h => fresh_later K S η' η h (peq_symm hp))
    (fun h => h.elim (fun e => ne e) (fun h => fresh_later K S η η' h hp))

theorem stCode_of (c : Cd) : CEq (stCode K S (S.st c)) c :=
  S.st_inj _ _ (K.ch_spec _ (code_ex K S (S.st c)) ⟨c, rfl⟩)

/-- the payoff set: plays (up to pointwise equality) chosen for strategies of player II -/
def A (q : Play) : Prop := ∃ η, (stCode K S η).1 = false ∧ PEq q (plays K S η)

theorem playC_ceq {c d : Cd} (h : CEq c d) (y : Nat → Bool) : PEq (playC c y) (playC d y) := by
  have e : c = (d.1, c.2) := by
    cases c with
    | mk a b => cases h.1; rfl
  rw [e]
  exact pre_ext h.2 d.1 y

end Diag

/-- with choice, the game with payoff A is not determined:
  no strategy of I wins A, and no strategy of II wins the complement of A -/
theorem not_determined (K : Classical') : ∃ A : Play → Prop,
    (∀ σ : Strat, ∃ y, ¬ A (playI σ y)) ∧ (∀ τ : Strat, ∃ x, A (playII τ x)) :=
  match stages K with
  | ⟨S⟩ => ⟨A K S,
    fun σ => match opp_seq K S (S.st (true, σ)) with
      | ⟨y, e, _⟩ => ⟨y, fun ⟨η', tag, hq⟩ => by
          have hc := stCode_of K S (true, σ)
          have p1 : PEq (playI σ y) (plays K S (S.st (true, σ))) := by
            rw [e]; exact peq_symm (playC_ceq hc y)
          refine distinct K S (S.st (true, σ)) η' (fun eq => ?_) (peq_trans (peq_symm p1) hq)
          rw [← eq] at tag
          exact Bool.noConfusion (hc.1.symm.trans tag)⟩,
    fun τ => match opp_seq K S (S.st (false, τ)) with
      | ⟨x, e, _⟩ => ⟨x, S.st (false, τ), (stCode_of K S (false, τ)).1, by
          rw [e]; exact peq_symm (playC_ceq (stCode_of K S (false, τ)) x)⟩⟩

end ADC

end Found

#print axioms Found.ADC.fresh
#print axioms Found.ADC.dec_enc
#print axioms Found.ADC.code_inj
#print axioms Found.ADC.stages
#print axioms Found.ADC.distinct
#print axioms Found.ADC.not_determined
#print axioms Found.ADC.pre_ext
#print axioms Found.ADC.opp
#print axioms Found.ADC.len_enc
#print axioms Found.ADC.decF_enc
#print axioms Found.ADC.triLt
#print axioms Found.ADC.code_ex
#print axioms Found.ADC.plays_eq
#print axioms Found.ADC.opp_seq
#print axioms Found.ADC.peq_symm
#print axioms Found.ADC.peq_trans
#print axioms Found.ADC.fresh_later
#print axioms Found.ADC.stCode_of
#print axioms Found.ADC.playC_ceq
