/-
  T201 line, converse. found/MereoBack — Tarski: classical extensional
  mereology (partial order, strong supplementation, fusions of inhabited
  families) with an added bottom element is a complete Boolean algebra
  (the structure CBA of found/MereoCBA), in the classical point.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.MereoCBA

namespace Found

namespace MB

open CP MCBA

structure CEM where
  E : Type
  P : E → E → Prop
  refl : ∀ x, P x x
  trans : ∀ {x y z}, P x y → P y z → P x z
  antisymm : ∀ {x y}, P x y → P y x → x = y
  /-- strong supplementation -/
  ssp : ∀ x y, (∀ z, P z x → ∃ w, P w z ∧ P w y) → P x y
  fus : (S : E → Prop) → (∃ x, S x) → E
  fus_ub : ∀ S h x, S x → P x (fus S h)
  fus_least : ∀ S h y, (∀ x, S x → P x y) → P (fus S h) y
  /-- fusion in the overlap sense: what overlaps the fusion overlaps a member -/
  fus_ov : ∀ S h y, (∃ w, P w y ∧ P w (fus S h)) → ∃ x, S x ∧ ∃ w, P w y ∧ P w x

variable (K : Classical') (M : CEM)

/-- the order on E with a bottom added -/
def Le : Option M.E → Option M.E → Prop
  | none, _ => True
  | some _, none => False
  | some x, some y => M.P x y

theorem le_refl (a : Option M.E) : Le M a a := by cases a with | none => trivial | some x => exact M.refl x

theorem le_trans {a b c : Option M.E} (h1 : Le M a b) (h2 : Le M b c) : Le M a c := by
  cases a with
  | none => trivial
  | some x => cases b with
    | none => exact h1.elim
    | some y => cases c with
      | none => exact h2.elim
      | some z => exact M.trans h1 h2

theorem le_antisymm {a b : Option M.E} (h1 : Le M a b) (h2 : Le M b a) : a = b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some _ => exact h2.elim
  | some x => cases b with
    | none => exact h1.elim
    | some y => exact congrArg some (M.antisymm h1 h2)

def IsSup (S : Option M.E → Prop) (o : Option M.E) : Prop :=
  (∀ a, S a → Le M a o) ∧ (∀ c, (∀ a, S a → Le M a c) → Le M o c)

include K in
theorem sup_ex (S : Option M.E → Prop) : ∃ o, IsSup M S o :=
  (K.lem (∃ x, S (some x))).elim
    (fun h => ⟨some (M.fus (fun x => S (some x)) h),
      fun a ha => by
        cases a with
        | none => trivial
        | some x => exact M.fus_ub _ h x ha,
      fun c hc => by
        cases c with
        | none => match h with | ⟨x, hx⟩ => exact (hc (some x) hx).elim
        | some y => exact M.fus_least _ h y (fun x hx => hc (some x) hx)⟩)
    (fun hn => ⟨none, fun a ha => by
        cases a with
        | none => trivial
        | some x => exact (hn ⟨x, ha⟩).elim,
      fun _ _ => trivial⟩)

/-- suprema, chosen -/
def sup (S : Option M.E → Prop) : Option M.E := K.ch (IsSup M S) (sup_ex K M S)

theorem sup_spec (S : Option M.E → Prop) : IsSup M S (sup K M S) := K.ch_spec (IsSup M S) (sup_ex K M S)

def bot : Option M.E := none
def top : Option M.E := sup K M (fun _ => True)
def join (a b : Option M.E) : Option M.E := sup K M (fun c => c = a ∨ c = b)
def meet (a b : Option M.E) : Option M.E := sup K M (fun c => Le M c a ∧ Le M c b)
def neg (a : Option M.E) : Option M.E := sup K M (fun c => Le M (meet K M c a) none)

def isS : Option M.E → Bool
  | some _ => true
  | none => false

theorem some_ne (x : M.E) : (some x : Option M.E) ≠ none := fun e => Bool.noConfusion (congrArg (isS M) e)

def Ov (a b : Option M.E) : Prop := ∃ w, w ≠ none ∧ Le M w a ∧ Le M w b

theorem ne_none_some {w : Option M.E} (h : w ≠ none) : ∃ x, w = some x := by
  cases w with
  | none => exact (h rfl).elim
  | some x => exact ⟨x, rfl⟩

/-- strong supplementation, lifted -/
theorem ssp' (a b : Option M.E) (h : ∀ z, z ≠ none → Le M z a → Ov M z b) : Le M a b := by
  cases a with
  | none => trivial
  | some x =>
    cases b with
    | none =>
      match h (some x) (some_ne M x) (M.refl x) with
      | ⟨w, hw, _, hwb⟩ => match ne_none_some M hw with
        | ⟨w', e⟩ => rw [e] at hwb; exact hwb.elim
    | some y =>
      exact M.ssp x y (fun z hz => match h (some z) (some_ne M z) hz with
        | ⟨w, hw, h1, h2⟩ => match ne_none_some M hw with
          | ⟨w', e⟩ => by rw [e] at h1 h2; exact ⟨w', h1, h2⟩)

/-- overlapping a supremum means overlapping a member -/
theorem ov_sup (S : Option M.E → Prop) (z : Option M.E) (hz : Ov M z (sup K M S)) : ∃ c, S c ∧ Ov M z c := by
  refine dne K _ (fun hn => ?_)
  rcases K.lem (∃ x, S (some x)) with hinh | hno
  · have e : sup K M S = some (M.fus (fun x => S (some x)) hinh) := by
      refine le_antisymm M ((sup_spec K M S).2 _ (fun a ha => ?_)) ?_
      · cases a with
        | none => trivial
        | some x => exact M.fus_ub _ hinh x ha
      · cases h : sup K M S with
        | none =>
          match hinh with
          | ⟨x, hx⟩ => have := (sup_spec K M S).1 (some x) hx; rw [h] at this; exact this.elim
        | some y => exact M.fus_least _ hinh y (fun x hx => by
            have := (sup_spec K M S).1 (some x) hx; rw [h] at this; exact this)
    rw [e] at hz
    match hz with
    | ⟨w, hw, h1, h2⟩ => match ne_none_some M hw with
      | ⟨w', ew⟩ =>
        rw [ew] at h1 h2
        cases z with
        | none => exact h1.elim
        | some z' =>
          match M.fus_ov _ hinh z' ⟨w', h1, h2⟩ with
          | ⟨x, hx, w2, hw1, hw2⟩ => exact hn ⟨some x, hx, some w2, some_ne M w2, hw1, hw2⟩
  · match hz with
    | ⟨w, hw, _, h2⟩ =>
      have hle : Le M (sup K M S) none := (sup_spec K M S).2 none (fun a ha => by
        cases a with
        | none => trivial
        | some x => exact (hno ⟨x, ha⟩).elim)
      match ne_none_some M hw with
      | ⟨w', ew⟩ => rw [ew] at h2; exact (le_trans M h2 hle).elim

theorem meet_l (a b : Option M.E) : Le M (meet K M a b) a := (sup_spec K M _).2 a (fun _ h => h.1)
theorem meet_r (a b : Option M.E) : Le M (meet K M a b) b := (sup_spec K M _).2 b (fun _ h => h.2)
theorem meet_univ {a b c : Option M.E} (h1 : Le M c a) (h2 : Le M c b) : Le M c (meet K M a b) :=
  (sup_spec K M _).1 c ⟨h1, h2⟩
theorem join_l (a b : Option M.E) : Le M a (join K M a b) := (sup_spec K M _).1 a (Or.inl rfl)
theorem join_r (a b : Option M.E) : Le M b (join K M a b) := (sup_spec K M _).1 b (Or.inr rfl)
theorem join_univ {a b c : Option M.E} (h1 : Le M a c) (h2 : Le M b c) : Le M (join K M a b) c :=
  (sup_spec K M _).2 c (fun _ hx => hx.elim (fun e => e ▸ h1) (fun e => e ▸ h2))

theorem ov_self (z : Option M.E) (hz : z ≠ none) : Ov M z z := ⟨z, hz, le_refl M z, le_refl M z⟩

theorem ov_mono {z a b : Option M.E} (h : Ov M z a) (hab : Le M a b) : Ov M z b :=
  match h with | ⟨w, hw, h1, h2⟩ => ⟨w, hw, h1, le_trans M h2 hab⟩

theorem meet_neg (a : Option M.E) : Le M (meet K M a (neg K M a)) none := by
  refine dne K _ (fun hn => ?_)
  have hm : meet K M a (neg K M a) ≠ none := fun e => hn (by rw [e]; trivial)
  have hov : Ov M (meet K M a (neg K M a)) (neg K M a) := ov_mono M (ov_self M _ hm) (meet_r K M _ _)
  match ov_sup K M _ _ hov with
  | ⟨c, hc, w, hw, h1, h2⟩ =>
    exact hw (le_antisymm M (le_trans M (meet_univ K M h2 (le_trans M h1 (meet_l K M _ _))) hc) trivial)

theorem join_neg (a : Option M.E) : Le M (top K M) (join K M a (neg K M a)) := by
  refine ssp' M _ _ (fun z hz _ => ?_)
  rcases K.lem (Ov M z a) with ho | hno
  · exact ov_mono M ho (join_l K M _ _)
  · have hzn : Le M z (neg K M a) := (sup_spec K M _).1 z (dne K _ (fun hm => hno
      ⟨meet K M z a, fun e => hm (by rw [e]; trivial), meet_l K M _ _, meet_r K M _ _⟩))
    exact ov_mono M (ov_self M z hz) (le_trans M hzn (join_r K M _ _))

theorem distrib (a b c : Option M.E) :
    Le M (meet K M a (join K M b c)) (join K M (meet K M a b) (meet K M a c)) := by
  refine ssp' M _ _ (fun z hz hzl => ?_)
  have hza : Le M z a := le_trans M hzl (meet_l K M _ _)
  have hzj : Le M z (join K M b c) := le_trans M hzl (meet_r K M _ _)
  match ov_sup K M _ z (ov_mono M (ov_self M z hz) hzj) with
  | ⟨d, hd, w, hw, h1, h2⟩ =>
    have hwa : Le M w a := le_trans M h1 hza
    exact hd.elim
      (fun e => ⟨w, hw, h1, le_trans M (meet_univ K M hwa (e ▸ h2)) (join_l K M _ _)⟩)
      (fun e => ⟨w, hw, h1, le_trans M (meet_univ K M hwa (e ▸ h2)) (join_r K M _ _)⟩)

/-- Tarski: classical extensional mereology plus a bottom is a complete Boolean algebra -/
def toCBA : CBA where
  car := Option M.E
  le := Le M
  refl := le_refl M
  trans := le_trans M
  antisymm := le_antisymm M
  bot := none
  top := top K M
  meet := meet K M
  join := join K M
  neg := neg K M
  bot_le _ := trivial
  meet_l := meet_l K M
  meet_r := meet_r K M
  meet_univ := meet_univ K M
  join_l := join_l K M
  join_r := join_r K M
  join_univ := join_univ K M
  distrib := distrib K M
  meet_neg := meet_neg K M
  join_neg := join_neg K M
  le_top a := (sup_spec K M _).1 a trivial
  sup := sup K M
  sup_ub S a h := (sup_spec K M S).1 a h
  sup_least S c h := (sup_spec K M S).2 c h

end MB

end Found

#print axioms Found.MB.ov_sup
#print axioms Found.MB.toCBA
#print axioms Found.MB.le_refl
#print axioms Found.MB.le_trans
#print axioms Found.MB.le_antisymm
#print axioms Found.MB.sup_ex
#print axioms Found.MB.sup_spec
#print axioms Found.MB.some_ne
#print axioms Found.MB.ne_none_some
#print axioms Found.MB.ssp'
#print axioms Found.MB.meet_l
#print axioms Found.MB.meet_r
#print axioms Found.MB.meet_univ
#print axioms Found.MB.join_l
#print axioms Found.MB.join_r
#print axioms Found.MB.join_univ
#print axioms Found.MB.ov_self
#print axioms Found.MB.ov_mono
#print axioms Found.MB.meet_neg
#print axioms Found.MB.join_neg
#print axioms Found.MB.distrib
