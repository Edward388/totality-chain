/-
  T330 piece 961. found/Pnp961 -- the first wrong record of a log (route (a)-2, route R1: every log
  either is Valid for the program up to T records, or has a first record s0 that is the first to
  fail: its pc is not a place of the program below w, or its pc is not the next pc of the record
  before; so the rejection lemmas of the pc stage cover every log).

  inth_split: inthI P pc = some ins gives P = p1 ++ ins :: p2 with |p1| = pc; inth_none: if
  inthI P pc = none there is no such split. InP lg P w s says record s is at a place of P below w.
  log_cases: Valid lg P w T, or some s0 < T with Valid up to s0 and record s0 not InP, or some
  s0 + 1 < T with Valid up to s0 + 1 and the transition from s0 to s0 + 1 wrong.
    * InP, TrOk, Fails; inth_split, inth_none, inP_dec, valid_mono, app_cons_inj, tr_dec, valid_snoc,
      valid_zero, valid_one, log_cases.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp885
import found.Pnp765

namespace Found.Pnp961

open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp885 (Valid)

theorem inth_split : forall (P : List IIns) (pc : Nat) (ins : IIns), inthI P pc = some ins ->
    Exists fun p1 : List IIns => Exists fun p2 : List IIns => P = p1 ++ ins :: p2 /\ p1.length = pc
  | [], _, _, h => by cases h
  | a :: P, 0, ins, h => by
    have e : some a = some ins := h
    cases e
    exact ⟨[], P, rfl, rfl⟩
  | a :: P, pc + 1, ins, h => by
    obtain ⟨p1, p2, e, l⟩ := inth_split P pc ins h
    refine ⟨a :: p1, p2, ?_, ?_⟩
    · rw [e]; rfl
    · show p1.length + 1 = pc + 1
      rw [l]

theorem inth_none : forall (P : List IIns) (pc : Nat), inthI P pc = none ->
    forall (p1 : List IIns) (ins : IIns) (p2 : List IIns), P = p1 ++ ins :: p2 -> p1.length = pc -> False
  | [], _, _, p1, ins, p2, e, _ => by
    cases p1 with
    | nil => cases e
    | cons _ _ => cases e
  | _ :: _, 0, h, p1, _, _, _, l => by
    cases p1 with
    | nil => cases h
    | cons _ _ => cases l
  | a :: P, pc + 1, h, p1, ins, p2, e, l => by
    cases p1 with
    | nil => cases l
    | cons b p1 =>
      have e2 : P = p1 ++ ins :: p2 := (List.cons.inj e).2
      exact inth_none P pc h p1 ins p2 e2 (Nat.succ.inj l)

/-- Record s is at a place of the program below w. -/
def InP (lg : Nat -> Ev) (P : List IIns) (w s : Nat) : Prop :=
  Exists fun p1 : List IIns => Exists fun ins : IIns => Exists fun p2 : List IIns => Exists fun mm : Nat =>
    P = p1 ++ ins :: p2 /\ (lg s).pc = p1.length /\ w = (lg s).pc + mm /\ (lg s).pc < w

theorem inP_dec (lg : Nat -> Ev) (P : List IIns) (w s : Nat) : InP lg P w s \/ (InP lg P w s -> False) := by
  cases Nat.lt_or_ge (lg s).pc w with
  | inr ge => exact Or.inr (fun ⟨_, _, _, _, _, _, _, lt⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt ge))
  | inl lt =>
    cases e : inthI P (lg s).pc with
    | none => exact Or.inr (fun ⟨p1, ins, p2, _, hP, hl, _, _⟩ => inth_none P _ e p1 ins p2 hP hl.symm)
    | some ins =>
      obtain ⟨p1, p2, hP, hl⟩ := inth_split P _ ins e
      obtain ⟨mm, hm⟩ := Found.Pnp765.le_ex _ _ (Nat.le_of_lt lt)
      exact Or.inl ⟨p1, ins, p2, mm, hP, hl.symm, hm, lt⟩

theorem valid_mono (lg : Nat -> Ev) (P : List IIns) (w T : Nat) (h : Valid lg P w (T + 1)) : Valid lg P w T :=
  fun s hs => match h s (Nat.lt_succ_of_lt hs) with
    | ⟨p1, ins, p2, mm, a, b, c, d, f⟩ => ⟨p1, ins, p2, mm, a, b, c, d, fun hs1 => f (Nat.lt_succ_of_lt hs1)⟩

/-- Ok-transition from record s to record s + 1 given the split at s. -/
def TrOk (lg : Nat -> Ev) (P : List IIns) (s : Nat) : Prop :=
  forall (p1 : List IIns) (ins : IIns) (p2 : List IIns), P = p1 ++ ins :: p2 -> (lg s).pc = p1.length ->
    (lg (s + 1)).pc = nextPc (lg s).pc (lg s).out (some ins)

theorem app_cons_inj : forall (p1 q1 : List IIns) (a b : IIns) (p2 q2 : List IIns),
    p1 ++ a :: p2 = q1 ++ b :: q2 -> p1.length = q1.length -> a = b
  | [], [], _, _, _, _, e, _ => (List.cons.inj e).1
  | [], _ :: _, _, _, _, _, _, l => by cases l
  | _ :: _, [], _, _, _, _, _, l => by cases l
  | x :: p1, y :: q1, a, b, p2, q2, e, l => by
    have e2 : p1 ++ a :: p2 = q1 ++ b :: q2 := (List.cons.inj e).2
    exact app_cons_inj p1 q1 a b p2 q2 e2 (Nat.succ.inj l)

theorem tr_dec (lg : Nat -> Ev) (P : List IIns) (w s : Nat) (hI : InP lg P w s) : TrOk lg P s \/ (TrOk lg P s -> False) := by
  obtain ⟨p1, ins, p2, _, hP, hl, _, _⟩ := hI
  cases Nat.decEq (lg (s + 1)).pc (nextPc (lg s).pc (lg s).out (some ins)) with
  | isTrue e =>
    refine Or.inl (fun q1 b q2 hQ hl2 => ?_)
    have ab : ins = b := app_cons_inj p1 q1 ins b p2 q2 (hP.symm.trans hQ) (hl.symm.trans hl2)
    rw [← ab]; exact e
  | isFalse ne => exact Or.inr (fun f => ne (f p1 ins p2 hP hl))

theorem valid_snoc (lg : Nat -> Ev) (P : List IIns) (w s : Nat) (hV : Valid lg P w (s + 1)) (hI : InP lg P w (s + 1))
    (hT : TrOk lg P s) : Valid lg P w (s + 2) := fun u hu => by
  cases Nat.lt_or_ge u (s + 1) with
  | inl lt =>
    obtain ⟨p1, ins, p2, mm, a, b, c, d, f⟩ := hV u lt
    refine ⟨p1, ins, p2, mm, a, b, c, d, fun _ => ?_⟩
    cases Nat.lt_or_ge (u + 1) (s + 1) with
    | inl l2 => exact f l2
    | inr g2 =>
      have us : u = s := Nat.le_antisymm (Nat.le_of_lt_succ lt) (Nat.le_of_succ_le_succ g2)
      rw [us] at b
      rw [us]; exact hT p1 ins p2 a b
  | inr ge =>
    have us : u = s + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hu) ge
    obtain ⟨p1, ins, p2, mm, a, b, c, d⟩ := hI
    refine ⟨p1, ins, p2, mm, a, ?_, ?_, ?_, fun h2 => ?_⟩
    · rw [us]; exact b
    · rw [us]; exact c
    · rw [us]; exact d
    · rw [us] at h2; exact absurd h2 (Nat.lt_irrefl _)

theorem valid_zero (lg : Nat -> Ev) (P : List IIns) (w : Nat) : Valid lg P w 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem valid_one (lg : Nat -> Ev) (P : List IIns) (w : Nat) (hI : InP lg P w 0) : Valid lg P w 1 := fun u hu => by
  have u0 : u = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hu) (Nat.zero_le u)
  obtain ⟨p1, ins, p2, mm, a, b, c, d⟩ := hI
  refine ⟨p1, ins, p2, mm, a, ?_, ?_, ?_, fun h2 => ?_⟩
  · rw [u0]; exact b
  · rw [u0]; exact c
  · rw [u0]; exact d
  · rw [u0] at h2; exact absurd h2 (Nat.lt_irrefl _)

/-- How a log can fail: a record not at a place, or a wrong transition. -/
def Fails (lg : Nat -> Ev) (P : List IIns) (w T : Nat) : Prop :=
  (Exists fun s0 => s0 < T /\ Valid lg P w s0 /\ (InP lg P w s0 -> False)) \/
    (Exists fun s0 => s0 + 1 < T /\ Valid lg P w (s0 + 1) /\ InP lg P w (s0 + 1) /\ (TrOk lg P s0 -> False))

theorem log_cases (lg : Nat -> Ev) (P : List IIns) (w : Nat) : forall T : Nat, Valid lg P w T \/ Fails lg P w T
  | 0 => Or.inl (valid_zero lg P w)
  | 1 => by
    cases inP_dec lg P w 0 with
    | inl h => exact Or.inl (valid_one lg P w h)
    | inr h => exact Or.inr (Or.inl ⟨0, Nat.zero_lt_succ 0, valid_zero lg P w, h⟩)
  | s + 2 => by
    cases log_cases lg P w (s + 1) with
    | inr hF =>
      refine Or.inr ?_
      cases hF with
      | inl h =>
        obtain ⟨s0, a, b, c⟩ := h
        exact Or.inl ⟨s0, Nat.lt_succ_of_lt a, b, c⟩
      | inr h =>
        obtain ⟨s0, a, b, c, d⟩ := h
        exact Or.inr ⟨s0, Nat.lt_succ_of_lt a, b, c, d⟩
    | inl hV =>
      cases inP_dec lg P w (s + 1) with
      | inr hn => exact Or.inr (Or.inl ⟨s + 1, Nat.lt_succ_self _, hV, hn⟩)
      | inl hI =>
        obtain ⟨p1, ins, p2, mm, a, b, _, _, _⟩ := hV s (Nat.lt_succ_self s)
        have hIs : InP lg P w s := match hV s (Nat.lt_succ_self s) with
          | ⟨p1, ins, p2, mm, a, b, c, d, _⟩ => ⟨p1, ins, p2, mm, a, b, c, d⟩
        cases tr_dec lg P w s hIs with
        | inl hT => exact Or.inl (valid_snoc lg P w s hV hI hT)
        | inr hn => exact Or.inr (Or.inr ⟨s, Nat.lt_succ_self _, hV, hI, hn⟩)

end Found.Pnp961

#print axioms Found.Pnp961.inth_split
#print axioms Found.Pnp961.inth_none
#print axioms Found.Pnp961.inP_dec
#print axioms Found.Pnp961.valid_mono
#print axioms Found.Pnp961.app_cons_inj
#print axioms Found.Pnp961.tr_dec
#print axioms Found.Pnp961.valid_snoc
#print axioms Found.Pnp961.valid_zero
#print axioms Found.Pnp961.valid_one
#print axioms Found.Pnp961.log_cases
