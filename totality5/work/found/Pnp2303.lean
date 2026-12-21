/-
  T330 piece 2303. found/Pnp2303 -- the check of one stack as height-annotated per-level automata (cell 3, (S1'):
  the step towards a local check of a run).

  run1 s ops replays one stack (top first) along a list of operations (push b, pop with a recorded outcome, skip) and
  fails when a pop does not see the recorded outcome; this is the one-register check of Pnp2300. ann annotates every
  operation with the stack height before it. hOK checks the heights locally (a pop that sees nothing happens exactly
  at height 0). For each level l, chkL l is a one-state automaton over the annotated list: a push at height l writes
  level l, a pop at height l + 1 must read the bit last written at level l and clears it. Then (stack_local)
  run1 s ops holds exactly when the heights are right and every level automaton accepts, started from the bit at
  level l of s (bottom first). Each level automaton only looks at the events of its own level, so after sorting the
  events by (level, time) every check compares neighbours.
    * Op, run1, ann, hOK, chkL, nthO, revB, nth_snoc, len_revB, nth_len, stack_local.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2300

namespace Found.Pnp2303

set_option autoImplicit false

open Found.Pnp2300 (obs tl beqO beqO_eq beqO_self)

inductive Op where
  | psh : Bool -> Op
  | pp : Option Bool -> Op
  | sk : Op

/-- One stack (top first) along the operations. -/
def run1 : List Bool -> List Op -> Bool
  | _, [] => true
  | s, .psh b :: t => run1 (b :: s) t
  | s, .pp o :: t => match beqO (obs s) o with
    | true => run1 (tl s) t
    | false => false
  | s, .sk :: t => run1 s t

/-- Every operation with the stack height before it. -/
def ann : Nat -> List Op -> List (Op × Nat)
  | _, [] => []
  | h, .psh b :: t => (.psh b, h) :: ann (h + 1) t
  | h, .pp none :: t => (.pp none, h) :: ann h t
  | h, .pp (some b) :: t => (.pp (some b), h) :: ann (Nat.pred h) t
  | h, .sk :: t => (.sk, h) :: ann h t

def hOK : List (Op × Nat) -> Bool
  | [] => true
  | (.pp none, h) :: t => Nat.beq h 0 && hOK t
  | (.pp (some _), h) :: t => (!(Nat.beq h 0)) && hOK t
  | (.psh _, _) :: t => hOK t
  | (.sk, _) :: t => hOK t

/-- The automaton of level l. -/
def chkL (l : Nat) : Option Bool -> List (Op × Nat) -> Bool
  | _, [] => true
  | cur, (.psh b, h) :: t => match Nat.beq h l with
    | true => chkL l (some b) t
    | false => chkL l cur t
  | cur, (.pp (some b), h) :: t => match Nat.beq h (l + 1) with
    | true => beqO cur (some b) && chkL l none t
    | false => chkL l cur t
  | cur, (.pp none, _) :: t => chkL l cur t
  | cur, (.sk, _) :: t => chkL l cur t

def nthO : List Bool -> Nat -> Option Bool
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: u, k + 1 => nthO u k

def revB : List Bool -> List Bool
  | [] => []
  | b :: s => revB s ++ [b]

theorem nth_snoc (b : Bool) : forall (u : List Bool) (l : Nat),
    nthO (u ++ [b]) l = (match Nat.beq l u.length with | true => some b | false => nthO u l)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: u, k + 1 => nth_snoc b u k

theorem len_revB : forall s : List Bool, (revB s).length = s.length
  | [] => rfl
  | b :: s => by
    show (revB s ++ [b]).length = s.length + 1
    rw [Found.Owf140.lenB_app, len_revB s]
    rfl

theorem nth_len : forall u : List Bool, nthO u u.length = none
  | [] => rfl
  | _ :: u => nth_len u

theorem and_true_iff (a b : Bool) : Iff ((a && b) = true) (a = true /\ b = true) := by
  cases a with
  | true => exact Iff.intro (fun h => And.intro rfl h) (fun h => h.2)
  | false => exact Iff.intro (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h.1)

/-- One stack check is the height check and the level automata. -/
theorem stack_local : forall (ops : List Op) (s : List Bool),
    Iff (run1 s ops = true)
      (hOK (ann s.length ops) = true /\ forall l, chkL l (nthO (revB s) l) (ann s.length ops) = true)
  | [], _ => Iff.intro (fun _ => And.intro rfl (fun _ => rfl)) (fun _ => rfl)
  | .sk :: t, s => stack_local t s
  | .psh b :: t, s => by
    have ih := stack_local t (b :: s)
    have e : forall l, chkL l (nthO (revB s) l) (ann s.length (.psh b :: t)) =
        chkL l (nthO (revB (b :: s)) l) (ann (b :: s).length t) := fun l => by
      show (match Nat.beq s.length l with
        | true => chkL l (some b) (ann (s.length + 1) t)
        | false => chkL l (nthO (revB s) l) (ann (s.length + 1) t)) = chkL l (nthO (revB s ++ [b]) l) (ann (s.length + 1) t)
      rw [nth_snoc b (revB s) l, len_revB]
      cases h1 : Nat.beq s.length l with
      | true =>
        have h2 : Nat.beq l s.length = true := by rw [Found.Pnp2300.beq_eq _ _ h1]; exact Found.Pnp2281.beq_self l
        rw [h2]
      | false =>
        have h2 : Nat.beq l s.length = false := by
          cases h3 : Nat.beq l s.length with
          | false => rfl
          | true =>
            rw [Found.Pnp2300.beq_eq _ _ h3, Found.Pnp2281.beq_self] at h1
            exact Bool.noConfusion h1
        rw [h2]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    · have ⟨h1, h2⟩ := ih.mp h
      exact And.intro h1 (fun l => (e l).trans (h2 l))
    · exact ih.mpr (And.intro h.1 (fun l => (e l).symm.trans (h.2 l)))
  | .pp none :: t, [] => by
    have ih := stack_local t []
    exact Iff.intro (fun h => ih.mp h) (fun h => ih.mpr h)
  | .pp none :: t, c :: s0 => by
    refine Iff.intro (fun h => by cases h) (fun h => ?_)
    have h1 : (Nat.beq (s0.length + 1) 0 && hOK (ann (s0.length + 1) t)) = true := h.1
    cases h1
  | .pp (some b) :: t, [] => by
    refine Iff.intro (fun h => by cases h) (fun h => ?_)
    have h1 : ((!(Nat.beq 0 0)) && hOK (ann 0 t)) = true := h.1
    cases h1
  | .pp (some b) :: t, c :: s0 => by
    have ih := stack_local t s0
    have hr : run1 (c :: s0) (.pp (some b) :: t) = (beqO (some c) (some b) && run1 s0 t) := by
      show (match beqO (some c) (some b) with | true => run1 s0 t | false => false) = _
      cases beqO (some c) (some b) with
      | true => rfl
      | false => rfl
    have hh : hOK (ann (c :: s0).length (.pp (some b) :: t)) = hOK (ann s0.length t) := rfl
    have hl : forall l, chkL l (nthO (revB (c :: s0)) l) (ann (c :: s0).length (.pp (some b) :: t)) =
        (match Nat.beq l s0.length with
          | true => beqO (some c) (some b) && chkL l (nthO (revB s0) l) (ann s0.length t)
          | false => chkL l (nthO (revB s0) l) (ann s0.length t)) := fun l => by
      show (match Nat.beq (s0.length + 1) (l + 1) with
        | true => beqO (nthO (revB s0 ++ [c]) l) (some b) && chkL l none (ann s0.length t)
        | false => chkL l (nthO (revB s0 ++ [c]) l) (ann s0.length t)) = _
      rw [nth_snoc c (revB s0) l, len_revB]
      cases h1 : Nat.beq l s0.length with
      | true =>
        have e := Found.Pnp2300.beq_eq _ _ h1
        have h2 : Nat.beq (s0.length + 1) (l + 1) = true := by rw [e]; exact Found.Pnp2281.beq_self _
        rw [h2]
        show (beqO (some c) (some b) && chkL l none (ann s0.length t)) =
          (beqO (some c) (some b) && chkL l (nthO (revB s0) l) (ann s0.length t))
        rw [e, <- len_revB s0, nth_len, len_revB]
      | false =>
        have h2 : Nat.beq (s0.length + 1) (l + 1) = false := by
          cases h3 : Nat.beq (s0.length + 1) (l + 1) with
          | false => rfl
          | true =>
            have e3 : s0.length = l := Nat.succ.inj (Found.Pnp2300.beq_eq _ _ h3)
            rw [e3, Found.Pnp2281.beq_self] at h1
            exact Bool.noConfusion h1
        rw [h2]
    rw [hr, hh]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    · have ⟨hb, hrun⟩ := (and_true_iff _ _).mp h
      have ⟨h1, h2⟩ := ih.mp hrun
      refine And.intro h1 (fun l => ?_)
      rw [hl l]
      cases h3 : Nat.beq l s0.length with
      | true => exact (and_true_iff _ _).mpr (And.intro hb (h2 l))
      | false => exact h2 l
    · have hb : beqO (some c) (some b) = true := by
        have h4 := h.2 s0.length
        rw [hl, Found.Pnp2281.beq_self] at h4
        exact ((and_true_iff _ _).mp h4).1
      refine (and_true_iff _ _).mpr (And.intro hb (ih.mpr (And.intro h.1 (fun l => ?_))))
      have h4 := h.2 l
      rw [hl l] at h4
      cases h3 : Nat.beq l s0.length with
      | true => rw [h3] at h4; exact ((and_true_iff _ _).mp h4).2
      | false => rw [h3] at h4; exact h4

end Found.Pnp2303
#print axioms Found.Pnp2303.run1
#print axioms Found.Pnp2303.ann
#print axioms Found.Pnp2303.hOK
#print axioms Found.Pnp2303.chkL
#print axioms Found.Pnp2303.nthO
#print axioms Found.Pnp2303.revB
#print axioms Found.Pnp2303.nth_snoc
#print axioms Found.Pnp2303.len_revB
#print axioms Found.Pnp2303.nth_len
#print axioms Found.Pnp2303.and_true_iff
#print axioms Found.Pnp2303.stack_local
