/-
  T108. found/Forcing — forcing as a local operator on Ω.

  * Nuclei (Lawvere–Tierney topologies on a Heyting algebra): j inflationary,
    idempotent, monotone, preserving ∧.  The fixed points form a Heyting
    algebra (the truth values of the sheaf subtopos).
  * j = ¬¬ is a nucleus on every Heyting algebra (the ∧ law is the T77
    Gödel–Gentzen lemma, read through soundness), and in its fixed points
    excluded middle holds: ¬¬-sheaves are Boolean.
  * Kripke/Cohen forcing over a poset of conditions: the ¬¬ nucleus on
    upsets is "densely often"; arbitrary meets of ¬¬-fixed upsets are fixed
    (a complete Boolean algebra of truth values: Boolean-valued model).
  * Cohen-style example: conditions = finite bit strings under extension,
    p = "the generic bit is 1": the empty condition forces neither p nor ¬p,
    but forces ¬¬(p ∨ ¬p) — the generic is undecided while the forced
    logic is classical.

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: truth values = Prop (UpHA), proof irrelevance.
-/
import found.DNTrans
import found.Modal


universe u

namespace Found

namespace Forcing

open Prp

structure Nucleus (H : HA.{u}) where
  j : H.car → H.car
  infl : ∀ a, H.le a (j a)
  idem : ∀ a, H.le (j (j a)) (j a)
  mono : ∀ {a b}, H.le a b → H.le (j a) (j b)
  meet : ∀ a b, H.le (H.meet (j a) (j b)) (j (H.meet a b))

namespace Nucleus
variable {H : HA.{u}} (n : Nucleus H)

/-- the fixed points of a nucleus form a Heyting algebra -/
def fixHA : HA.{u} where
  car := {a : H.car // H.le (n.j a) a}
  le a b := H.le a.val b.val
  le_refl a := H.le_refl a.val
  le_trans h k := H.le_trans h k
  top := ⟨H.top, H.le_top _⟩
  bot := ⟨n.j H.bot, n.idem _⟩
  meet a b := ⟨H.meet a.val b.val, H.le_trans (H.meet_univ (n.mono (H.meet_l _ _)) (n.mono (H.meet_r _ _)))
    (H.meet_univ (H.le_trans (H.meet_l _ _) a.property) (H.le_trans (H.meet_r _ _) b.property))⟩
  join a b := ⟨n.j (H.join a.val b.val), n.idem _⟩
  imp a b := ⟨H.imp a.val b.val, H.imp_adj.mp (H.le_trans
      (H.meet_univ (H.meet_l _ _) (H.le_trans (H.meet_r _ _) (n.infl _)))
      (H.le_trans (n.meet _ _) (H.le_trans (n.mono (H.mp _ _)) b.property)))⟩
  le_top _ := H.le_top _
  bot_le a := H.le_trans (n.mono (H.bot_le _)) a.property
  meet_l _ _ := H.meet_l _ _
  meet_r _ _ := H.meet_r _ _
  meet_univ h k := H.meet_univ h k
  join_l _ _ := H.le_trans (H.join_l _ _) (n.infl _)
  join_r _ _ := H.le_trans (H.join_r _ _) (n.infl _)
  join_univ {_ _ c} h k := H.le_trans (n.mono (H.join_univ h k)) c.property
  imp_adj := H.imp_adj

end Nucleus

/-! ## The double negation nucleus -/

section NegNeg
variable (H : HA.{u})

/-- an intuitionistic theorem `⊢ φ → ψ` gives `⟦φ⟧ ≤ ⟦ψ⟧` in every Heyting algebra -/
theorem le_of_thm {φ ψ : Form} (d : PD true (fun _ => False) (.imp φ ψ)) (v : Nat → H.car) :
    H.le (interp H v H.bot φ) (interp H v H.bot ψ) :=
  H.le_trans (H.meet_univ (H.le_top _) (H.le_refl _))
    (H.imp_adj.mpr (valid H d v H.bot (fun _ => H.bot_le)))

def negneg : Nucleus H where
  j a := H.neg (H.neg a)
  infl := H.le_negneg
  idem a := H.negnegneg (H.neg a)
  mono h := H.neg_antitone (H.neg_antitone h)
  meet a b := le_of_thm H ((gg_nn (.and (.var 0) (.var 1)) _).1)
    (fun k => match k with | 0 => a | _ => b)

/-- ⊢ ¬¬(p ∨ ¬p) intuitionistically -/
theorem nn_lem : PD true (fun _ => False) (N (.or (.var 0) (neg (.var 0)))) :=
  .impI (.impE h0 (.orI2 (.impI (.impE h1 (.orI1 h0)))))

/-- excluded middle holds under ¬¬: ⊤ ≤ ¬¬(a ∨ ¬a) -/
theorem negneg_lem (a : H.car) : H.le H.top (H.neg (H.neg (H.join a (H.neg a)))) :=
  valid H nn_lem (fun _ => a) H.bot (fun _ => H.bot_le)

/-- the ¬¬-fixed algebra is Boolean -/
theorem negneg_boolean (a : (negneg H).fixHA.car) :
    H.le (H.neg (H.neg a.val)) a.val := a.property

end NegNeg

/-! ## Forcing over a poset of conditions -/

section Poset
variable {W : Type} (R : W → W → Prop) (hr : Modal.Refl R) (ht : Modal.Trans R)

/-- ¬¬ on upsets is "densely often": for every extension there is a further one in U -/
theorem negneg_dense (U : Modal.Up R) (w : W) :
    ((Modal.UpHA R hr ht).neg ((Modal.UpHA R hr ht).neg U)).p w ↔
    ∀ v, R w v → ¬ ∀ u, R v u → ¬ U.p u := Iff.rfl

def meetUp {I : Type} (F : I → Modal.Up R) : Modal.Up R :=
  ⟨fun w => ∀ i, (F i).p w, fun w v r h i => (F i).up w v r (h i)⟩

include hr ht in
/-- arbitrary meets of ¬¬-fixed upsets are ¬¬-fixed: the regular upsets form a
  complete Boolean algebra (the truth values of a Boolean-valued model) -/
theorem fixed_meet {I : Type} (F : I → Modal.Up R)
    (hF : ∀ i, (Modal.UpHA R hr ht).le ((negneg (Modal.UpHA R hr ht)).j (F i)) (F i)) :
    ∀ w, ((negneg (Modal.UpHA R hr ht)).j (meetUp R F)).p w → ∀ i, (F i).p w :=
  fun w h i => hF i w ((negneg (Modal.UpHA R hr ht)).mono (a := meetUp R F) (b := F i)
    (fun _ x => x i) w h)

end Poset

/-! ## A Cohen-style example: finite bit strings -/

inductive Pre : List Bool → List Bool → Prop where
  | nil (l : List Bool) : Pre [] l
  | cons (b : Bool) {l l' : List Bool} : Pre l l' → Pre (b :: l) (b :: l')

theorem pre_refl : (l : List Bool) → Pre l l
  | [] => .nil []
  | b :: l => .cons b (pre_refl l)

theorem pre_trans {a b c : List Bool} (h : Pre a b) (k : Pre b c) : Pre a c := by
  induction h generalizing c with
  | nil _ => exact .nil c
  | cons x _ ih =>
    cases k with
    | cons _ k' => exact .cons x (ih k')

def startsTrue : List Bool → Prop
  | [] => False
  | true :: _ => True
  | false :: _ => False

/-- p = "the generic bit is 1" as an upset of conditions -/
def P : Modal.Up Pre :=
  ⟨startsTrue, fun w v r h => by
    cases r with
    | nil => exact h.elim
    | cons b _ => cases b with
      | false => exact h.elim
      | true => exact trivial⟩

abbrev H2 : HA.{0} := Modal.UpHA Pre (fun l => pre_refl l) (fun _ _ _ h k => pre_trans h k)

/-- the empty condition does not force p -/
theorem not_force_p : ¬ ((negneg H2).j P).p [] :=
  fun h => h [false] (.nil _) (fun u r hu => by
    cases r with
    | cons _ _ => exact hu)

/-- the empty condition does not force ¬p -/
theorem not_force_notp : ¬ (H2.neg P).p [] :=
  fun h => h [true] (.nil _) trivial

/-- but it forces p ∨ ¬p in the ¬¬ (Boolean) sense -/
theorem force_lem : ((negneg H2).j (H2.join P (H2.neg P))).p [] :=
  negneg_lem H2 P [] trivial

end Forcing

end Found

#print axioms Found.Forcing.Nucleus.fixHA
#print axioms Found.Forcing.le_of_thm
#print axioms Found.Forcing.negneg
#print axioms Found.Forcing.nn_lem
#print axioms Found.Forcing.negneg_lem
#print axioms Found.Forcing.negneg_boolean
#print axioms Found.Forcing.negneg_dense
#print axioms Found.Forcing.fixed_meet
#print axioms Found.Forcing.pre_trans
#print axioms Found.Forcing.not_force_p
#print axioms Found.Forcing.not_force_notp
#print axioms Found.Forcing.force_lem
#print axioms Found.Forcing.pre_refl
