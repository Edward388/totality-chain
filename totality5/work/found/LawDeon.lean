/-
  T313. found/LawDeon — rules read from original statute texts, built at the
  deontic point (T113: the relation coordinate R with the value "serial")
  and carried to the intuitionistic (T65), linear (T68), paraconsistent
  (T70) and many-valued (T71) points.

  Atoms are numbers only; the comment after each rule names the original
  text it was read from (Korean texts from the law.go.kr OPEN API, United
  States texts from the US Code XML, release point 119-142).
    r1 : 0 ∧ (1 ∨ 2) → box 3        (Korean Civil Act, Art. 750)
    r2 : 4 ∧ (0 ∧ (1 ∨ 2)) → box 3  (Korean State Compensation Act, Art. 2(1))
    r3 : 7 ∧ ¬6 → box 5             (9 U.S.C. sec. 2)
    r4 : box ¬8                     (4 U.S.C. sec. 8)
  * A three-world serial model makes every rule true at every world.
  * Detachment, "box implies dia" and "no box p ∧ box ¬p" on every serial frame;
    without seriality a world with no successor carries box p ∧ box ¬p.
  * Carried along: detachment in every Heyting algebra and every
    commutative residuated lattice; the exception clause "∧ ¬6" is not
    decided in the three-element Heyting algebra; one copy of a condition
    does not fire a rule twice in the three-element residuated chain;
    box 3 and box ¬3 together do not designate everything in the three-valued
    designated-glut table, while on two values they do; any two rule
    conditions are comparable in the three-element chain and need not be in
    the five-element algebra.

  CIC dependence: Prop-valued satisfaction (as T113).
  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ModalExt
import found.ManyValued
import found.Paracons

namespace Found

namespace LawDeon

open Modal

/-! ## Rules -/

def neg (p : MForm) : MForm := .imp p .bot

def r1 : MForm := .imp (.and (.var 0) (.or (.var 1) (.var 2))) (.box (.var 3))
def r2 : MForm := .imp (.and (.var 4) (.and (.var 0) (.or (.var 1) (.var 2)))) (.box (.var 3))
def r3 : MForm := .imp (.and (.var 7) (neg (.var 6))) (.box (.var 5))
def r4 : MForm := .box (neg (.var 8))

/-! ## A serial model -/

inductive LW where
  | a : LW
  | b : LW
  | i : LW

/-- every world sees exactly the world `i` -/
def R0 : LW → LW → Prop
  | .a, .a => False
  | .a, .b => False
  | .a, .i => True
  | .b, .a => False
  | .b, .b => False
  | .b, .i => True
  | .i, .a => False
  | .i, .b => False
  | .i, .i => True

def mem (n : Nat) : List Nat → Bool
  | [] => false
  | m :: l => Nat.beq n m || mem n l

def atoms : LW → List Nat
  | .a => [0, 1, 4, 7]
  | .b => []
  | .i => [3, 5]

def V0 (w : LW) (n : Nat) : Prop := mem n (atoms w) = true

theorem serial0 : Serial R0 := fun w =>
  match w with
  | .a => ⟨.i, trivial⟩
  | .b => ⟨.i, trivial⟩
  | .i => ⟨.i, trivial⟩

theorem toI : ∀ {w v : LW}, R0 w v → v = .i
  | .a, .a, h => h.elim
  | .a, .b, h => h.elim
  | .a, .i, _ => rfl
  | .b, .a, h => h.elim
  | .b, .b, h => h.elim
  | .b, .i, _ => rfl
  | .i, .a, h => h.elim
  | .i, .b, h => h.elim
  | .i, .i, _ => rfl

theorem boxI {φ : MForm} (h : sat R0 V0 .i φ) (w : LW) : sat R0 V0 w (.box φ) :=
  fun _ hv => (toI hv) ▸ h

theorem obl3 (w : LW) : sat R0 V0 w (.box (.var 3)) := boxI (φ := .var 3) (show mem 3 [3, 5] = true from rfl) w
theorem obl5 (w : LW) : sat R0 V0 w (.box (.var 5)) := boxI (φ := .var 5) (show mem 5 [3, 5] = true from rfl) w
theorem obl_not8 (w : LW) : sat R0 V0 w r4 :=
  boxI (φ := neg (.var 8)) (show mem 8 [3, 5] = true → False from fun h => Bool.noConfusion h) w

/-- all four rules hold at every world of the model -/
theorem rules_hold (w : LW) :
    sat R0 V0 w r1 ∧ sat R0 V0 w r2 ∧ sat R0 V0 w r3 ∧ sat R0 V0 w r4 :=
  ⟨fun _ => obl3 w, fun _ => obl3 w, fun _ => obl5 w, obl_not8 w⟩

/-- at world `a` the conditions of r1, r2, r3 hold -/
theorem cond_a : sat R0 V0 .a (.and (.var 0) (.or (.var 1) (.var 2))) ∧
    sat R0 V0 .a (.and (.var 4) (.and (.var 0) (.or (.var 1) (.var 2)))) ∧
    sat R0 V0 .a (.and (.var 7) (neg (.var 6))) :=
  ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, rfl, Or.inl rfl⟩, ⟨rfl, fun h => Bool.noConfusion h⟩⟩

/-! ## The deontic point: general facts -/

section General
universe u
variable {W : Type u} (R : W → W → Prop) (V : W → Nat → Prop)

theorem detach {w : W} {c o : MForm} (hr : sat R V w (.imp c o)) (hc : sat R V w c) : sat R V w o := hr hc

theorem ought_may (hs : Serial R) {w : W} {p : MForm} (h : sat R V w (.box p)) : sat R V w (.dia p) :=
  match hs w with
  | ⟨v, r⟩ => ⟨v, r, h v r⟩

theorem no_conflict (hs : Serial R) {w : W} {p : MForm} :
    ¬ (sat R V w (.box p) ∧ sat R V w (.box (neg p))) :=
  fun h => match hs w with
    | ⟨v, r⟩ => h.2 v r (h.1 v r)

end General

/-- the derived obligations at `a`, and the permission that follows -/
theorem derived_a : sat R0 V0 .a (.box (.var 3)) ∧ sat R0 V0 .a (.box (.var 5)) ∧ sat R0 V0 .a (.dia (.var 3)) :=
  ⟨detach R0 V0 ((rules_hold .a).1) cond_a.1, detach R0 V0 ((rules_hold .a).2.2.1) cond_a.2.2,
   ought_may R0 V0 serial0 (detach R0 V0 ((rules_hold .a).2.1) cond_a.2.1)⟩

/-- without seriality (the K point): one world with no successor carries box p ∧ box ¬p -/
theorem conflict_without_serial (p : MForm) :
    sat (fun (_ : Unit) (_ : Unit) => False) (fun _ _ => False) () (.and (.box p) (.box (neg p))) :=
  ⟨fun _ h => h.elim, fun _ h => h.elim⟩

/-! ## Carried to other points -/

/-- intuitionistic point (T65): detachment in every Heyting algebra -/
theorem detach_HA (H : HA) (c o : H.car) : H.le (H.meet (H.imp c o) c) o := HA.mp H c o

/-- the exception clause is not decided in the three-element Heyting algebra:
    with atom 6 at 1/2, 6 ∨ ¬6 is not top -/
theorem exception_undecided :
    ¬ Prp.Three.HA3.le Prp.Three.HA3.top (Prp.Three.HA3.join Prp.Three.h (HA.neg Prp.Three.HA3 Prp.Three.h)) :=
  fun p => p

/-- linear point (T68): detachment in every commutative residuated lattice -/
theorem detach_CRL (M : Lin.CRL) (c o : M.car) : M.le (M.tens c (M.lolli c o)) o :=
  M.adj.mpr (M.le_refl _)

/-- one copy of a condition at 1/2 does not fire a rule twice in the three-element chain -/
theorem no_double_fire :
    ¬ Lin.L3.M3.le (Lin.L3.M3.tens Lin.L3.h (Lin.L3.M3.lolli Lin.L3.h Lin.L3.h)) (Lin.L3.M3.tens Lin.L3.h Lin.L3.h) :=
  fun e => Bool.noConfusion e

/-- paraconsistent point (T70): a content and its negation designated together
    do not designate an unrelated atom (atom 0 = the obligated content, atom 1 = any other) -/
theorem conflict_contained : ¬ Para.Ent [.var 0, .neg (.var 0)] (.var 1) false := Para.lp_no_explosion

/-- on two values the same conflict designates everything -/
theorem conflict_two_valued (q : Para.LF) : Para.Ent [.var 0, .neg (.var 0)] q true := Para.two_valued_explosion q

/-- many-valued point (T71): any two rule conditions are comparable in the three-element chain -/
theorem conditions_comparable : MV.Prelinear Prp.Three.HA3 := MV.three_prelinear

/-- and need not be in the five-element algebra -/
theorem conditions_incomparable : ¬ MV.Prelinear MV.F5.HA5 := MV.f5_not_prelinear

end LawDeon

end Found

#print axioms Found.LawDeon.serial0
#print axioms Found.LawDeon.toI
#print axioms Found.LawDeon.boxI
#print axioms Found.LawDeon.obl3
#print axioms Found.LawDeon.obl5
#print axioms Found.LawDeon.obl_not8
#print axioms Found.LawDeon.rules_hold
#print axioms Found.LawDeon.cond_a
#print axioms Found.LawDeon.detach
#print axioms Found.LawDeon.ought_may
#print axioms Found.LawDeon.no_conflict
#print axioms Found.LawDeon.derived_a
#print axioms Found.LawDeon.conflict_without_serial
#print axioms Found.LawDeon.detach_HA
#print axioms Found.LawDeon.exception_undecided
#print axioms Found.LawDeon.detach_CRL
#print axioms Found.LawDeon.no_double_fire
#print axioms Found.LawDeon.conflict_contained
#print axioms Found.LawDeon.conflict_two_valued
#print axioms Found.LawDeon.conditions_comparable
#print axioms Found.LawDeon.conditions_incomparable
