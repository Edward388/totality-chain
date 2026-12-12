/-
  T111. found/Quantum — quantum logic as a point: the ortholattice
  coordinate (orthocomplemented lattice, preorder form).

  * Orthomodularity and distributivity as two conditions on the coordinate.
  * General: a distributive ortholattice is a Boolean Heyting algebra
    (a → b := a' ∨ b) — classical logic (T66) is the distributive value;
    the line quantum → classical is "add distributivity".
  * Instance MO2 (0 < a, a', b, b' < 1): orthomodular and not distributive —
    the quantum point.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Classical

namespace Found

namespace Quantum

universe u

structure OL where
  car : Type u
  le : car → car → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  top : car
  bot : car
  meet : car → car → car
  join : car → car → car
  comp : car → car
  le_top : ∀ a, le a top
  bot_le : ∀ a, le bot a
  meet_l : ∀ a b, le (meet a b) a
  meet_r : ∀ a b, le (meet a b) b
  meet_univ : ∀ {a b c}, le c a → le c b → le c (meet a b)
  join_l : ∀ a b, le a (join a b)
  join_r : ∀ a b, le b (join a b)
  join_univ : ∀ {a b c}, le a c → le b c → le (join a b) c
  comp_anti : ∀ {a b}, le a b → le (comp b) (comp a)
  comp_inv1 : ∀ a, le a (comp (comp a))
  comp_inv2 : ∀ a, le (comp (comp a)) a
  comp_meet : ∀ a, le (meet a (comp a)) bot
  comp_join : ∀ a, le top (join a (comp a))

def Orthomodular (L : OL.{u}) : Prop := ∀ a b, L.le a b → L.le b (L.join a (L.meet b (L.comp a)))

def Distributive (L : OL.{u}) : Prop :=
  ∀ a b c, L.le (L.meet a (L.join b c)) (L.join (L.meet a b) (L.meet a c))

/-- a distributive ortholattice is a Heyting algebra with a → b := a' ∨ b -/
def toHA (L : OL.{u}) (hd : Distributive L) : HA.{u} where
  car := L.car
  le := L.le
  le_refl := L.le_refl
  le_trans := L.le_trans
  top := L.top
  bot := L.bot
  meet := L.meet
  join := L.join
  imp a b := L.join (L.comp a) b
  le_top := L.le_top
  bot_le := L.bot_le
  meet_l := L.meet_l
  meet_r := L.meet_r
  meet_univ := L.meet_univ
  join_l := L.join_l
  join_r := L.join_r
  join_univ := L.join_univ
  imp_adj {a b c} :=
    ⟨fun h => L.le_trans (L.meet_univ (L.le_refl c) (L.le_trans (L.le_top c) (L.comp_join a)))
      (L.le_trans (hd c a (L.comp a))
        (L.join_univ (L.le_trans h (L.join_r _ _)) (L.le_trans (L.meet_r _ _) (L.join_l _ _)))),
     fun h => L.le_trans (L.meet_univ (L.le_trans (L.meet_l _ _) h) (L.meet_r _ _))
      (L.le_trans (L.le_trans (L.meet_univ (L.meet_r _ _) (L.meet_l _ _)) (hd a (L.comp a) b))
        (L.join_univ (L.le_trans (L.comp_meet a) (L.bot_le b)) (L.meet_r _ _)))⟩

/-- and it is Boolean: the classical value -/
theorem toHA_boolean (L : OL.{u}) (hd : Distributive L) : Prp.Boolean (toHA L hd) :=
  fun a => L.join_univ
    (L.le_trans (L.comp_anti (L.join_l (L.comp a) L.bot)) (L.comp_inv2 a))
    (L.bot_le a)

/-! ## MO2: orthomodular, not distributive -/

inductive MO where
  | z : MO
  | a : MO
  | na : MO
  | b : MO
  | nb : MO
  | o : MO

namespace MO

def le : MO → MO → Prop
  | z, z => True
  | z, a => True
  | z, na => True
  | z, b => True
  | z, nb => True
  | z, o => True
  | a, z => False
  | a, a => True
  | a, na => False
  | a, b => False
  | a, nb => False
  | a, o => True
  | na, z => False
  | na, a => False
  | na, na => True
  | na, b => False
  | na, nb => False
  | na, o => True
  | b, z => False
  | b, a => False
  | b, na => False
  | b, b => True
  | b, nb => False
  | b, o => True
  | nb, z => False
  | nb, a => False
  | nb, na => False
  | nb, b => False
  | nb, nb => True
  | nb, o => True
  | o, z => False
  | o, a => False
  | o, na => False
  | o, b => False
  | o, nb => False
  | o, o => True

def meet : MO → MO → MO
  | z, z => z
  | z, a => z
  | z, na => z
  | z, b => z
  | z, nb => z
  | z, o => z
  | a, z => z
  | a, a => a
  | a, na => z
  | a, b => z
  | a, nb => z
  | a, o => a
  | na, z => z
  | na, a => z
  | na, na => na
  | na, b => z
  | na, nb => z
  | na, o => na
  | b, z => z
  | b, a => z
  | b, na => z
  | b, b => b
  | b, nb => z
  | b, o => b
  | nb, z => z
  | nb, a => z
  | nb, na => z
  | nb, b => z
  | nb, nb => nb
  | nb, o => nb
  | o, z => z
  | o, a => a
  | o, na => na
  | o, b => b
  | o, nb => nb
  | o, o => o

def join : MO → MO → MO
  | z, z => z
  | z, a => a
  | z, na => na
  | z, b => b
  | z, nb => nb
  | z, o => o
  | a, z => a
  | a, a => a
  | a, na => o
  | a, b => o
  | a, nb => o
  | a, o => o
  | na, z => na
  | na, a => o
  | na, na => na
  | na, b => o
  | na, nb => o
  | na, o => o
  | b, z => b
  | b, a => o
  | b, na => o
  | b, b => b
  | b, nb => o
  | b, o => o
  | nb, z => nb
  | nb, a => o
  | nb, na => o
  | nb, b => o
  | nb, nb => nb
  | nb, o => o
  | o, z => o
  | o, a => o
  | o, na => o
  | o, b => o
  | o, nb => o
  | o, o => o

def comp : MO → MO
  | z => o
  | a => na
  | na => a
  | b => nb
  | nb => b
  | o => z

def L : OL.{0} where
  car := MO
  le := le
  le_refl x := by cases x <;> exact trivial
  le_trans {x y w} := by
    cases x <;> cases y <;> cases w <;> intro p q <;> first | exact trivial | exact p.elim | exact q.elim
  top := o
  bot := z
  meet := meet
  join := join
  comp := comp
  le_top x := by cases x <;> exact trivial
  bot_le x := by cases x <;> exact trivial
  meet_l x y := by cases x <;> cases y <;> exact trivial
  meet_r x y := by cases x <;> cases y <;> exact trivial
  meet_univ {x y w} := by
    cases x <;> cases y <;> cases w <;> intro p q <;> first | exact trivial | exact p.elim | exact q.elim
  join_l x y := by cases x <;> cases y <;> exact trivial
  join_r x y := by cases x <;> cases y <;> exact trivial
  join_univ {x y w} := by
    cases x <;> cases y <;> cases w <;> intro p q <;> first | exact trivial | exact p.elim | exact q.elim
  comp_anti {x y} := by cases x <;> cases y <;> intro p <;> first | exact trivial | exact p.elim
  comp_inv1 x := by cases x <;> exact trivial
  comp_inv2 x := by cases x <;> exact trivial
  comp_meet x := by cases x <;> exact trivial
  comp_join x := by cases x <;> exact trivial

theorem orthomodular : Orthomodular L := fun x y => by
  cases x <;> cases y <;> intro p <;> first | exact trivial | exact p.elim

theorem not_distributive : ¬ Distributive L := fun h => h a b nb

end MO

end Quantum

end Found

#print axioms Found.Quantum.toHA
#print axioms Found.Quantum.toHA_boolean
#print axioms Found.Quantum.MO.L
#print axioms Found.Quantum.MO.orthomodular
#print axioms Found.Quantum.MO.not_distributive
