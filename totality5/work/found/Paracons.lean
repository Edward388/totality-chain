/-
  T70. found/Paracons — paraconsistent logic as a condition.

  * Co-Heyting algebras: subtraction a ∖ b with  a ∖ b ≤ c ⟺ a ≤ b ∨ c,
    negation ∼a := ⊤ ∖ a.
  * Condition in the frame: the order dual of any Heyting algebra (in
    particular of Ω) is co-Heyting (dual-intuitionistic = paraconsistent
    reading of the closed-set side of a topos).
  * In every co-Heyting algebra excluded middle holds (⊤ ≤ a ∨ ∼a), while
    explosion a ∧ ∼a ≤ b fails in the three-element chain; in every
    Heyting algebra explosion holds.  So intuitionistic ↔ paraconsistent is
    exactly order duality.
  * Priest's LP: three values, designated {½, 1}: p, ¬p ⊭ q, ⊨ p ∨ ¬p, and on
    two-valued valuations explosion holds (LP = classical + glut value).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Topos


universe u

namespace Found

namespace Para

structure CoHA where
  car : Type u
  le : car → car → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  top : car
  bot : car
  meet : car → car → car
  join : car → car → car
  sub : car → car → car
  le_top : ∀ a, le a top
  bot_le : ∀ a, le bot a
  meet_l : ∀ a b, le (meet a b) a
  meet_r : ∀ a b, le (meet a b) b
  meet_univ : ∀ {a b c}, le c a → le c b → le c (meet a b)
  join_l : ∀ a b, le a (join a b)
  join_r : ∀ a b, le b (join a b)
  join_univ : ∀ {a b c}, le a c → le b c → le (join a b) c
  sub_adj : ∀ {a b c}, le (sub a b) c ↔ le a (join b c)

namespace CoHA
variable (K : CoHA)

def neg (a : K.car) : K.car := K.sub K.top a

/-- excluded middle holds in every co-Heyting algebra -/
theorem lem (a : K.car) : K.le K.top (K.join a (K.neg a)) := K.sub_adj.mp (K.le_refl _)

/-- dual non-contradiction fails in general; what holds is ∼∼a ≤ a -/
theorem negneg_le (a : K.car) : K.le (K.neg (K.neg a)) a :=
  K.sub_adj.mpr (K.le_trans (K.lem a) (K.join_univ (K.join_r _ _) (K.join_l _ _)))

end CoHA

/-- the order dual of a Heyting algebra is co-Heyting -/
def opHA (H : HA.{u}) : CoHA.{u} where
  car := H.car
  le a b := H.le b a
  le_refl := H.le_refl
  le_trans h k := H.le_trans k h
  top := H.bot
  bot := H.top
  meet := H.join
  join := H.meet
  sub a b := H.imp b a
  le_top := H.bot_le
  bot_le := H.le_top
  meet_l := H.join_l
  meet_r := H.join_r
  meet_univ h k := H.join_univ h k
  join_l := H.meet_l
  join_r := H.meet_r
  join_univ h k := H.meet_univ h k
  sub_adj := ⟨fun h => H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) (H.imp_adj.mpr h),
              fun h => H.imp_adj.mp (H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) h)⟩

/-- the dual of Ω = (Prop, ↔) is co-Heyting: the paraconsistent side of the frame -/
def omegaOp : CoHA := opHA OmegaHA

/-! ## The three-element chain as a co-Heyting algebra -/

inductive T3 where
  | z : T3
  | h : T3
  | o : T3

namespace T3

def rk : T3 → Nat
  | z => 0
  | h => 1
  | o => 2

def le (a b : T3) : Prop := Nat.ble (rk a) (rk b) = true

def meet : T3 → T3 → T3
  | z, z => z
  | z, h => z
  | z, o => z
  | h, z => z
  | h, h => h
  | h, o => h
  | o, z => z
  | o, h => h
  | o, o => o

def join : T3 → T3 → T3
  | z, z => z
  | z, h => h
  | z, o => o
  | h, z => h
  | h, h => h
  | h, o => o
  | o, z => o
  | o, h => o
  | o, o => o

def sub : T3 → T3 → T3
  | z, z => z
  | z, h => z
  | z, o => z
  | h, z => h
  | h, h => z
  | h, o => z
  | o, z => o
  | o, h => o
  | o, o => z

def C3 : CoHA where
  car := T3
  le := le
  le_refl a := by cases a <;> rfl
  le_trans {a b c} := by cases a <;> cases b <;> cases c <;> intro x y <;> first | rfl | exact x | exact y
  top := o
  bot := z
  meet := meet
  join := join
  sub := sub
  le_top a := by cases a <;> rfl
  bot_le a := by cases a <;> rfl
  meet_l a b := by cases a <;> cases b <;> rfl
  meet_r a b := by cases a <;> cases b <;> rfl
  meet_univ {a b c} := by cases a <;> cases b <;> cases c <;> intro x y <;> first | rfl | exact x | exact y
  join_l a b := by cases a <;> cases b <;> rfl
  join_r a b := by cases a <;> cases b <;> rfl
  join_univ {a b c} := by cases a <;> cases b <;> cases c <;> intro x y <;> first | rfl | exact x | exact y
  sub_adj {a b c} := by cases a <;> cases b <;> cases c <;> exact ⟨fun x => x, fun x => x⟩

end T3

/-- explosion fails in a co-Heyting algebra -/
theorem no_explosion : ¬ ∀ a b : T3.C3.car, T3.C3.le (T3.C3.meet a (T3.C3.neg a)) b :=
  fun h => Bool.noConfusion (h T3.h T3.z)

/-- explosion holds in every Heyting algebra -/
theorem explosion_HA (H : HA.{u}) (a b : H.car) : H.le (H.meet a (H.neg a)) b :=
  H.le_trans (H.meet_neg a) (H.bot_le b)

/-! ## Priest's LP -/

inductive LF where
  | var : Nat → LF
  | neg : LF → LF
  | and : LF → LF → LF
  | or : LF → LF → LF

def lneg : T3 → T3
  | .z => .o
  | .h => .h
  | .o => .z

def lval (v : Nat → T3) : LF → T3
  | .var n => v n
  | .neg a => lneg (lval v a)
  | .and a b => T3.meet (lval v a) (lval v b)
  | .or a b => T3.join (lval v a) (lval v b)

def Des (x : T3) : Prop := x ≠ .z

/-- LP entailment: every valuation designating all premises designates the conclusion -/
def Ent (Γ : List LF) (φ : LF) (two : Bool) : Prop :=
  ∀ v : Nat → T3, (two = true → ∀ n, v n ≠ .h) → (∀ ψ, ψ ∈ Γ → Des (lval v ψ)) → Des (lval v φ)

theorem des_or_neg (x : T3) : Des (T3.join x (lneg x)) := by
  cases x <;> exact fun e => T3.noConfusion e

/-- LP validates excluded middle -/
theorem lp_lem (p : LF) : Ent [] (.or p (.neg p)) false := fun v _ _ => des_or_neg (lval v p)

/-- LP is not explosive: p, ¬p ⊭ q -/
theorem lp_no_explosion : ¬ Ent [.var 0, .neg (.var 0)] (.var 1) false :=
  fun h => h (fun n => match n with | 0 => .h | _ => .z) (fun e => Bool.noConfusion e)
    (fun ψ m => by
      cases m with
      | head => exact fun e => T3.noConfusion e
      | tail _ m' => cases m' with
        | head => exact fun e => T3.noConfusion e
        | tail _ m'' => cases m'') rfl

/-- on two-valued valuations, explosion holds: LP = classical + a glut value -/
theorem two_valued_explosion (q : LF) : Ent [.var 0, .neg (.var 0)] q true := by
  intro v two hyp
  have h0 := hyp (.var 0) (List.Mem.head _)
  have h1 := hyp (.neg (.var 0)) (List.Mem.tail _ (List.Mem.head _))
  have hv := two rfl 0
  revert h0 h1 hv
  show Des (v 0) → Des (lneg (v 0)) → v 0 ≠ .h → _
  cases v 0 with
  | z => exact fun a _ _ => (a rfl).elim
  | h => exact fun _ _ c => (c rfl).elim
  | o => exact fun _ b _ => (b rfl).elim

end Para

end Found

#print axioms Found.Para.CoHA.lem
#print axioms Found.Para.CoHA.negneg_le
#print axioms Found.Para.opHA
#print axioms Found.Para.omegaOp
#print axioms Found.Para.T3.C3
#print axioms Found.Para.no_explosion
#print axioms Found.Para.explosion_HA
#print axioms Found.Para.des_or_neg
#print axioms Found.Para.lp_lem
#print axioms Found.Para.lp_no_explosion
#print axioms Found.Para.two_valued_explosion
