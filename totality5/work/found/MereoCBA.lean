/-
  T201 line. found/MereoCBA — Tarski: the nonzero elements of a complete
  Boolean algebra form a model of classical extensional mereology
  (parthood = ≤, antisymmetric; strong supplementation; every inhabited
  family has a fusion = its supremum).  Strong supplementation uses the
  classical point (found/ClassicalPoint) for "x ∧ ¬y is not nonzero ⟹ it is 0".

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Mereology
import found.ClassicalPoint

namespace Found

namespace MCBA

open CP Mereo

structure CBA where
  car : Type
  le : car → car → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  bot : car
  top : car
  meet : car → car → car
  join : car → car → car
  neg : car → car
  bot_le : ∀ a, le bot a
  meet_l : ∀ a b, le (meet a b) a
  meet_r : ∀ a b, le (meet a b) b
  meet_univ : ∀ {a b c}, le c a → le c b → le c (meet a b)
  join_l : ∀ a b, le a (join a b)
  join_r : ∀ a b, le b (join a b)
  join_univ : ∀ {a b c}, le a c → le b c → le (join a b) c
  distrib : ∀ a b c, le (meet a (join b c)) (join (meet a b) (meet a c))
  meet_neg : ∀ a, le (meet a (neg a)) bot
  join_neg : ∀ a, le top (join a (neg a))
  le_top : ∀ a, le a top
  sup : (car → Prop) → car
  sup_ub : ∀ S a, S a → le a (sup S)
  sup_least : ∀ S c, (∀ a, S a → le a c) → le (sup S) c

variable (B : CBA)

/-- x ∧ ¬y = 0 gives x ≤ y -/
theorem le_of_meet_neg {x y : B.car} (h : B.le (B.meet x (B.neg y)) B.bot) : B.le x y := by
  have h1 : B.le x (B.meet x (B.join y (B.neg y))) := B.meet_univ (B.refl x) (B.trans (B.le_top x) (B.join_neg y))
  have h2 := B.distrib x y (B.neg y)
  exact B.trans h1 (B.trans h2 (B.join_univ (B.meet_r x y) (B.trans h (B.bot_le y))))

/-- the positive part as a parthood structure -/
def pos : Parthood where
  E := {x : B.car // x ≠ B.bot}
  P x y := B.le x.val y.val
  refl x := B.refl x.val
  trans h k := B.trans h k

theorem pos_antisymm (x y : (pos B).E) (h1 : (pos B).P x y) (h2 : (pos B).P y x) : x.val = y.val :=
  B.antisymm h1 h2

/-- strong supplementation (classical point) -/
theorem pos_supp (K : Classical') (x y : (pos B).E) (h : ∀ z, (pos B).P z x → Ov (pos B) z y) :
    (pos B).P x y := by
  refine le_of_meet_neg B (dne K _ (fun hn => ?_))
  have hz : B.meet x.val (B.neg y.val) ≠ B.bot := fun e => hn (by rw [e]; exact B.refl _)
  match h ⟨_, hz⟩ (B.meet_l _ _) with
  | ⟨w, hw1, hw2⟩ =>
    have hw : B.le w.val B.bot :=
      B.trans (B.meet_univ (B.trans hw1 (B.meet_r _ _)) hw2) (B.trans (B.meet_univ (B.meet_r _ _) (B.meet_l _ _)) (B.meet_neg y.val))
    exact w.property (B.antisymm hw (B.bot_le _))

theorem le_of_eq' {a b : B.car} (e : a = b) : B.le a b := e ▸ B.refl a

def Fam (S : (pos B).E → Prop) : B.car → Prop := fun a => ∃ x : (pos B).E, S x ∧ x.val = a

/-- fusion: an inhabited family of positive elements has its supremum as least upper bound -/
def fusion (S : (pos B).E → Prop) (x0 : (pos B).E) (h0 : S x0) : (pos B).E :=
  ⟨B.sup (Fam B S), fun e =>
    x0.property (B.antisymm (B.trans (B.sup_ub (Fam B S) x0.val ⟨x0, h0, rfl⟩) (le_of_eq' B e)) (B.bot_le _))⟩

theorem fusion_ub (S : (pos B).E → Prop) (x0 : (pos B).E) (h0 : S x0) (x : (pos B).E) (hx : S x) :
    (pos B).P x (fusion B S x0 h0) := by
  show B.le x.val (B.sup (Fam B S))
  exact B.sup_ub _ _ ⟨x, hx, rfl⟩

theorem fusion_least (S : (pos B).E → Prop) (x0 : (pos B).E) (h0 : S x0) (y : (pos B).E)
    (h : ∀ x, S x → (pos B).P x y) : (pos B).P (fusion B S x0 h0) y := by
  show B.le (B.sup (Fam B S)) y.val
  exact B.sup_least _ _ (fun a ⟨x, hx, e⟩ => by rw [← e]; exact h x hx)

/-- disjoint from z means below ¬z -/
theorem le_neg_of_disj {x z : B.car} (h : B.le (B.meet x z) B.bot) : B.le x (B.neg z) := by
  have h1 : B.le x (B.meet x (B.join z (B.neg z))) := B.meet_univ (B.refl x) (B.trans (B.le_top x) (B.join_neg z))
  exact B.trans h1 (B.trans (B.distrib x z (B.neg z)) (B.join_univ (B.trans h (B.bot_le _)) (B.meet_r _ _)))

/-- fusion in the overlap sense (classical point): what overlaps the fusion overlaps a member -/
theorem fusion_ov (K : Classical') (S : (pos B).E → Prop) (x0 : (pos B).E) (h0 : S x0) (y : (pos B).E)
    (h : Ov (pos B) y (fusion B S x0 h0)) : ∃ x, S x ∧ Ov (pos B) y x := by
  refine dne K _ (fun hn => ?_)
  have hall : ∀ x, S x → B.le x.val (B.neg y.val) := fun x hx => le_neg_of_disj B (dne K _ (fun hne => hn
    ⟨x, hx, ⟨B.meet x.val y.val, fun e => hne (le_of_eq' B e)⟩, B.meet_r _ _, B.meet_l _ _⟩))
  have hsup : B.le (fusion B S x0 h0).val (B.neg y.val) :=
    B.sup_least _ _ (fun a ⟨x, hx, e⟩ => by rw [← e]; exact hall x hx)
  match h with
  | ⟨w, hw1, hw2⟩ =>
    have hb : B.le w.val B.bot := B.trans (B.meet_univ hw1 (B.trans hw2 hsup)) (B.meet_neg y.val)
    exact w.property (B.antisymm hb (B.bot_le _))

end MCBA

end Found

#print axioms Found.MCBA.le_of_meet_neg
#print axioms Found.MCBA.pos_supp
#print axioms Found.MCBA.fusion_least
#print axioms Found.MCBA.fusion_ov
#print axioms Found.MCBA.pos_antisymm
#print axioms Found.MCBA.le_of_eq'
#print axioms Found.MCBA.fusion_ub
#print axioms Found.MCBA.le_neg_of_disj
