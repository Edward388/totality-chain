/-
  T67. found/Modal — modal logics K, T, S4, S5 as conditions on □.

  * Modal formulas, Kripke semantics in Ω over a frame (W, R).
  * A Hilbert system with optional axioms T, 4, B, 5; soundness on frames
    with the matching conditions.
  * Correspondence (both directions, constructive):
      T ⇔ reflexive, 4 ⇔ transitive, B ⇔ symmetric, 5 ⇔ euclidean.
    So K, T, S4, S5 are the same □ with conditions on R.
  * Upward-closed predicates on a preorder form a Heyting algebra; hence
    intuitionistic logic (T65) is sound in Kripke models.
  * Gödel–McKinsey–Tarski: on every S4 frame the intuitionistic value of φ
    (with boxed valuation) is the modal value of its box translation.

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: Kripke semantics is Prop-valued.
-/
import found.Classical


universe u

namespace Found

namespace Modal

inductive MForm where
  | var : Nat → MForm
  | bot : MForm
  | and : MForm → MForm → MForm
  | or : MForm → MForm → MForm
  | imp : MForm → MForm → MForm
  | box : MForm → MForm
  | dia : MForm → MForm

section Sem
variable {W : Type u} (R : W → W → Prop) (V : W → Nat → Prop)

def sat : W → MForm → Prop
  | w, .var n => V w n
  | _, .bot => False
  | w, .and a b => sat w a ∧ sat w b
  | w, .or a b => sat w a ∨ sat w b
  | w, .imp a b => sat w a → sat w b
  | w, .box a => ∀ v, R w v → sat v a
  | w, .dia a => ∃ v, R w v ∧ sat v a

end Sem

structure MLogic where
  t : Bool
  four : Bool
  b : Bool
  five : Bool

def K : MLogic := ⟨false, false, false, false⟩
def LT : MLogic := ⟨true, false, false, false⟩
def S4 : MLogic := ⟨true, true, false, false⟩
def S5 : MLogic := ⟨true, true, true, false⟩

inductive HD (L : MLogic) : MForm → Prop where
  | k1 (a b : MForm) : HD L (.imp a (.imp b a))
  | s (a b c : MForm) : HD L (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | andI (a b : MForm) : HD L (.imp a (.imp b (.and a b)))
  | andE1 (a b : MForm) : HD L (.imp (.and a b) a)
  | andE2 (a b : MForm) : HD L (.imp (.and a b) b)
  | orI1 (a b : MForm) : HD L (.imp a (.or a b))
  | orI2 (a b : MForm) : HD L (.imp b (.or a b))
  | orE (a b c : MForm) : HD L (.imp (.imp a c) (.imp (.imp b c) (.imp (.or a b) c)))
  | efq (a : MForm) : HD L (.imp .bot a)
  | kax (a b : MForm) : HD L (.imp (.box (.imp a b)) (.imp (.box a) (.box b)))
  | tax (a : MForm) : L.t = true → HD L (.imp (.box a) a)
  | fourax (a : MForm) : L.four = true → HD L (.imp (.box a) (.box (.box a)))
  | bax (a : MForm) : L.b = true → HD L (.imp a (.box (.dia a)))
  | fiveax (a : MForm) : L.five = true → HD L (.imp (.dia a) (.box (.dia a)))
  | mp {a b : MForm} : HD L (.imp a b) → HD L a → HD L b
  | nec {a : MForm} : HD L a → HD L (.box a)

section Frames
variable {W : Type u} (R : W → W → Prop)

def Refl : Prop := ∀ w, R w w
def Trans : Prop := ∀ u v w, R u v → R v w → R u w
def Symm : Prop := ∀ u v, R u v → R v u
def Eucl : Prop := ∀ u v w, R u v → R u w → R v w

structure FrameOK (L : MLogic) : Prop where
  refl : L.t = true → Refl R
  trans : L.four = true → Trans R
  symm : L.b = true → Symm R
  eucl : L.five = true → Eucl R

/-- soundness of the Hilbert system on frames satisfying the conditions -/
theorem soundness {L : MLogic} (hF : FrameOK R L) {φ : MForm} (d : HD L φ) :
    ∀ (V : W → Nat → Prop) w, sat R V w φ := by
  induction d with
  | k1 => exact fun _ _ x _ => x
  | s => exact fun _ _ f g x => f x (g x)
  | andI => exact fun _ _ x y => ⟨x, y⟩
  | andE1 => exact fun _ _ x => x.1
  | andE2 => exact fun _ _ x => x.2
  | orI1 => exact fun _ _ x => Or.inl x
  | orI2 => exact fun _ _ x => Or.inr x
  | orE => exact fun _ _ f g x => x.elim f g
  | efq => exact fun _ _ x => x.elim
  | kax => exact fun _ _ f g v r => f v r (g v r)
  | tax _ e => exact fun _ w x => x w (hF.refl e w)
  | fourax _ e => exact fun _ w x v r u r' => x u (hF.trans e w v u r r')
  | bax _ e => exact fun _ w x v r => ⟨w, hF.symm e w v r, x⟩
  | fiveax _ e => exact fun _ w x v r => match x with
      | ⟨u, r', y⟩ => ⟨u, hF.eucl e w v u r r', y⟩
  | mp _ _ ihf iha => exact fun V w => ihf V w (iha V w)
  | nec _ ih => exact fun V _ v _ => ih V v

/-! ## Correspondence -/

theorem t_iff_refl :
    (∀ (V : W → Nat → Prop) w, sat R V w (.imp (.box (.var 0)) (.var 0))) ↔ Refl R :=
  ⟨fun h w => h (fun v _ => R w v) w (fun _ r => r),
   fun hr _ w x => x w (hr w)⟩

theorem four_iff_trans :
    (∀ (V : W → Nat → Prop) w, sat R V w (.imp (.box (.var 0)) (.box (.box (.var 0))))) ↔ Trans R :=
  ⟨fun h u v w r r' => h (fun x _ => R u x) u (fun _ k => k) v r w r',
   fun ht _ w x v r u r' => x u (ht w v u r r')⟩

theorem b_iff_symm :
    (∀ (V : W → Nat → Prop) w, sat R V w (.imp (.var 0) (.box (.dia (.var 0))))) ↔ Symm R :=
  ⟨fun h u v r => match h (fun x _ => x = u) u rfl v r with
     | ⟨_, r', e⟩ => e ▸ r',
   fun hs _ w x v r => ⟨w, hs w v r, x⟩⟩

theorem five_iff_eucl :
    (∀ (V : W → Nat → Prop) w, sat R V w (.imp (.dia (.var 0)) (.box (.dia (.var 0))))) ↔ Eucl R :=
  ⟨fun h u v w r r' => match h (fun x _ => x = w) u ⟨w, r', rfl⟩ v r with
     | ⟨_, r'', e⟩ => e ▸ r'',
   fun he _ w x v r => match x with
     | ⟨u, r', y⟩ => ⟨u, he w v u r r', y⟩⟩

/-- S5 frames are exactly equivalence relations; with T, 5 gives B and 4 -/
theorem eucl_refl_symm (hr : Refl R) (he : Eucl R) : Symm R :=
  fun u v r => he u v u r (hr u)

theorem eucl_refl_trans (hr : Refl R) (he : Eucl R) : Trans R :=
  fun u v w r r' => he v u w (eucl_refl_symm R hr he u v r) r'

end Frames

/-! ## Kripke models of intuitionistic logic = upsets of a preorder -/

section Up
variable {W : Type u} (R : W → W → Prop) (hr : Refl R) (ht : Trans R)

structure Up where
  p : W → Prop
  up : ∀ w v, R w v → p w → p v

def UpHA : HA.{u} where
  car := Up R
  le P Q := ∀ w, P.p w → Q.p w
  le_refl _ _ h := h
  le_trans h k w x := k w (h w x)
  top := ⟨fun _ => True, fun _ _ _ _ => trivial⟩
  bot := ⟨fun _ => False, fun _ _ _ h => h⟩
  meet P Q := ⟨fun w => P.p w ∧ Q.p w, fun w v r h => ⟨P.up w v r h.1, Q.up w v r h.2⟩⟩
  join P Q := ⟨fun w => P.p w ∨ Q.p w,
    fun w v r h => h.elim (fun a => Or.inl (P.up w v r a)) (fun b => Or.inr (Q.up w v r b))⟩
  imp P Q := ⟨fun w => ∀ v, R w v → P.p v → Q.p v, fun _ _ r h u r' x => h u (ht _ _ _ r r') x⟩
  le_top _ _ _ := trivial
  bot_le _ _ h := h.elim
  meet_l _ _ _ h := h.1
  meet_r _ _ _ h := h.2
  meet_univ h k w x := ⟨h w x, k w x⟩
  join_l _ _ _ h := Or.inl h
  join_r _ _ _ h := Or.inr h
  join_univ h k w x := x.elim (h w) (k w)
  imp_adj {_ _ C} := ⟨fun h w c v r x => h v ⟨C.up w v r c, x⟩,
                      fun h w x => h w x.1 w (hr w) x.2⟩

/-- the boxed valuation: an upset for any valuation -/
def boxV (V : W → Nat → Prop) (n : Nat) : Up R :=
  ⟨fun w => ∀ v, R w v → V v n, fun _ _ r h u r' => h u (ht _ _ _ r r')⟩

/-- the Gödel–McKinsey–Tarski translation -/
def gmt : Prp.Form → MForm
  | .var n => .box (.var n)
  | .bot => .bot
  | .and a b => .and (gmt a) (gmt b)
  | .or a b => .or (gmt a) (gmt b)
  | .imp a b => .box (.imp (gmt a) (gmt b))

theorem gmt_sem (V : W → Nat → Prop) : (φ : Prp.Form) → ∀ w,
    (Prp.interp (UpHA R hr ht) (boxV R ht V) (UpHA R hr ht).bot φ).p w ↔ sat R V w (gmt φ)
  | .var _, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .and a b, w =>
    ⟨fun h => ⟨(gmt_sem V a w).mp h.1, (gmt_sem V b w).mp h.2⟩,
     fun h => ⟨(gmt_sem V a w).mpr h.1, (gmt_sem V b w).mpr h.2⟩⟩
  | .or a b, w =>
    ⟨fun h => h.elim (fun x => Or.inl ((gmt_sem V a w).mp x)) (fun y => Or.inr ((gmt_sem V b w).mp y)),
     fun h => h.elim (fun x => Or.inl ((gmt_sem V a w).mpr x)) (fun y => Or.inr ((gmt_sem V b w).mpr y))⟩
  | .imp a b, _ =>
    ⟨fun h v r x => (gmt_sem V b v).mp (h v r ((gmt_sem V a v).mpr x)),
     fun h v r x => (gmt_sem V b v).mpr (h v r ((gmt_sem V a v).mp x))⟩

include hr ht in
/-- every intuitionistic theorem becomes, by GMT, valid on every S4 frame -/
theorem gmt_valid {φ : Prp.Form} (d : Prp.PD true (fun _ => False) φ)
    (V : W → Nat → Prop) (w : W) : sat R V w (gmt φ) :=
  (gmt_sem R hr ht V φ w).mp
    (Prp.valid (UpHA R hr ht) d (boxV R ht V) (UpHA R hr ht).bot (fun _ _ _ h => h.elim) w trivial)

end Up

/-- the two-world S4 frame 0 ≤ 1 refutes the GMT image of p ∨ ¬p -/
theorem gmt_lem_fails :
    ¬ sat (fun (a b : Bool) => a = false ∨ b = true) (fun w _ => w = true) false
      (gmt (.or (.var 0) (Prp.neg (.var 0)))) :=
  fun h => h.elim
    (fun x => Bool.noConfusion (x false (Or.inl rfl)))
    (fun x => x true (Or.inl rfl) (fun _ r => r.elim (fun e => Bool.noConfusion e) (fun e => e)))

end Modal

end Found

#print axioms Found.Modal.soundness
#print axioms Found.Modal.t_iff_refl
#print axioms Found.Modal.four_iff_trans
#print axioms Found.Modal.b_iff_symm
#print axioms Found.Modal.five_iff_eucl
#print axioms Found.Modal.eucl_refl_symm
#print axioms Found.Modal.eucl_refl_trans
#print axioms Found.Modal.UpHA
#print axioms Found.Modal.gmt_sem
#print axioms Found.Modal.gmt_valid
#print axioms Found.Modal.gmt_lem_fails
