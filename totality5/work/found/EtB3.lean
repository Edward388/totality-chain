/-
  T209 (Lawvere–Mitchell), direction B, part 3. found/EtB3 — the internal
  language of an ETCS model and its power objects:
  * typed contexts (lists of objects, read as iterated products), variables,
    terms (variables, arrows applied to terms, pairs, constant points) and
    formulas (equations, truth of an Ω-term, ⊥, ∧, ∨, →, ∀ and ∃ over an
    object); every formula is an internal predicate of its context;
  * power objects P A = Ω^A: membership, comprehension (every internal
    predicate on C × A is a family C → P A), extensionality of their points.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB2

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

inductive Ix : List E.Obj → E.Obj → Type where
  | z {Γ : List E.Obj} {A : E.Obj} : Ix (A :: Γ) A
  | s {Γ : List E.Obj} {A B : E.Obj} : Ix Γ A → Ix (B :: Γ) A

def ctx : List E.Obj → E.Obj
  | [] => E.one
  | A :: Γ => E.prod (ctx Γ) A

def vden : {Γ : List E.Obj} → {A : E.Obj} → Ix E Γ A → E.Hom (ctx E Γ) A
  | _ :: _, _, .z => E.p2
  | _ :: _, _, .s i => E.comp (vden i) E.p1

inductive Tm (Γ : List E.Obj) : E.Obj → Type where
  | var {A : E.Obj} : Ix E Γ A → Tm Γ A
  | ap {A B : E.Obj} : E.Hom A B → Tm Γ A → Tm Γ B
  | pr {A B : E.Obj} : Tm Γ A → Tm Γ B → Tm Γ (E.prod A B)
  | cst {A : E.Obj} : E.Hom E.one A → Tm Γ A

def den {Γ : List E.Obj} : {A : E.Obj} → Tm E Γ A → E.Hom (ctx E Γ) A
  | _, .var i => vden E i
  | _, .ap f t => E.comp f (den t)
  | _, .pr t u => E.pair (den t) (den u)
  | _, .cst a => E.comp a (E.bang _)

inductive Fm : List E.Obj → Type where
  | eq {Γ : List E.Obj} {A : E.Obj} : Tm E Γ A → Tm E Γ A → Fm Γ
  | tr {Γ : List E.Obj} : Tm E Γ E.Ω → Fm Γ
  | bot {Γ : List E.Obj} : Fm Γ
  | and {Γ : List E.Obj} : Fm Γ → Fm Γ → Fm Γ
  | or {Γ : List E.Obj} : Fm Γ → Fm Γ → Fm Γ
  | imp {Γ : List E.Obj} : Fm Γ → Fm Γ → Fm Γ
  | all {Γ : List E.Obj} (A : E.Obj) : Fm (A :: Γ) → Fm Γ
  | ex {Γ : List E.Obj} (A : E.Obj) : Fm (A :: Γ) → Fm Γ

def sem : {Γ : List E.Obj} → Fm E Γ → E.Hom E.one (ctx E Γ) → Prop
  | _, .eq t u, e => E.comp (den E t) e = E.comp (den E u) e
  | _, .tr t, e => E.comp (den E t) e = E.tru
  | _, .bot, _ => False
  | _, .and φ ψ, e => sem φ e ∧ sem ψ e
  | _, .or φ ψ, e => sem φ e ∨ sem ψ e
  | _, .imp φ ψ, e => sem φ e → sem ψ e
  | _, .all A φ, e => ∀ a : E.Hom E.one A, sem φ (E.pair e a)
  | _, .ex A φ, e => ∃ a : E.Hom E.one A, sem φ (E.pair e a)

/-- every formula is internal -/
theorem int_sem (K : CP.Classical') : {Γ : List E.Obj} → (φ : Fm E Γ) → Int E (sem E φ)
  | _, .eq t u => int_eq E (den E t) (den E u)
  | _, .tr t => int_resp E (fun x => by
      show E.comp (den E t) x = E.comp (E.comp E.tru (E.bang _)) x ↔ _
      rw [const_pt]; exact Iff.rfl) (int_eq E (den E t) (E.comp E.tru (E.bang _)))
  | _, .bot => int_false E _
  | _, .and φ ψ => int_and E (int_sem K φ) (int_sem K ψ)
  | _, .or φ ψ => int_or E K (int_sem K φ) (int_sem K ψ)
  | _, .imp φ ψ => int_imp E K (int_sem K φ) (int_sem K ψ)
  | _, .all _ φ => int_all E (int_sem K φ)
  | _, .ex _ φ => int_ex E K (int_sem K φ)

/-! ## computing terms at a point -/

theorem vz_pt {Γ : List E.Obj} {A : E.Obj} (e : E.Hom E.one (ctx E Γ)) (a : E.Hom E.one A) :
    E.comp (vden E (Γ := A :: Γ) .z) (E.pair e a) = a := E.p2_pair e a

theorem vs_pt {Γ : List E.Obj} {A B : E.Obj} (i : Ix E Γ A) (e : E.Hom E.one (ctx E Γ)) (b : E.Hom E.one B) :
    E.comp (vden E (Γ := B :: Γ) (.s i)) (E.pair e b) = E.comp (vden E i) e := by
  show E.comp (E.comp (vden E i) E.p1) (E.pair e b) = _
  rw [← E.assoc, E.p1_pair]

theorem ap_pt {Γ : List E.Obj} {A B : E.Obj} (f : E.Hom A B) (t : Tm E Γ A) (e : E.Hom E.one (ctx E Γ)) :
    E.comp (den E (.ap f t)) e = E.comp f (E.comp (den E t) e) := (E.assoc _ _ _).symm

theorem pr_pt {Γ : List E.Obj} {A B : E.Obj} (t : Tm E Γ A) (u : Tm E Γ B) (e : E.Hom E.one (ctx E Γ)) :
    E.comp (den E (.pr t u)) e = E.pair (E.comp (den E t) e) (E.comp (den E u) e) := pair_comp E _ _ _

theorem cst_pt {Γ : List E.Obj} {A : E.Obj} (a : E.Hom E.one A) (e : E.Hom E.one (ctx E Γ)) :
    E.comp (den E (Γ := Γ) (.cst a)) e = a := const_pt E a e

theorem var_pt {Γ : List E.Obj} {A : E.Obj} (i : Ix E Γ A) (e : E.Hom E.one (ctx E Γ)) :
    E.comp (den E (.var i)) e = E.comp (vden E i) e := rfl

/-! ## power objects -/

abbrev P (A : E.Obj) : E.Obj := E.exp E.Ω A

/-- membership a ∈ s for points -/
def Mem {A : E.Obj} (a : E.Hom E.one A) (s : E.Hom E.one (P E A)) : Prop := E.comp E.ev (E.pair s a) = E.tru

theorem ev_cur_pt {C A B : E.Obj} (χ : E.Hom (E.prod C A) B) (c : E.Hom E.one C) (a : E.Hom E.one A) :
    E.comp E.ev (E.pair (E.comp (E.cur χ) c) a) = E.comp χ (E.pair c a) := by
  have h : E.comp χ (E.pair c a) = E.comp (E.comp E.ev (E.pair (E.comp (E.cur χ) E.p1) E.p2)) (E.pair c a) := by
    rw [E.ev_cur]
  rw [h, ← E.assoc, pair_comp, E.p2_pair, ← E.assoc (E.cur χ), E.p1_pair]

/-- comprehension: an internal family of subsets -/
theorem compr {C A : E.Obj} {Q : E.Hom E.one (E.prod C A) → Prop} (h : Int E Q) :
    ∃ f : E.Hom C (P E A), ∀ c a, Mem E a (E.comp f c) ↔ Q (E.pair c a) :=
  match h with
  | ⟨χ, e⟩ => ⟨E.cur χ, fun c a => by
      show E.comp E.ev (E.pair (E.comp (E.cur χ) c) a) = E.tru ↔ _
      rw [ev_cur_pt]
      exact (e _).symm⟩

/-- comprehension for a single subset -/
theorem compr1 {A : E.Obj} {Q : E.Hom E.one A → Prop} (h : Int E Q) : ∃ s : E.Hom E.one (P E A), ∀ a, Mem E a s ↔ Q a :=
  match compr E (Q := fun w => Q (E.comp E.p2 w)) (int_pre E h E.p2) with
  | ⟨f, hf⟩ => ⟨E.comp f (E.id E.one), fun a => (hf (E.id E.one) a).trans (by rw [E.p2_pair])⟩

/-- extensionality of points of a power object -/
theorem pext (K : CP.Classical') {A : E.Obj} {s t : E.Hom E.one (P E A)} (h : ∀ a, Mem E a s ↔ Mem E a t) : s = t := by
  have es : s = E.cur (E.comp E.ev (E.pair (E.comp s E.p1) E.p2)) := E.cur_u _ s rfl
  have et : t = E.cur (E.comp E.ev (E.pair (E.comp t E.p1) E.p2)) := E.cur_u _ t rfl
  rw [es, et]
  apply congrArg E.cur
  apply E.wp
  intro w
  rw [pt1 E w, ← E.assoc, ← E.assoc, pair_comp, pair_comp, ← E.assoc s E.p1, ← E.assoc t E.p1, E.p1_pair, E.p2_pair,
    E.id_r, E.id_r]
  have hs := two_valued E K (E.comp E.ev (E.pair s (E.comp E.p2 w)))
  have ht := two_valued E K (E.comp E.ev (E.pair t (E.comp E.p2 w)))
  have ha := h (E.comp E.p2 w)
  match hs, ht with
  | .inl a, .inl b => exact a.trans b.symm
  | .inr a, .inr b => exact a.trans b.symm
  | .inl a, .inr b => exact ((fls_ne E) (b.symm.trans (ha.1 a))).elim
  | .inr a, .inl b => exact ((fls_ne E) (a.symm.trans (ha.2 b))).elim

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.int_sem
#print axioms Found.ETB.ETCS.vz_pt
#print axioms Found.ETB.ETCS.vs_pt
#print axioms Found.ETB.ETCS.ap_pt
#print axioms Found.ETB.ETCS.pr_pt
#print axioms Found.ETB.ETCS.cst_pt
#print axioms Found.ETB.ETCS.var_pt
#print axioms Found.ETB.ETCS.ev_cur_pt
#print axioms Found.ETB.ETCS.compr
#print axioms Found.ETB.ETCS.compr1
#print axioms Found.ETB.ETCS.pext
