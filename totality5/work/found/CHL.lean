/-
  T76. found/CHL — Curry–Howard–Lambek.

  * Curry–Howard: a simply typed term is a natural deduction derivation;
    erasing it gives an intuitionistic derivation (T65) of its type read as
    a formula.
  * Lambek: every cartesian closed E-category (T62) is a model of the simply
    typed λ-calculus with βη: terms denote morphisms ⟦Γ⟧ → ⟦A⟧, renaming
    and substitution are composition, and βη-convertible terms denote
    equivalent morphisms.  With the setoid CCC this needs no funext.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Sequent
import found.CCC
import found.Minimal

namespace Found

namespace ND

/-! ## Curry–Howard: terms are derivations -/

def toForm : Ty → Prp.Form
  | .base n => .var n
  | .arr A B => .imp (toForm A) (toForm B)
  | .prod A B => .and (toForm A) (toForm B)

def ctxP (Γ : List Ty) : Prp.Form → Prop := fun x => ∃ B, Nonempty (Var Γ B) ∧ x = toForm B

theorem ctxP_cons (Γ : List Ty) (A : Ty) : ∀ x, ctxP (A :: Γ) x → Prp.ext (ctxP Γ) (toForm A) x :=
  fun _ ⟨B, ⟨v⟩, e⟩ => by
    cases v with
    | z => exact Or.inl e
    | s v => exact Or.inr ⟨B, ⟨v⟩, e⟩

theorem erase {Γ : List Ty} {A : Ty} : Tm Γ A → Prp.PD true (ctxP Γ) (toForm A)
  | .var v => .hyp ⟨_, ⟨v⟩, rfl⟩
  | @Tm.lam _ A' _ t => .impI (Prp.mono (erase t) (ctxP_cons _ A'))
  | .app t u => .impE (erase t) (erase u)
  | .pair t u => .andI (erase t) (erase u)
  | .fst t => .andE1 (erase t)
  | .snd t => .andE2 (erase t)

/-! ## Renaming and substitution of terms -/

def renTm {Γ Δ : List Ty} {A : Ty} (r : Ren Γ Δ) : Tm Γ A → Tm Δ A
  | .var v => .var (r _ v)
  | .lam t => .lam (renTm r.lift t)
  | .app t u => .app (renTm r t) (renTm r u)
  | .pair t u => .pair (renTm r t) (renTm r u)
  | .fst t => .fst (renTm r t)
  | .snd t => .snd (renTm r t)

def Sub (Γ Δ : List Ty) : Type := (X : Ty) → Var Δ X → Tm Γ X

def Sub.lift {Γ Δ : List Ty} {A : Ty} (σ : Sub Γ Δ) : Sub (A :: Γ) (A :: Δ) :=
  fun _ v => match v with
    | .z => .var .z
    | .s v => renTm wk1 (σ _ v)

def subTm {Γ Δ : List Ty} {A : Ty} (σ : Sub Γ Δ) : Tm Δ A → Tm Γ A
  | .var v => σ _ v
  | .lam t => .lam (subTm σ.lift t)
  | .app t u => .app (subTm σ t) (subTm σ u)
  | .pair t u => .pair (subTm σ t) (subTm σ u)
  | .fst t => .fst (subTm σ t)
  | .snd t => .snd (subTm σ t)

def single {Γ : List Ty} {A : Ty} (u : Tm Γ A) : Sub Γ (A :: Γ) :=
  fun _ v => match v with
    | .z => u
    | .s v => .var v

/-- βη-conversion -/
inductive Conv : {Γ : List Ty} → {A : Ty} → Tm Γ A → Tm Γ A → Prop where
  | refl {Γ A} (t : Tm Γ A) : Conv t t
  | symm {Γ A} {t u : Tm Γ A} : Conv t u → Conv u t
  | trans {Γ A} {t u w : Tm Γ A} : Conv t u → Conv u w → Conv t w
  | lam {Γ A B} {t t' : Tm (A :: Γ) B} : Conv t t' → Conv (.lam t) (.lam t')
  | app {Γ A B} {t t' : Tm Γ (.arr A B)} {u u' : Tm Γ A} : Conv t t' → Conv u u' → Conv (.app t u) (.app t' u')
  | pair {Γ A B} {t t' : Tm Γ A} {u u' : Tm Γ B} : Conv t t' → Conv u u' → Conv (.pair t u) (.pair t' u')
  | fst {Γ A B} {t t' : Tm Γ (.prod A B)} : Conv t t' → Conv (.fst t) (.fst t')
  | snd {Γ A B} {t t' : Tm Γ (.prod A B)} : Conv t t' → Conv (.snd t) (.snd t')
  | beta {Γ A B} (t : Tm (A :: Γ) B) (u : Tm Γ A) : Conv (.app (.lam t) u) (subTm (single u) t)
  | eta {Γ A B} (t : Tm Γ (.arr A B)) : Conv (.lam (.app (renTm wk1 t) (.var .z))) t
  | fstβ {Γ A B} (t : Tm Γ A) (u : Tm Γ B) : Conv (.fst (.pair t u)) t
  | sndβ {Γ A B} (t : Tm Γ A) (u : Tm Γ B) : Conv (.snd (.pair t u)) u
  | pairη {Γ A B} (t : Tm Γ (.prod A B)) : Conv (.pair (.fst t) (.snd t)) t

end ND

/-! ## Lambek: interpretation in a CCC -/

namespace CHL

open ND

universe u v

variable {C : ECat.{u, v}} (K : CCC C) (ι : Nat → C.Ob)

theorem pair_comp {x y a b : C.Ob} (P : Product C a b) (f : C.Hom x y) (g : C.Hom y a) (h : C.Hom y b) :
    C.heq (C.comp f (P.pair g h)) (P.pair (C.comp f g) (C.comp f h)) :=
  C.htrans (P.eta _) (P.pair_resp
    (C.htrans (C.assoc _ _ _) (C.rcong f (P.beta1 g h)))
    (C.htrans (C.assoc _ _ _) (C.rcong f (P.beta2 g h))))

def obj : Ty → C.Ob
  | .base n => ι n
  | .arr A B => K.exp (obj A) (obj B)
  | .prod A B => (K.prod (obj A) (obj B)).P

def ctxO : List Ty → C.Ob
  | [] => K.term.one
  | A :: Γ => (K.prod (ctxO Γ) (obj K ι A)).P

def denV : {Γ : List Ty} → {A : Ty} → Var Γ A → C.Hom (ctxO K ι Γ) (obj K ι A)
  | A :: Γ, _, .z => (K.prod (ctxO K ι Γ) (obj K ι A)).p2
  | B :: Γ, _, .s v => C.comp (K.prod (ctxO K ι Γ) (obj K ι B)).p1 (denV v)

def den : {Γ : List Ty} → {A : Ty} → Tm Γ A → C.Hom (ctxO K ι Γ) (obj K ι A)
  | _, _, .var v => denV K ι v
  | _, _, .lam t => K.curry (den t)
  | _, _, @Tm.app _ A B t u =>
    C.comp ((K.prod (K.exp (obj K ι A) (obj K ι B)) (obj K ι A)).pair (den t) (den u)) (K.ev _ _)
  | _, _, .pair t u => (K.prod _ _).pair (den t) (den u)
  | _, _, .fst t => C.comp (den t) (K.prod _ _).p1
  | _, _, .snd t => C.comp (den t) (K.prod _ _).p2

def denR : {Γ Δ : List Ty} → Ren Γ Δ → C.Hom (ctxO K ι Δ) (ctxO K ι Γ)
  | [], _, _ => K.term.bang _
  | A :: Γ, _, r => (K.prod (ctxO K ι Γ) (obj K ι A)).pair (denR (fun X v => r X (.s v))) (denV K ι (r A .z))

def denS : {Γ Δ : List Ty} → Sub Γ Δ → C.Hom (ctxO K ι Γ) (ctxO K ι Δ)
  | _, [], _ => K.term.bang _
  | _, A :: Δ, σ => (K.prod (ctxO K ι Δ) (obj K ι A)).pair (denS (fun X v => σ X (.s v))) (den K ι (σ A .z))

theorem var_ren : {Γ Δ : List Ty} → {X : Ty} → (r : Ren Γ Δ) → (v : Var Γ X) →
    C.heq (denV K ι (r X v)) (C.comp (denR K ι r) (denV K ι v))
  | _ :: _, _, _, _, .z => C.hsymm ((K.prod _ _).beta2 _ _)
  | _ :: _, _, _, r, .s v =>
    C.htrans (var_ren (fun X w => r X (.s w)) v)
      (C.hsymm (C.htrans (C.hsymm (C.assoc _ _ _)) (C.lcong ((K.prod _ _).beta1 _ _) _)))

theorem wk_ren {B : Ty} : {Γ Δ : List Ty} → (r : Ren Γ Δ) →
    C.heq (denR K ι (Γ := Γ) (Δ := B :: Δ) (fun X v => .s (r X v)))
      (C.comp (K.prod (ctxO K ι Δ) (obj K ι B)).p1 (denR K ι r))
  | [], _, _ => C.htrans (K.term.uniq _) (C.hsymm (K.term.uniq _))
  | _ :: _, _, r =>
    C.htrans ((K.prod _ _).pair_resp (wk_ren (fun X v => r X (.s v))) (C.hrefl _))
      (C.hsymm (pair_comp _ _ _ _))

theorem lift_ren {A : Ty} {Γ Δ : List Ty} (r : Ren Γ Δ) :
    C.heq (denR K ι (Ren.lift (A := A) r)) (K.times (obj K ι A) (denR K ι r)) :=
  (K.prod _ _).pair_resp (wk_ren K ι r) (C.hrefl _)

theorem id_ren : (Γ : List Ty) → C.heq (denR K ι (Γ := Γ) (fun _ v => v)) (C.id _)
  | [] => C.htrans (K.term.uniq _) (C.hsymm (K.term.uniq _))
  | _ :: Γ =>
    C.htrans ((K.prod _ _).pair_resp
        (C.htrans (wk_ren K ι (Γ := Γ) (fun _ v => v))
          (C.htrans (C.rcong _ (id_ren Γ)) (C.htrans (C.comp_id _) (C.hsymm (C.id_comp _)))))
        (C.hsymm (C.id_comp _)))
      (C.hsymm ((K.prod _ _).eta _))

theorem ren_den : {Γ Δ : List Ty} → {A : Ty} → (r : Ren Γ Δ) → (t : Tm Γ A) →
    C.heq (den K ι (renTm r t)) (C.comp (denR K ι r) (den K ι t))
  | _, _, _, r, .var v => var_ren K ι r v
  | _, _, _, r, @Tm.lam _ A _ t =>
    C.htrans (K.curry_resp (C.htrans (ren_den r.lift t) (C.lcong (lift_ren K ι (A := A) r) _)))
      ((K.adj (obj K ι A)).nat_l (denR K ι r) (den K ι t))
  | _, _, _, r, .app t u =>
    C.htrans (C.lcong ((K.prod _ _).pair_resp (ren_den r t) (ren_den r u)) _)
      (C.htrans (C.lcong (C.hsymm (pair_comp _ _ _ _)) _) (C.assoc _ _ _))
  | _, _, _, r, .pair t u =>
    C.htrans ((K.prod _ _).pair_resp (ren_den r t) (ren_den r u)) (C.hsymm (pair_comp _ _ _ _))
  | _, _, _, r, .fst t => C.htrans (C.lcong (ren_den r t) _) (C.assoc _ _ _)
  | _, _, _, r, .snd t => C.htrans (C.lcong (ren_den r t) _) (C.assoc _ _ _)

theorem wk1_den {B : Ty} {Γ : List Ty} :
    C.heq (denR K ι (wk1 (Γ := Γ) (B := B))) (K.prod (ctxO K ι Γ) (obj K ι B)).p1 :=
  C.htrans (wk_ren K ι (B := B) (fun _ v => v)) (C.htrans (C.rcong _ (id_ren K ι Γ)) (C.comp_id _))

theorem var_sub : {Γ Δ : List Ty} → {X : Ty} → (σ : Sub Γ Δ) → (v : Var Δ X) →
    C.heq (den K ι (σ X v)) (C.comp (denS K ι σ) (denV K ι v))
  | _, _ :: _, _, _, .z => C.hsymm ((K.prod _ _).beta2 _ _)
  | _, _ :: _, _, σ, .s v =>
    C.htrans (var_sub (fun X w => σ X (.s w)) v)
      (C.hsymm (C.htrans (C.hsymm (C.assoc _ _ _)) (C.lcong ((K.prod _ _).beta1 _ _) _)))

theorem wk_sub {B : Ty} : {Γ Δ : List Ty} → (σ : Sub Γ Δ) →
    C.heq (denS K ι (Γ := B :: Γ) (Δ := Δ) (fun X v => renTm wk1 (σ X v)))
      (C.comp (K.prod (ctxO K ι Γ) (obj K ι B)).p1 (denS K ι σ))
  | _, [], _ => C.htrans (K.term.uniq _) (C.hsymm (K.term.uniq _))
  | _, _ :: _, σ =>
    C.htrans ((K.prod _ _).pair_resp (wk_sub (fun X v => σ X (.s v)))
        (C.htrans (ren_den K ι wk1 _) (C.lcong (wk1_den K ι) _)))
      (C.hsymm (pair_comp _ _ _ _))

theorem lift_sub {A : Ty} {Γ Δ : List Ty} (σ : Sub Γ Δ) :
    C.heq (denS K ι (Sub.lift (A := A) σ)) (K.times (obj K ι A) (denS K ι σ)) :=
  (K.prod _ _).pair_resp (wk_sub K ι σ) (C.hrefl _)

theorem sub_den : {Γ Δ : List Ty} → {A : Ty} → (σ : Sub Γ Δ) → (t : Tm Δ A) →
    C.heq (den K ι (subTm σ t)) (C.comp (denS K ι σ) (den K ι t))
  | _, _, _, σ, .var v => var_sub K ι σ v
  | _, _, _, σ, @Tm.lam _ A _ t =>
    C.htrans (K.curry_resp (C.htrans (sub_den σ.lift t) (C.lcong (lift_sub K ι (A := A) σ) _)))
      ((K.adj (obj K ι A)).nat_l (denS K ι σ) (den K ι t))
  | _, _, _, σ, .app t u =>
    C.htrans (C.lcong ((K.prod _ _).pair_resp (sub_den σ t) (sub_den σ u)) _)
      (C.htrans (C.lcong (C.hsymm (pair_comp _ _ _ _)) _) (C.assoc _ _ _))
  | _, _, _, σ, .pair t u =>
    C.htrans ((K.prod _ _).pair_resp (sub_den σ t) (sub_den σ u)) (C.hsymm (pair_comp _ _ _ _))
  | _, _, _, σ, .fst t => C.htrans (C.lcong (sub_den σ t) _) (C.assoc _ _ _)
  | _, _, _, σ, .snd t => C.htrans (C.lcong (sub_den σ t) _) (C.assoc _ _ _)

theorem varsub_ren : {Γ Δ : List Ty} → (r : Ren Δ Γ) →
    C.heq (denS K ι (Γ := Γ) (Δ := Δ) (fun X v => .var (r X v))) (denR K ι r)
  | _, [], _ => C.hrefl _
  | _, _ :: _, r => (K.prod _ _).pair_resp (varsub_ren (fun X v => r X (.s v))) (C.hrefl _)

theorem single_den {Γ : List Ty} {A : Ty} (u : Tm Γ A) :
    C.heq (denS K ι (single u)) ((K.prod (ctxO K ι Γ) (obj K ι A)).pair (C.id _) (den K ι u)) :=
  (K.prod _ _).pair_resp (C.htrans (varsub_ren K ι (fun _ v => v)) (id_ren K ι Γ)) (C.hrefl _)

/-- Lambek soundness: βη-convertible terms denote equivalent morphisms in every CCC -/
theorem conv_sound {Γ : List Ty} {A : Ty} {t t' : Tm Γ A} (h : Conv t t') :
    C.heq (den K ι t) (den K ι t') := by
  induction h with
  | refl t => exact C.hrefl _
  | symm _ ih => exact C.hsymm ih
  | trans _ _ ih₁ ih₂ => exact C.htrans ih₁ ih₂
  | lam _ ih => exact K.curry_resp ih
  | app _ _ ih₁ ih₂ => exact C.lcong ((K.prod _ _).pair_resp ih₁ ih₂) _
  | pair _ _ ih₁ ih₂ => exact (K.prod _ _).pair_resp ih₁ ih₂
  | fst _ ih => exact C.lcong ih _
  | snd _ ih => exact C.lcong ih _
  | @beta Γ A B t u =>
    have e1 : C.heq ((K.prod (K.exp (obj K ι A) (obj K ι B)) (obj K ι A)).pair (K.curry (den K ι t)) (den K ι u))
        (C.comp ((K.prod (ctxO K ι Γ) (obj K ι A)).pair (C.id _) (den K ι u)) (K.times (obj K ι A) (K.curry (den K ι t)))) :=
      C.hsymm (C.htrans (pair_comp _ _ _ _) ((K.prod _ _).pair_resp
        (C.htrans (C.hsymm (C.assoc _ _ _)) (C.htrans (C.lcong ((K.prod _ _).beta1 _ _) _) (C.id_comp _)))
        ((K.prod _ _).beta2 _ _)))
    exact C.htrans (C.lcong e1 _) (C.htrans (C.assoc _ _ _)
      (C.htrans (C.rcong _ (K.beta (den K ι t)))
        (C.hsymm (C.htrans (sub_den K ι (single u) t) (C.lcong (single_den K ι u) _)))))
  | @eta Γ A B t =>
    exact C.htrans (K.curry_resp (C.lcong ((K.prod _ _).pair_resp
        (C.htrans (ren_den K ι wk1 t) (C.lcong (wk1_den K ι) _)) (C.hrefl _)) _)) (K.eta (den K ι t))
  | fstβ t u => exact (K.prod _ _).beta1 _ _
  | sndβ t u => exact (K.prod _ _).beta2 _ _
  | pairη t => exact C.hsymm ((K.prod _ _).eta _)

end CHL

end Found

#print axioms Found.ND.erase
#print axioms Found.ND.renTm
#print axioms Found.ND.subTm
#print axioms Found.CHL.pair_comp
#print axioms Found.CHL.var_ren
#print axioms Found.CHL.wk_ren
#print axioms Found.CHL.lift_ren
#print axioms Found.CHL.id_ren
#print axioms Found.CHL.ren_den
#print axioms Found.CHL.wk1_den
#print axioms Found.CHL.var_sub
#print axioms Found.CHL.wk_sub
#print axioms Found.CHL.lift_sub
#print axioms Found.CHL.sub_den
#print axioms Found.CHL.varsub_ren
#print axioms Found.CHL.single_den
#print axioms Found.CHL.conv_sound
#print axioms Found.ND.ctxP_cons
