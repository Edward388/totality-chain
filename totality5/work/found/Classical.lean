/-
  T66. found/Classical — classical logic as a condition, and the
  Gödel–Gentzen double-negation translation (propositional).

  * Classical derivability: intuitionistic derivability from Γ plus all
    instances of ¬¬a → a.
  * Condition in the frame: classical logic is sound in every Boolean
    Heyting algebra (¬¬a ≤ a); Ω = (Prop, ↔) is Boolean exactly when
    ¬¬p → p holds for all p; the three-element algebra is not Boolean.
  * Gödel–Gentzen: Γ ⊢_c φ ⟺ gg Γ ⊢_i gg φ (sound and faithful).
  * Classical logic proves p ∨ ¬p (which intuitionistic logic does not, T65).

  No classical axiom is assumed: excluded middle only appears through the
  translation, as a hypothesis set or as a Boolean condition.
  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Minimal


universe u

namespace Found

namespace Prp

def DNE (Γ : Form → Prop) : Form → Prop :=
  fun x => Γ x ∨ ∃ a, x = .imp (neg (neg a)) a

/-- classical derivability -/
def CD (Γ : Form → Prop) (φ : Form) : Prop := PD true (DNE Γ) φ

def HasDNE (Δ : Form → Prop) : Prop := ∀ a, Δ (.imp (neg (neg a)) a)

theorem hasDNE_ext {Δ : Form → Prop} (h : HasDNE Δ) (b : Form) : HasDNE (ext Δ b) :=
  fun a => Or.inr (h a)

section Hyps
variable {I : Bool} {Δ : Form → Prop} {a b c d : Form}
theorem h0 : PD I (ext Δ a) a := .hyp (Or.inl rfl)
theorem h1 : PD I (ext (ext Δ a) b) a := .hyp (Or.inr (Or.inl rfl))
theorem h2 : PD I (ext (ext (ext Δ a) b) c) a := .hyp (Or.inr (Or.inr (Or.inl rfl)))
theorem wk {φ : Form} (d : PD I Δ φ) : PD I (ext Δ a) φ := mono d (fun _ k => Or.inr k)
end Hyps

/-! ## Gödel–Gentzen -/

def gg : Form → Form
  | .var n => neg (neg (.var n))
  | .bot => .bot
  | .and a b => .and (gg a) (gg b)
  | .or a b => neg (.and (neg (gg a)) (neg (gg b)))
  | .imp a b => .imp (gg a) (gg b)

/-- ¬¬¬A → ¬A -/
theorem tn (Θ : Form → Prop) (A : Form) : PD true Θ (.imp (neg (neg (neg A))) (neg A)) :=
  .impI (.impI (.impE h1 (.impI (.impE h0 h1))))

/-- every translated formula is ¬¬-stable, intuitionistically -/
theorem stable : (φ : Form) → ∀ (Θ : Form → Prop), PD true Θ (.imp (neg (neg (gg φ))) (gg φ))
  | .var _, Θ => tn Θ _
  | .bot, _ => .impI (.impE h0 (.impI h0))
  | .and a b, _ =>
    .impI (.andI
      (.impE (stable a _) (.impI (.impE h1 (.impI (.impE h1 (.andE1 h0))))))
      (.impE (stable b _) (.impI (.impE h1 (.impI (.impE h1 (.andE2 h0)))))))
  | .or _ _, Θ => tn Θ _
  | .imp _ b, _ =>
    .impI (.impI (.impE (stable b _)
      (.impI (.impE h2 (.impI (.impE h1 (.impE h0 h2)))))))

/-- soundness of the translation, in cut form -/
theorem gg_sound {Δ : Form → Prop} {φ : Form} (d : PD true Δ φ) :
    ∀ {Θ : Form → Prop}, (∀ x, Δ x → PD true Θ (gg x)) → PD true Θ (gg φ) := by
  induction d with
  | hyp g => exact fun h => h _ g
  | botE _ _ ih => exact fun h => .botE rfl (ih h)
  | andI _ _ iha ihb => exact fun h => .andI (iha h) (ihb h)
  | andE1 _ ih => exact fun h => .andE1 (ih h)
  | andE2 _ ih => exact fun h => .andE2 (ih h)
  | orI1 _ ih => exact fun h => .impI (.impE (.andE1 h0) (wk (ih h)))
  | orI2 _ ih => exact fun h => .impI (.impE (.andE2 h0) (wk (ih h)))
  | @orE _ a b c _ _ _ ih iha ihb =>
    exact fun {Θ} h =>
      have ext_h : ∀ (e : Form), ∀ x, ext _ e x → PD true (ext Θ (gg e)) (gg x) :=
        fun _ x k => k.elim (fun q => q ▸ h0) (fun g => wk (h x g))
      have ca := iha (Θ := ext Θ (gg a)) (ext_h a)
      have cb := ihb (Θ := ext Θ (gg b)) (ext_h b)
      have inc : ∀ (e : Form), ∀ x, ext Θ (gg e) x → ext (ext Θ (neg (gg c))) (gg e) x :=
        fun _ x k => k.elim Or.inl (fun g => Or.inr (Or.inr g))
      .impE (stable c Θ) (.impI (.impE (wk (ih h))
        (.andI (.impI (.impE h1 (mono ca (inc a)))) (.impI (.impE h1 (mono cb (inc b)))))))
  | @impI _ a _ _ ih =>
    exact fun {Θ} h => .impI (ih (Θ := ext Θ (gg a))
      (fun x k => k.elim (fun q => q ▸ h0) (fun g => wk (h x g))))
  | impE _ _ ihf iha => exact fun h => .impE (ihf h) (iha h)

/-- classically, every formula is equivalent to its translation -/
theorem gg_eqv : (φ : Form) → ∀ {Δ : Form → Prop}, HasDNE Δ →
    PD true Δ (.imp φ (gg φ)) ∧ PD true Δ (.imp (gg φ) φ)
  | .var _, _, hD => ⟨.impI (.impI (.impE h0 h1)), .hyp (hD _)⟩
  | .bot, _, _ => ⟨.impI h0, .impI h0⟩
  | .and a b, _, hD =>
    ⟨.impI (.andI (.impE (gg_eqv a (hasDNE_ext hD _)).1 (.andE1 h0))
                  (.impE (gg_eqv b (hasDNE_ext hD _)).1 (.andE2 h0))),
     .impI (.andI (.impE (gg_eqv a (hasDNE_ext hD _)).2 (.andE1 h0))
                  (.impE (gg_eqv b (hasDNE_ext hD _)).2 (.andE2 h0)))⟩
  | .or a b, _, hD =>
    ⟨.impI (.impI (.orE h1
        (.impE (.andE1 h1) (.impE (gg_eqv a (hasDNE_ext (hasDNE_ext (hasDNE_ext hD _) _) _)).1 h0))
        (.impE (.andE2 h1) (.impE (gg_eqv b (hasDNE_ext (hasDNE_ext (hasDNE_ext hD _) _) _)).1 h0)))),
     .impI (.impE (.hyp (hasDNE_ext hD _ (.or a b)))
       (.impI (.impE h1 (.andI
         (.impI (.impE h1 (.orI1 (.impE (gg_eqv a (hasDNE_ext (hasDNE_ext (hasDNE_ext hD _) _) _)).2 h0))))
         (.impI (.impE h1 (.orI2 (.impE (gg_eqv b (hasDNE_ext (hasDNE_ext (hasDNE_ext hD _) _) _)).2 h0))))))))⟩
  | .imp a b, _, hD =>
    ⟨.impI (.impI (.impE (gg_eqv b (hasDNE_ext (hasDNE_ext hD _) _)).1
        (.impE h1 (.impE (gg_eqv a (hasDNE_ext (hasDNE_ext hD _) _)).2 h0)))),
     .impI (.impI (.impE (gg_eqv b (hasDNE_ext (hasDNE_ext hD _) _)).2
        (.impE h1 (.impE (gg_eqv a (hasDNE_ext (hasDNE_ext hD _) _)).1 h0))))⟩

def GG (Γ : Form → Prop) : Form → Prop := fun x => ∃ y, Γ y ∧ x = gg y

theorem dne_has (Γ : Form → Prop) : HasDNE (DNE Γ) := fun a => Or.inr ⟨a, rfl⟩

/-- Gödel–Gentzen: classical ⊢ φ from Γ iff intuitionistic ⊢ gg φ from gg Γ -/
theorem gg_iff (Γ : Form → Prop) (φ : Form) : CD Γ φ ↔ PD true (GG Γ) (gg φ) :=
  ⟨fun d => gg_sound d (fun x k => k.elim (fun g => .hyp ⟨x, g, rfl⟩)
      (fun ⟨a, q⟩ => q ▸ stable a (GG Γ))),
   fun d => .impE (gg_eqv φ (dne_has Γ)).2
      (cut d (fun _ ⟨y, g, q⟩ => q ▸ .impE (gg_eqv y (dne_has Γ)).1 (.hyp (Or.inl g))))⟩

/-- classical logic proves excluded middle -/
theorem cd_lem (Γ : Form → Prop) (p : Form) : CD Γ (.or p (neg p)) :=
  .impE (.hyp (dne_has Γ _)) (.impI (.impE h0 (.orI2 (.impI (.impE h1 (.orI1 h0))))))

/-! ## The Boolean condition -/

def Boolean (H : HA.{u}) : Prop := ∀ a, H.le (H.neg (H.neg a)) a

/-- classical logic is sound in every Boolean Heyting algebra -/
theorem cd_sound (H : HA.{u}) (hB : Boolean H) {φ : Form} (d : CD (fun _ => False) φ)
    (v : Nat → H.car) : H.le H.top (interp H v H.bot φ) :=
  soundness H d v H.bot (fun _ => H.bot_le) H.top (fun _ k => k.elim (fun g => g.elim)
    (fun ⟨_, q⟩ => q ▸ H.imp_adj.mp (H.le_trans (H.meet_r _ _) (hB _))))

/-- Ω is Boolean exactly when double negation elimination holds for all propositions -/
theorem omega_boolean_iff : Boolean OmegaHA ↔ ∀ p : Prop, ¬¬p → p := Iff.rfl

theorem three_not_boolean : ¬ Boolean Three.HA3 := fun h => h Three.h

end Prp

end Found

#print axioms Found.Prp.tn
#print axioms Found.Prp.stable
#print axioms Found.Prp.gg_sound
#print axioms Found.Prp.gg_eqv
#print axioms Found.Prp.gg_iff
#print axioms Found.Prp.cd_lem
#print axioms Found.Prp.cd_sound
#print axioms Found.Prp.omega_boolean_iff
#print axioms Found.Prp.three_not_boolean
#print axioms Found.Prp.hasDNE_ext
#print axioms Found.Prp.h0
#print axioms Found.Prp.h1
#print axioms Found.Prp.h2
#print axioms Found.Prp.wk
#print axioms Found.Prp.dne_has
