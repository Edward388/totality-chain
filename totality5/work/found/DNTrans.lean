/-
  T77. found/DNTrans — double-negation translations compared (propositional).

  * Intuitionistically gg φ ↔ ¬¬φ for every formula; propositional Kuroda
    is φ ↦ ¬¬φ, so Gödel–Gentzen and Kuroda agree up to provable equivalence.
  * Glivenko: Γ ⊢_c φ ⟺ gg Γ ⊢_i ¬¬φ; in particular ⊢_c φ ⟺ ⊢_i ¬¬φ.
  * Friedman's A-translation (⊥ ↦ A, p ↦ p ∨ A) preserves intuitionistic
    derivability; first-order Π⁰₂-conservativity uses it in T83.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Classical

namespace Found

namespace Prp

def N (x : Form) : Form := neg (neg x)

/-- intuitionistically, gg φ ↔ ¬¬φ (both directions, in any context) -/
theorem gg_nn : (φ : Form) → ∀ (Θ : Form → Prop),
    PD true Θ (.imp (gg φ) (N φ)) ∧ PD true Θ (.imp (N φ) (gg φ))
  | .var _, _ => ⟨.impI h0, .impI h0⟩
  | .bot, _ => ⟨.impI (.impI (.impE h0 h1)), .impI (.impE h0 (.impI h0))⟩
  | .and a b, _ =>
    ⟨.impI (.impI (.impE (.impE (gg_nn a _).1 (.andE1 h1))
        (.impI (.impE (.impE (gg_nn b _).1 (.andE2 h2)) (.impI (.impE h2 (.andI h1 h0))))))),
     .impI (.andI
        (.impE (gg_nn a _).2 (.impI (.impE h1 (.impI (.impE h1 (.andE1 h0))))))
        (.impE (gg_nn b _).2 (.impI (.impE h1 (.impI (.impE h1 (.andE2 h0)))))))⟩
  | .or a b, _ =>
    ⟨.impI (.impI (.impE h1 (.andI
        (.impI (.impE (.impE (gg_nn a _).1 h0) (.impI (.impE h2 (.orI1 h0)))))
        (.impI (.impE (.impE (gg_nn b _).1 h0) (.impI (.impE h2 (.orI2 h0)))))))),
     .impI (.impI (.impE h1 (.impI (.orE h0
        (.impE (.andE1 h2) (.impE (gg_nn a _).2 (.impI (.impE h0 h1))))
        (.impE (.andE2 h2) (.impE (gg_nn b _).2 (.impI (.impE h0 h1))))))))⟩
  | .imp a b, _ =>
    ⟨.impI (.impI (.impE
        (.impE (gg_nn b _).1 (.impE h1 (.impE (gg_nn a _).2
          (.impI (.impE h1 (.impI (.botE rfl (.impE h1 h0))))))))
        (.impI (.impE h1 (.impI h1))))),
     .impI (.impI (.impE (gg_nn b _).2 (.impI (.impE h2 (.impI
        (.impE (.impE (gg_nn a _).1 h2) (.impI (.impE h2 (.impE h1 h0)))))))))⟩

/-- Glivenko: Γ ⊢_c φ ⟺ gg Γ ⊢_i ¬¬φ -/
theorem glivenko (Γ : Form → Prop) (φ : Form) : CD Γ φ ↔ PD true (GG Γ) (N φ) :=
  ⟨fun d => .impE (gg_nn φ _).1 ((gg_iff Γ φ).mp d),
   fun d => (gg_iff Γ φ).mpr (.impE (gg_nn φ _).2 d)⟩

/-- Glivenko for theorems: ⊢_c φ ⟺ ⊢_i ¬¬φ -/
theorem glivenko0 (φ : Form) : CD (fun _ => False) φ ↔ PD true (fun _ => False) (N φ) :=
  ⟨fun d => mono ((glivenko _ φ).mp d) (fun _ ⟨_, g, _⟩ => g.elim),
   fun d => (glivenko _ φ).mpr (mono d (fun _ g => g.elim))⟩

/-- propositional Kuroda: φ ↦ ¬¬φ; it agrees with Gödel–Gentzen -/
def kuroda (φ : Form) : Form := N φ

theorem kuroda_gg (φ : Form) (Θ : Form → Prop) :
    PD true Θ (.imp (kuroda φ) (gg φ)) ∧ PD true Θ (.imp (gg φ) (kuroda φ)) :=
  ⟨(gg_nn φ Θ).2, (gg_nn φ Θ).1⟩

/-! ## Friedman's A-translation -/

def atr (A : Form) : Form → Form
  | .var n => .or (.var n) A
  | .bot => A
  | .and a b => .and (atr A a) (atr A b)
  | .or a b => .or (atr A a) (atr A b)
  | .imp a b => .imp (atr A a) (atr A b)

theorem efqA (A : Form) : (φ : Form) → ∀ (Θ : Form → Prop), PD true Θ (.imp A (atr A φ))
  | .var _, _ => .impI (.orI2 h0)
  | .bot, _ => .impI h0
  | .and a b, _ => .impI (.andI (.impE (efqA A a _) h0) (.impE (efqA A b _) h0))
  | .or a _, _ => .impI (.orI1 (.impE (efqA A a _) h0))
  | .imp _ b, _ => .impI (.impI (.impE (efqA A b _) h1))

/-- the A-translation preserves intuitionistic derivability -/
theorem atr_sound (A : Form) {Δ : Form → Prop} {φ : Form} (d : PD true Δ φ) :
    ∀ {Θ : Form → Prop}, (∀ x, Δ x → PD true Θ (atr A x)) → PD true Θ (atr A φ) := by
  induction d with
  | hyp g => exact fun h => h _ g
  | @botE _ a _ _ ih => exact fun h => .impE (efqA A a _) (ih h)
  | andI _ _ iha ihb => exact fun h => .andI (iha h) (ihb h)
  | andE1 _ ih => exact fun h => .andE1 (ih h)
  | andE2 _ ih => exact fun h => .andE2 (ih h)
  | orI1 _ ih => exact fun h => .orI1 (ih h)
  | orI2 _ ih => exact fun h => .orI2 (ih h)
  | @orE _ a b _ _ _ _ ih iha ihb =>
    exact fun {Θ} h => .orE (ih h)
      (iha (Θ := ext Θ (atr A a)) (fun x k => k.elim (fun q => q ▸ h0) (fun g => wk (h x g))))
      (ihb (Θ := ext Θ (atr A b)) (fun x k => k.elim (fun q => q ▸ h0) (fun g => wk (h x g))))
  | @impI _ a _ _ ih =>
    exact fun {Θ} h => .impI (ih (Θ := ext Θ (atr A a))
      (fun x k => k.elim (fun q => q ▸ h0) (fun g => wk (h x g))))
  | impE _ _ ihf iha => exact fun h => .impE (ihf h) (iha h)

/-- Friedman's trick, propositional form: from ⊢_i ¬¬p get ⊢_i p via A := p -/
theorem friedman_atom (n : Nat) (d : PD true (fun _ => False) (N (.var n))) :
    PD true (fun _ => False) (.var n) :=
  .impE (atr_sound (.var n) d (fun _ g => g.elim))
    (.impI (.orE h0 h0 h0))

end Prp

end Found

#print axioms Found.Prp.gg_nn
#print axioms Found.Prp.glivenko
#print axioms Found.Prp.glivenko0
#print axioms Found.Prp.kuroda_gg
#print axioms Found.Prp.efqA
#print axioms Found.Prp.atr_sound
#print axioms Found.Prp.friedman_atom
