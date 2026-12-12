/-
  T183. found/Process — process calculi (CCS, CSP, π) as a point: labelled
  transition systems on the relation coordinate; processes are states up
  to strong bisimilarity (the same coinductive quotient as T105, labelled).
  * Bisimilarity is an equivalence.
  * Hennessy–Milner (invariance): bisimilar states satisfy the same
    Hennessy–Milner formulas — the line processes ↔ multimodal K.
  The concrete calculi are syntaxes whose operational semantics is an LTS
  (recorded as lines; not re-proved).

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: bisimilarity ∃ S (impredicative Prop).
-/

namespace Found

namespace Proc

universe u v

variable {L : Type u} {S : Type v} (T : S → L → S → Prop)

def Bisim (B : S → S → Prop) : Prop :=
  ∀ p q, B p q → (∀ a p', T p a p' → ∃ q', T q a q' ∧ B p' q') ∧ (∀ a q', T q a q' → ∃ p', T p a p' ∧ B p' q')

def Bisimilar (p q : S) : Prop := ∃ B, Bisim T B ∧ B p q

theorem bis_refl (p : S) : Bisimilar T p p :=
  ⟨fun a b => a = b, fun a b e => by
    cases e
    exact ⟨fun c a' h => ⟨a', h, rfl⟩, fun c a' h => ⟨a', h, rfl⟩⟩, rfl⟩

theorem bis_symm {p q : S} (h : Bisimilar T p q) : Bisimilar T q p :=
  match h with
  | ⟨B, hB, b⟩ => ⟨fun x y => B y x, fun x y bxy =>
      ⟨fun a x' t => match (hB y x bxy).2 a x' t with | ⟨y', t', b'⟩ => ⟨y', t', b'⟩,
       fun a y' t => match (hB y x bxy).1 a y' t with | ⟨x', t', b'⟩ => ⟨x', t', b'⟩⟩, b⟩

theorem bis_trans {p q r : S} (h : Bisimilar T p q) (k : Bisimilar T q r) : Bisimilar T p r :=
  match h, k with
  | ⟨B, hB, b⟩, ⟨C, hC, c⟩ =>
    ⟨fun x z => ∃ y, B x y ∧ C y z, fun x z ⟨y, bxy, cyz⟩ =>
      ⟨fun a x' t => match (hB x y bxy).1 a x' t with
         | ⟨y', t', b'⟩ => match (hC y z cyz).1 a y' t' with
           | ⟨z', t'', c'⟩ => ⟨z', t'', y', b', c'⟩,
       fun a z' t => match (hC y z cyz).2 a z' t with
         | ⟨y', t', c'⟩ => match (hB x y bxy).2 a y' t' with
           | ⟨x', t'', b'⟩ => ⟨x', t'', y', b', c'⟩⟩, ⟨q, b, c⟩⟩

/-- Hennessy–Milner formulas -/
inductive HML (L : Type u) where
  | tt : HML L
  | neg : HML L → HML L
  | and : HML L → HML L → HML L
  | dia : L → HML L → HML L

def sat : S → HML L → Prop
  | _, .tt => True
  | p, .neg φ => ¬ sat p φ
  | p, .and φ ψ => sat p φ ∧ sat p ψ
  | p, .dia a φ => ∃ p', T p a p' ∧ sat p' φ

/-- invariance: bisimilar states satisfy the same HML formulas -/
theorem hm_invariance (B : S → S → Prop) (hB : Bisim T B) :
    (φ : HML L) → ∀ p q, B p q → (sat T p φ ↔ sat T q φ)
  | .tt, _, _, _ => Iff.rfl
  | .neg φ, p, q, b => ⟨fun h hq => h ((hm_invariance B hB φ p q b).mpr hq),
                        fun h hp => h ((hm_invariance B hB φ p q b).mp hp)⟩
  | .and φ ψ, p, q, b => ⟨fun h => ⟨(hm_invariance B hB φ p q b).mp h.1, (hm_invariance B hB ψ p q b).mp h.2⟩,
                          fun h => ⟨(hm_invariance B hB φ p q b).mpr h.1, (hm_invariance B hB ψ p q b).mpr h.2⟩⟩
  | .dia a φ, p, q, b =>
    ⟨fun ⟨p', t, h⟩ => match (hB p q b).1 a p' t with
       | ⟨q', t', b'⟩ => ⟨q', t', (hm_invariance B hB φ p' q' b').mp h⟩,
     fun ⟨q', t, h⟩ => match (hB p q b).2 a q' t with
       | ⟨p', t', b'⟩ => ⟨p', t', (hm_invariance B hB φ p' q' b').mpr h⟩⟩

end Proc

end Found

#print axioms Found.Proc.bis_refl
#print axioms Found.Proc.bis_symm
#print axioms Found.Proc.bis_trans
#print axioms Found.Proc.hm_invariance
