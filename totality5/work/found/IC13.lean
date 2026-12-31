/-
  T153 ((infinity,1)-categories), part 13. found/IC13 — sections of maps
  with the boundary lifting property, I: the construction.  For π : E -> K
  (inside the classical point at universe w: excluded middle and an
  extensional choice operator, as hypothesis variables) define a candidate
  section sec by recursion on dimension: a degenerate simplex τ = η^* τ0
  (Eilenberg–Zilber, chosen) goes to η^* sec(τ0); a non-degenerate one goes
  to a chosen lift of τ whose faces are the sections of the faces of τ.
  Unfolding lemmas for sec.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC12

namespace Found

namespace IC

open Simp

universe w

/-- the classical point at universe w: excluded middle and an extensional choice operator -/
structure ClW where
  lem : ∀ p : Prop, p ∨ ¬ p
  ch : ∀ {α : Type w} (P : α → Prop), (∃ x, P x) → α
  ch_spec : ∀ {α : Type w} (P : α → Prop) (h : ∃ x, P x), P (ch P h)
  ch_ext : ∀ {α : Type w} (P Q : α → Prop) (h : ∃ x, P x) (h' : ∃ x, Q x), (∀ x, P x ↔ Q x) → ch P h = ch Q h'

def cstAll (m : Nat) : DHom m 0 := ⟨fun _ => 0, fun _ _ => Nat.le_refl 0, fun _ _ => Nat.le_refl 0⟩

/-- Eilenberg–Zilber data of an m-simplex -/
def EZD (K : SSet.{w}) (m : Nat) : Type w := Σ k : Nat, DHom m k × (K.obj (k : Nat)).car

def ezP {K : SSet.{w}} {m : Nat} (τ : (K.obj (m : Nat)).car) (D : EZD K m) : Prop :=
  Surj D.2.1 ∧ NonDeg D.2.2 ∧ (K.obj (m : Nat)).eqv τ (mp K D.2.1 D.2.2)

variable (Kw : ClW.{w}) (Kc : CP.Classical') {K E : SSet.{w}} (π : PNat E K)
  (L0 : ∀ τ : (V K).car, ∃ e : (V E).car, (V K).eqv (π.app (0 : Nat) e) τ)

/-- the chosen Eilenberg–Zilber decomposition -/
def ezC {m : Nat} (τ : (K.obj (m : Nat)).car) : EZD K m :=
  Kw.ch (ezP τ) (match ez_exists Kc m m (Nat.le_refl m) τ with
    | ⟨k, η, τ0, h1, h2, h3⟩ => ⟨⟨k, η, τ0⟩, h1, h2, h3⟩)

theorem ezC_spec {m : Nat} (τ : (K.obj (m : Nat)).car) : ezP τ (ezC Kw Kc τ) := Kw.ch_spec _ _

theorem ezC_ext {m : Nat} {τ τ' : (K.obj (m : Nat)).car} (e : (K.obj (m : Nat)).eqv τ τ') :
    ezC Kw Kc τ = ezC Kw Kc τ' :=
  Kw.ch_ext _ _ _ _ (fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (K.obj _).trans ((K.obj _).symm e) h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (K.obj _).trans e h3⟩⟩)

include L0 in
theorem inhE (m : Nat) (τ : (K.obj (m : Nat)).car) : ∃ _ : (E.obj (m : Nat)).car, True :=
  match L0 (mp K (cst0 m) τ) with
  | ⟨e, _⟩ => ⟨mp E (cstAll m) e, trivial⟩

/-- choose e with P e when there is one -/
def chT {m : Nat} (τ : (K.obj (m : Nat)).car) (P : (E.obj (m : Nat)).car → Prop) : (E.obj (m : Nat)).car :=
  Kw.ch (fun e => (∃ e', P e') → P e) (match Kw.lem (∃ e', P e') with
    | .inl ⟨e', h⟩ => ⟨e', fun _ => h⟩
    | .inr h => match inhE π L0 m τ with
      | ⟨e, _⟩ => ⟨e, fun h' => absurd h' h⟩)

theorem chT_spec {m : Nat} (τ : (K.obj (m : Nat)).car) (P : (E.obj (m : Nat)).car → Prop) (h : ∃ e, P e) :
    P (chT Kw π L0 τ P) :=
  Kw.ch_spec (fun e => (∃ e', P e') → P e) _ h

theorem chT_ext {m : Nat} (τ τ' : (K.obj (m : Nat)).car) (P Q : (E.obj (m : Nat)).car → Prop)
    (hPQ : ∀ e, P e ↔ Q e) : chT Kw π L0 τ P = chT Kw π L0 τ' Q :=
  Kw.ch_ext _ _ _ _ (fun e => ⟨fun f h => (hPQ e).1 (f (match h with | ⟨e', q⟩ => ⟨e', (hPQ e').2 q⟩)),
    fun f h => (hPQ e).2 (f (match h with | ⟨e', q⟩ => ⟨e', (hPQ e').1 q⟩))⟩)

/-- the lifting condition for a non-degenerate (m'+1)-simplex, given the section below -/
def liftP {m' : Nat} (τ : (K.obj (m' + 1 : Nat)).car) (prev : (K.obj (m' : Nat)).car → (E.obj (m' : Nat)).car)
    (e : (E.obj (m' + 1 : Nat)).car) : Prop :=
  (K.obj (m' + 1 : Nat)).eqv (π.app (m' + 1 : Nat) e) τ ∧
    ∀ j, j ≤ m' + 1 → (E.obj (m' : Nat)).eqv (dd E j e) (prev (dd K j τ))

/-- the stages of the section -/
def stg : (d m : Nat) → m ≤ d → (K.obj (m : Nat)).car → (E.obj (m : Nat)).car
  | 0, 0, _, τ => chT Kw π L0 τ (fun e => (V K).eqv (π.app (0 : Nat) e) τ)
  | 0, _ + 1, _, τ => chT Kw π L0 τ (fun _ => True)
  | d + 1, m, hm, τ =>
    if h : m ≤ d then stg d m h τ else
      match m, hm, h, τ with
      | 0, _, h, _ => absurd (Nat.zero_le d) h
      | m' + 1, hm, _, τ =>
        if hk : (ezC Kw Kc τ).1 < m' + 1 then
          mp E (ezC Kw Kc τ).2.1 (stg d (ezC Kw Kc τ).1
            (Nat.le_trans (Nat.le_of_lt_succ hk) (Nat.le_of_succ_le_succ hm)) (ezC Kw Kc τ).2.2)
        else chT Kw π L0 τ (liftP π τ (fun x => stg d m' (Nat.le_of_succ_le_succ hm) x))

/-- the candidate section -/
def secS (m : Nat) (τ : (K.obj (m : Nat)).car) : (E.obj (m : Nat)).car := stg Kw Kc π L0 m m (Nat.le_refl m) τ

theorem stg_le {d m : Nat} (h : m ≤ d) (hm : m ≤ d + 1) (τ : (K.obj (m : Nat)).car) :
    stg Kw Kc π L0 (d + 1) m hm τ = stg Kw Kc π L0 d m h τ := by
  show dite (m ≤ d) (fun h => stg Kw Kc π L0 d m h τ) _ = _
  rw [dite_eq_left h]

theorem stg_eq : ∀ (d m : Nat) (h : m ≤ d) (τ : (K.obj (m : Nat)).car), stg Kw Kc π L0 d m h τ = secS Kw Kc π L0 m τ
  | 0, 0, _, _ => rfl
  | 0, _ + 1, h, _ => absurd h (Nat.not_succ_le_zero _)
  | d + 1, m, h, τ => match Nat.lt_or_ge d m with
    | .inr hmd => (stg_le Kw Kc π L0 hmd h τ).trans (stg_eq d m hmd τ)
    | .inl hdm => by
      cases Nat.le_antisymm h hdm
      rfl

theorem sec_zero (τ : (V K).car) :
    secS Kw Kc π L0 0 τ = chT Kw π L0 τ (fun e => (V K).eqv (π.app (0 : Nat) e) τ) := rfl

theorem sec_deg {m' : Nat} (τ : (K.obj (m' + 1 : Nat)).car) (hk : (ezC Kw Kc τ).1 < m' + 1) :
    secS Kw Kc π L0 (m' + 1) τ = mp E (ezC Kw Kc τ).2.1 (secS Kw Kc π L0 (ezC Kw Kc τ).1 (ezC Kw Kc τ).2.2) := by
  show dite (m' + 1 ≤ m') _ _ = _
  rw [dite_eq_right (Nat.not_succ_le_self m')]
  show dite ((ezC Kw Kc τ).1 < m' + 1) _ _ = _
  rw [dite_eq_left hk]
  exact congrArg (mp E (ezC Kw Kc τ).2.1) (stg_eq Kw Kc π L0 _ _ _ _)

theorem sec_nd {m' : Nat} (τ : (K.obj (m' + 1 : Nat)).car) (hk : ¬ (ezC Kw Kc τ).1 < m' + 1) :
    secS Kw Kc π L0 (m' + 1) τ = chT Kw π L0 τ (liftP π τ (secS Kw Kc π L0 m')) := by
  show dite (m' + 1 ≤ m') _ _ = _
  rw [dite_eq_right (Nat.not_succ_le_self m')]
  show dite ((ezC Kw Kc τ).1 < m' + 1) _ _ = _
  rw [dite_eq_right hk]
  exact congrArg (chT Kw π L0 τ ∘ liftP π τ) (stg_self m')
where
  stg_self (m' : Nat) : (fun x => stg Kw Kc π L0 m' m' (Nat.le_of_succ_le_succ (Nat.le_refl (m' + 1))) x) =
      secS Kw Kc π L0 m' := rfl

end IC

end Found

#print axioms Found.IC.ezC_ext
#print axioms Found.IC.chT_ext
#print axioms Found.IC.stg_eq
#print axioms Found.IC.sec_deg
#print axioms Found.IC.sec_nd
#print axioms Found.IC.ezC_spec
#print axioms Found.IC.inhE
#print axioms Found.IC.chT_spec
#print axioms Found.IC.stg_le
#print axioms Found.IC.sec_zero
