/-
  Line dependence logic ↔ ESO, part 3. found/DepE3 — tools for ESO → D, in
  the classical point:
  * negation normal form NF of the ESO matrix (literals R ī, ¬R ī, X ī, ¬X ī,
    xᵢ = xⱼ, xᵢ ≠ xⱼ; ∧, ∨, ∃, ∀) with nnf θ ↔ θ (and the dual ↔ ¬θ);
  * first-order formulas are flat in dependence logic: a NF formula without
    relation variables, read as a dependence formula, holds in a team iff it
    holds at every tuple of the team (flat).

  Lean 4 core only, hand-written proofs, no axioms (classical point K as a
  parameter).
-/
import found.DepE2

namespace Found

namespace DE

open CP

variable {D : Type} (d0 : D) (I : Nat → List D → Prop)

inductive NF where
  | rel : Nat → List Nat → NF
  | nrel : Nat → List Nat → NF
  | svar : Nat → List Nat → NF
  | nsvar : Nat → List Nat → NF
  | eq : Nat → Nat → NF
  | neq : Nat → Nat → NF
  | and : NF → NF → NF
  | or : NF → NF → NF
  | ex : NF → NF
  | all : NF → NF

def semN (J : SVal D) : List D → NF → Prop
  | e, .rel r is => I r (args d0 e is)
  | e, .nrel r is => ¬ I r (args d0 e is)
  | e, .svar i is => J i (args d0 e is)
  | e, .nsvar i is => ¬ J i (args d0 e is)
  | e, .eq i j => get d0 e i = get d0 e j
  | e, .neq i j => get d0 e i ≠ get d0 e j
  | e, .and φ ψ => semN J e φ ∧ semN J e ψ
  | e, .or φ ψ => semN J e φ ∨ semN J e ψ
  | e, .ex φ => ∃ a, semN J (e ++ [a]) φ
  | e, .all φ => ∀ a, semN J (e ++ [a]) φ

/-- negation normal form; the flag false gives the negation -/
def nnf : EF → Bool → NF
  | .rel r is, true => .rel r is
  | .rel r is, false => .nrel r is
  | .svar i is, true => .svar i is
  | .svar i is, false => .nsvar i is
  | .eq i j, true => .eq i j
  | .eq i j, false => .neq i j
  | .neg φ, true => nnf φ false
  | .neg φ, false => nnf φ true
  | .and φ ψ, true => .and (nnf φ true) (nnf ψ true)
  | .and φ ψ, false => .or (nnf φ false) (nnf ψ false)
  | .or φ ψ, true => .or (nnf φ true) (nnf ψ true)
  | .or φ ψ, false => .and (nnf φ false) (nnf ψ false)
  | .ex φ, true => .ex (nnf φ true)
  | .ex φ, false => .all (nnf φ false)
  | .all φ, true => .all (nnf φ true)
  | .all φ, false => .ex (nnf φ false)

theorem nnf_ok (K : Classical') (J : SVal D) : (θ : EF) → (e : List D) →
    (semN d0 I J e (nnf θ true) ↔ sat d0 I J e θ) ∧ (semN d0 I J e (nnf θ false) ↔ ¬ sat d0 I J e θ)
  | .rel _ _, _ => ⟨Iff.rfl, Iff.rfl⟩
  | .svar _ _, _ => ⟨Iff.rfl, Iff.rfl⟩
  | .eq _ _, _ => ⟨Iff.rfl, Iff.rfl⟩
  | .neg φ, e => ⟨(nnf_ok K J φ e).2, (nnf_ok K J φ e).1.trans ⟨fun h n => n h, fun h => dne K _ h⟩⟩
  | .and φ ψ, e =>
    have h1 := nnf_ok K J φ e
    have h2 := nnf_ok K J ψ e
    ⟨⟨fun ⟨a, b⟩ => ⟨h1.1.1 a, h2.1.1 b⟩, fun ⟨a, b⟩ => ⟨h1.1.2 a, h2.1.2 b⟩⟩,
     ⟨fun h ⟨a, b⟩ => h.elim (fun x => h1.2.1 x a) (fun y => h2.2.1 y b),
      fun h => (K.lem (sat d0 I J e φ)).elim
        (fun a => Or.inr (h2.2.2 (fun b => h ⟨a, b⟩))) (fun na => Or.inl (h1.2.2 na))⟩⟩
  | .or φ ψ, e =>
    have h1 := nnf_ok K J φ e
    have h2 := nnf_ok K J ψ e
    ⟨⟨fun h => h.elim (fun a => Or.inl (h1.1.1 a)) (fun b => Or.inr (h2.1.1 b)),
      fun h => h.elim (fun a => Or.inl (h1.1.2 a)) (fun b => Or.inr (h2.1.2 b))⟩,
     ⟨fun ⟨a, b⟩ h => h.elim (h1.2.1 a) (h2.2.1 b),
      fun h => ⟨h1.2.2 (fun a => h (Or.inl a)), h2.2.2 (fun b => h (Or.inr b))⟩⟩⟩
  | .ex φ, _ =>
    ⟨⟨fun ⟨a, h⟩ => ⟨a, (nnf_ok K J φ _).1.1 h⟩, fun ⟨a, h⟩ => ⟨a, (nnf_ok K J φ _).1.2 h⟩⟩,
     ⟨fun h ⟨a, s⟩ => (nnf_ok K J φ _).2.1 (h a) s, fun h a => (nnf_ok K J φ _).2.2 (fun s => h ⟨a, s⟩)⟩⟩
  | .all φ, _ =>
    ⟨⟨fun h a => (nnf_ok K J φ _).1.1 (h a), fun h a => (nnf_ok K J φ _).1.2 (h a)⟩,
     ⟨fun ⟨a, s⟩ h => (nnf_ok K J φ _).2.1 s (h a),
      fun h => dne K _ (fun nex => h (fun a => dne K _ (fun ns => nex ⟨a, (nnf_ok K J φ _).2.2 ns⟩)))⟩⟩

/-! ## first-order formulas are flat -/

/-- the dependence-logic reading of a relation-variable-free NF formula -/
def toD : NF → DF
  | .rel r is => .rel r is
  | .nrel r is => .nrel r is
  | .svar _ _ => .eq 0 0
  | .nsvar _ _ => .eq 0 0
  | .eq i j => .eq i j
  | .neq i j => .neq i j
  | .and φ ψ => .and (toD φ) (toD ψ)
  | .or φ ψ => .or (toD φ) (toD ψ)
  | .ex φ => .ex (toD φ)
  | .all φ => .all (toD φ)

/-- no relation variables -/
def NoS : NF → Prop
  | .svar _ _ => False
  | .nsvar _ _ => False
  | .and φ ψ => NoS φ ∧ NoS ψ
  | .or φ ψ => NoS φ ∧ NoS ψ
  | .ex φ => NoS φ
  | .all φ => NoS φ
  | .rel _ _ => True
  | .nrel _ _ => True
  | .eq _ _ => True
  | .neq _ _ => True

theorem flat (K : Classical') (J : SVal D) : (φ : NF) → NoS φ → (T : Team D) →
    (TS d0 I T (toD φ) ↔ ∀ u, T u → semN d0 I J u φ)
  | .rel _ _, _, _ => Iff.rfl
  | .nrel _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .neq _ _, _, _ => Iff.rfl
  | .and φ ψ, ⟨h1, h2⟩, T => ⟨fun ⟨a, b⟩ u hu => ⟨(flat K J φ h1 T).1 a u hu, (flat K J ψ h2 T).1 b u hu⟩,
      fun h => ⟨(flat K J φ h1 T).2 (fun u hu => (h u hu).1), (flat K J ψ h2 T).2 (fun u hu => (h u hu).2)⟩⟩
  | .or φ ψ, ⟨h1, h2⟩, T => ⟨fun ⟨T1, T2, c, _, _, a, b⟩ u hu => (c u hu).elim
        (fun h => Or.inl ((flat K J φ h1 T1).1 a u h)) (fun h => Or.inr ((flat K J ψ h2 T2).1 b u h)),
      fun h => ⟨fun u => T u ∧ semN d0 I J u φ, fun u => T u ∧ ¬ semN d0 I J u φ,
        fun u hu => (K.lem (semN d0 I J u φ)).elim (fun a => Or.inl ⟨hu, a⟩) (fun na => Or.inr ⟨hu, na⟩),
        fun _ hu => hu.1, fun _ hu => hu.1,
        (flat K J φ h1 _).2 (fun _ hu => hu.2),
        (flat K J ψ h2 _).2 (fun u hu => (h u hu.1).elim (fun a => absurd a hu.2) id)⟩⟩
  | .ex φ, h, T => ⟨fun ⟨F, a⟩ u hu => ⟨F u, (flat K J φ h _).1 a _ ⟨u, hu, rfl⟩⟩,
      fun hall =>
        let F : List D → D := fun u => K.ch (fun x => (∃ y, semN d0 I J (u ++ [y]) φ) → semN d0 I J (u ++ [x]) φ)
          ((K.lem (∃ y, semN d0 I J (u ++ [y]) φ)).elim (fun ⟨y, hy⟩ => ⟨y, fun _ => hy⟩)
            (fun hn => ⟨d0, fun h' => absurd h' hn⟩))
        ⟨F, (flat K J φ h _).2 (fun u' ⟨u, hu, e⟩ => by
          rw [e]
          exact K.ch_spec (fun x => (∃ y, semN d0 I J (u ++ [y]) φ) → semN d0 I J (u ++ [x]) φ) _ (hall u hu))⟩⟩
  | .all φ, h, T => ((flat K J φ h _)).trans ⟨fun s u hu a => s _ ⟨u, a, hu, rfl⟩,
      fun s u' ⟨u, a, hu, e⟩ => by rw [e]; exact s u hu a⟩

end DE

end Found

#print axioms Found.DE.nnf_ok
#print axioms Found.DE.flat
