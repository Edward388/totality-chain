/-
  T91, NBG over ZF, part 5. found/NbgZ5 — conservativity of NBG over ZF
  (in the classical point, through the completeness theorem for infinite
  theories, found/FOClassicalT):
  * ZF(B): Leibniz extensionality, the base axioms B (L0 sentences), the
    replacement scheme and the foundation scheme;
  * NBG(B) in the language ∈, M (M = "is a set"): class extensionality,
    "the sets are the members", the relativised base axioms, predicative
    class comprehension (scheme), class replacement and class foundation;
  * every model D of ZF(B) gives the model D' of NBG(B) whose sets are D and
    whose classes are the definable classes (found/NbgZ1–4);
  * conservativity: for every ZF formula φ, if NBG(B) derives φ relativised
    to sets, then ZF(B) derives φ;
  * the base B0 = pairing, union, power set, infinity, checked to be L0
    sentences by computation.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NbgZ4

namespace Found

namespace NBGc

open FO FOCT

/-- ZF over base axioms B -/
def ZF (B : Fm → Prop) (φ : Fm) : Prop :=
  φ = extAx ∨ B φ ∨ (∃ θ, L0 θ ∧ φ = replZ θ) ∨ (∃ θ, L0 θ ∧ φ = foundZ θ)

/-- NBG over the same base -/
def NBG (B : Fm → Prop) (φ : Fm) : Prop :=
  φ = extAx ∨ φ = setAx ∨ (∃ β, B β ∧ φ = relE β) ∨ (∃ p, φ = compAx p) ∨ φ = creplAx ∨ φ = cfoundAx

/-- the base axioms are sentences of the language of ZF -/
def Base (B : Fm → Prop) : Prop := ∀ β, B β → L0 β ∧ FV 0 β

/-- every model of ZF(B) carries the class model of NBG(B) -/
theorem model_D' {B : Fm → Prop} (hB : Base B) {D : Type} (R : Nat → List D → Prop) (hM : ModT (ZF B) R)
    (d0 : D) : ModT (NBG B) (R' R) := fun φ hφ w =>
  have hE : ExtD R := extAx_D R (hM extAx (Or.inl rfl) (fun _ => d0))
  match hφ with
  | .inl e => by rw [e]; exact extAx_D' R hE w
  | .inr (.inl e) => by rw [e]; exact setAx_D' R d0 w
  | .inr (.inr (.inl ⟨β, hb, e⟩)) => by
    rw [e]
    exact base_D' R hE d0 (hB β hb).1 (hB β hb).2 (fun v => hM β (Or.inr (Or.inl hb)) v) w
  | .inr (.inr (.inr (.inl ⟨p, e⟩))) => by rw [e]; exact compAx_sat R d0 p w
  | .inr (.inr (.inr (.inr (.inl e)))) => by
    rw [e]
    exact creplAx_D' R hE (fun χ hχ v => hM _ (Or.inr (Or.inr (Or.inl ⟨thR χ, l0_thR hχ, rfl⟩))) v) w
  | .inr (.inr (.inr (.inr (.inr e)))) => by
    rw [e]
    exact cfoundAx_D' R hE (fun χ hχ v => hM _ (Or.inr (Or.inr (Or.inr ⟨χ, hχ, rfl⟩))) v) w

/-- NBG is conservative over ZF -/
theorem nbg_conservative (K : CP.Classical') {B : Fm → Prop} (hB : Base B) {φ : Fm} (hl : L0 φ)
    (h : PC (NBG B) [] (relE φ)) : PC (ZF B) [] φ :=
  completenessT (ZF B) K (fun D R v hM _ =>
    have hE : ExtD R := extAx_D R (hM extAx (Or.inl rfl) v)
    (rel_sat R hE φ hl (fun n => .inl (v n)) v (fun _ => ceq'_refl R _)).1
      (soundnessT (NBG B) K h (D' D) (R' R) (fun n => .inl (v n)) (model_D' hB R hM (v 0))
        (fun _ m => nomatch m)))

/-! ## the base: pairing, union, power set, infinity -/

def pairAx : Fm := .all (.all (.ex (.all (iffF (m 0 1) (.disj (EqF 0 3) (EqF 0 2))))))
def unionAx : Fm := .all (.ex (.all (iffF (m 0 1) (.ex (.conj (m 0 3) (m 1 0))))))
def powerAx : Fm := .all (.ex (.all (iffF (m 0 1) (.all (.imp (m 0 1) (m 0 3))))))
def infAx : Fm := .ex (.conj (.ex (.conj (m 0 1) (.all (.imp (m 0 1) .bot))))
  (.all (.imp (m 0 1) (.ex (.conj (m 0 2) (.all (iffF (m 0 1) (.disj (m 0 2) (EqF 0 2)))))))))

def B0 (φ : Fm) : Prop := φ = pairAx ∨ φ = unionAx ∨ φ = powerAx ∨ φ = infAx

/-! ## checking L0 and closedness by computation -/

def pairB : List Nat → Bool
  | [] => false
  | [_] => false
  | [_, _] => true
  | _ :: _ :: _ :: _ => false

def l0B : Fm → Bool
  | .atom r l => Nat.beq r 0 && pairB l
  | .bot => true
  | .conj a b => l0B a && l0B b
  | .disj a b => l0B a && l0B b
  | .imp a b => l0B a && l0B b
  | .all a => l0B a
  | .ex a => l0B a

def ltB (k : Nat) : List Nat → Bool
  | [] => true
  | a :: l => Nat.ble (a + 1) k && ltB k l

def fvB : Nat → Fm → Bool
  | k, .atom _ l => ltB k l
  | _, .bot => true
  | k, .conj a b => fvB k a && fvB k b
  | k, .disj a b => fvB k a && fvB k b
  | k, .imp a b => fvB k a && fvB k b
  | k, .all a => fvB (k + 1) a
  | k, .ex a => fvB (k + 1) a

theorem andB : (a b : Bool) → (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

theorem pairB_ok : (l : List Nat) → pairB l = true → ∃ a b, l = [a, b]
  | [], h => Bool.noConfusion h
  | [_], h => Bool.noConfusion h
  | [a, b], _ => ⟨a, b, rfl⟩
  | _ :: _ :: _ :: _, h => Bool.noConfusion h

theorem l0B_ok : (φ : Fm) → l0B φ = true → L0 φ
  | .atom _ l, h => ⟨Nat.eq_of_beq_eq_true (andB _ _ h).1, pairB_ok l (andB _ _ h).2⟩
  | .bot, _ => trivial
  | .conj a b, h => ⟨l0B_ok a (andB _ _ h).1, l0B_ok b (andB _ _ h).2⟩
  | .disj a b, h => ⟨l0B_ok a (andB _ _ h).1, l0B_ok b (andB _ _ h).2⟩
  | .imp a b, h => ⟨l0B_ok a (andB _ _ h).1, l0B_ok b (andB _ _ h).2⟩
  | .all a, h => l0B_ok a h
  | .ex a, h => l0B_ok a h

theorem ltB_ok (k : Nat) : (l : List Nat) → ltB k l = true → AllLt k l
  | [], _ => trivial
  | _ :: l, h => ⟨Nat.le_of_ble_eq_true (andB _ _ h).1, ltB_ok k l (andB _ _ h).2⟩

theorem fvB_ok : (k : Nat) → (φ : Fm) → fvB k φ = true → FV k φ
  | k, .atom _ l, h => ltB_ok k l h
  | _, .bot, _ => trivial
  | k, .conj a b, h => ⟨fvB_ok k a (andB _ _ h).1, fvB_ok k b (andB _ _ h).2⟩
  | k, .disj a b, h => ⟨fvB_ok k a (andB _ _ h).1, fvB_ok k b (andB _ _ h).2⟩
  | k, .imp a b, h => ⟨fvB_ok k a (andB _ _ h).1, fvB_ok k b (andB _ _ h).2⟩
  | k, .all a, h => fvB_ok (k + 1) a h
  | k, .ex a, h => fvB_ok (k + 1) a h

theorem sentence_ok (φ : Fm) (h1 : l0B φ = true) (h2 : fvB 0 φ = true) : L0 φ ∧ FV 0 φ :=
  ⟨l0B_ok φ h1, fvB_ok 0 φ h2⟩

theorem base_B0 : Base B0 := fun β hb => match hb with
  | .inl e => by rw [e]; exact sentence_ok pairAx rfl rfl
  | .inr (.inl e) => by rw [e]; exact sentence_ok unionAx rfl rfl
  | .inr (.inr (.inl e)) => by rw [e]; exact sentence_ok powerAx rfl rfl
  | .inr (.inr (.inr e)) => by rw [e]; exact sentence_ok infAx rfl rfl

/-- NBG is conservative over ZF (base: pairing, union, power set, infinity) -/
theorem nbg_zf (K : CP.Classical') {φ : Fm} (hl : L0 φ) (h : PC (NBG B0) [] (relE φ)) : PC (ZF B0) [] φ :=
  nbg_conservative K base_B0 hl h

end NBGc

end Found

#print axioms Found.NBGc.model_D'
#print axioms Found.NBGc.nbg_conservative
#print axioms Found.NBGc.andB
#print axioms Found.NBGc.l0B_ok
#print axioms Found.NBGc.fvB_ok
#print axioms Found.NBGc.base_B0
#print axioms Found.NBGc.nbg_zf
#print axioms Found.NBGc.pairB_ok
#print axioms Found.NBGc.ltB_ok
#print axioms Found.NBGc.sentence_ok
