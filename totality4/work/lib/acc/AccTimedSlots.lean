/-
  lib/acc/AccTimedSlots.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, statement S1 of window 5): layered
  circuits given by timed slots. Every layer has the same slots; slot k has a time T_k and a gate g_k: in layer T_k it
  computes g_k, in every other layer it passes its own value up (passK of wire (k, false)). Slots 0 … n-1 are the
  variables (time 0). If each gate gives its intended value v k whenever all slots of earlier time already hold their
  intended values, then after layer l every slot of time ≤ l holds its intended value.
    Slot, gateAt, layerOf, layersUpTo     the timed-slot circuit
    nthB_layerOf                          value of slot k after one layer
    Good vals t                           every slot of time ≤ t holds its intended value
    timed_good                            Good after layer l, for every l
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLayerC
import lib.acc.AccRSCount

namespace LibAccTimedSlots
open LibAccLayerC LibMod

/-- time and gate of a slot. -/
abbrev Slot := Nat × LG

def gateAt (l k : Nat) (s : Slot) : LG :=
  match Nat.beq s.1 l with
  | true => s.2
  | false => (GK.passK, [(k, false)])

def layerAux (l : Nat) : Nat → List Slot → List LG
  | _, [] => []
  | k, s :: S => gateAt l k s :: layerAux l (k + 1) S

/-- layer number l (layers are numbered from 1). -/
def layerOf (S : List Slot) (l : Nat) : List LG := layerAux l 0 S

/-- layers 1 … L, bottom-up. -/
def layersUpTo (S : List Slot) : Nat → List (List LG)
  | 0 => []
  | L + 1 => layersUpTo S L ++ [layerOf S (L + 1)]

def nthS : List Slot → Nat → Slot
  | [], _ => (0, (GK.passK, []))
  | s :: _, 0 => s
  | _ :: S, i + 1 => nthS S i

theorem nthB_layerAux (vals : List Bool) (l : Nat) : ∀ (S : List Slot) (k j : Nat), j < S.length →
    nthB (evLayer vals (layerAux l k S)) j = evG vals (gateAt l (k + j) (nthS S j))
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | s :: _, k, 0, _ => rfl
  | _ :: S, k, j + 1, h => by
    show nthB (evLayer vals (layerAux l (k + 1) S)) j = _
    rw [nthB_layerAux vals l S (k + 1) j (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]
    rfl

/-- **Value of slot j after one layer.** -/
theorem nthB_layerOf (vals : List Bool) (S : List Slot) (l j : Nat) (h : j < S.length) :
    nthB (evLayer vals (layerOf S l)) j = evG vals (gateAt l j (nthS S j)) := by
  have e := nthB_layerAux vals l S 0 j h
  rw [Nat.zero_add] at e
  exact e

/-- every slot of time ≤ t holds its intended value. -/
def Good (S : List Slot) (v : Nat → Bool) (vals : List Bool) (t : Nat) : Prop :=
  ∀ j, j < S.length → (nthS S j).1 ≤ t → nthB vals j = v j

theorem evLayers_upTo (vals : List Bool) (S : List Slot) (L : Nat) :
    evLayers vals (layersUpTo S (L + 1)) = evLayer (evLayers vals (layersUpTo S L)) (layerOf S (L + 1)) := by
  show evLayers vals (layersUpTo S L ++ [layerOf S (L + 1)]) = _
  rw [evLayers_app]; rfl

theorem beq_false_of_lt {a b : Nat} (h : a < b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => rw [beq_true hb] at h; exact absurd h (Nat.lt_irrefl b)

/-- **Timed-slot circuits compute the intended values.** -/
theorem timed_good (n : Nat) (x : Nat → Bool) (S : List Slot) (v : Nat → Bool)
    (hvar : ∀ j, j < S.length → (nthS S j).1 = 0 → j < n ∧ v j = x j)
    (hgate : ∀ k vals, k < S.length → 1 ≤ (nthS S k).1 →
      Good S v vals ((nthS S k).1 - 1) → evG vals (nthS S k).2 = v k) :
    ∀ L, Good S v (evLayers (varL n x) (layersUpTo S L)) L
  | 0 => fun j hj ht => by
    have h0 : (nthS S j).1 = 0 := Nat.eq_zero_of_le_zero ht
    match hvar j hj h0 with
    | ⟨hn, hv⟩ => show nthB (varL n x) j = v j; rw [nthB_varL n x j hn, hv]
  | L + 1 => fun j hj ht => by
    rw [evLayers_upTo, nthB_layerOf _ S _ j hj]
    have ih := timed_good n x S v hvar hgate L
    unfold gateAt
    cases hb : Nat.beq (nthS S j).1 (L + 1) with
    | true =>
      have e : (nthS S j).1 = L + 1 := beq_true hb
      have ih' : Good S v (evLayers (varL n x) (layersUpTo S L)) ((nthS S j).1 - 1) := by
        rw [e]; exact ih
      exact hgate j _ hj (by rw [e]; exact Nat.succ_le_succ (Nat.zero_le L)) ih'
    | false =>
      have hle : (nthS S j).1 ≤ L := by
        match Nat.lt_or_ge (nthS S j).1 (L + 1) with
        | Or.inl h => exact Nat.le_of_lt_succ h
        | Or.inr h => exact absurd (by rw [Nat.le_antisymm ht h, beq_self] : Nat.beq (nthS S j).1 (L + 1) = true) (by rw [hb]; exact Bool.noConfusion)
      show xb (nthB _ j) false = v j
      exact ih j hj hle

theorem len_layerAux (l : Nat) : ∀ (k : Nat) (S : List Slot), (layerAux l k S).length = S.length
  | _, [] => rfl
  | k, _ :: S => by show (layerAux l (k + 1) S).length + 1 = S.length + 1; rw [len_layerAux l (k + 1) S]

/-- **Every layer has one gate per slot.** -/
theorem len_layerOf (S : List Slot) (l : Nat) : (layerOf S l).length = S.length := len_layerAux l 0 S

theorem len_app1 {α : Type} : ∀ (A : List α) (b : α), (A ++ [b]).length = A.length + 1
  | [], _ => rfl
  | _ :: A, b => by show (A ++ [b]).length + 1 = A.length + 1 + 1; rw [len_app1 A b]

/-- **The circuit has exactly L layers.** -/
theorem len_layersUpTo (S : List Slot) : ∀ L, (layersUpTo S L).length = L
  | 0 => rfl
  | L + 1 => by show (layersUpTo S L ++ [layerOf S (L + 1)]).length = L + 1; rw [len_app1, len_layersUpTo S L]

end LibAccTimedSlots

#print axioms LibAccTimedSlots.nthB_layerAux
#print axioms LibAccTimedSlots.nthB_layerOf
#print axioms LibAccTimedSlots.evLayers_upTo
#print axioms LibAccTimedSlots.timed_good
#print axioms LibAccTimedSlots.len_layerOf
#print axioms LibAccTimedSlots.len_layersUpTo

#print axioms LibAccTimedSlots.beq_false_of_lt
#print axioms LibAccTimedSlots.len_layerAux
#print axioms LibAccTimedSlots.len_app1
