/-
  T127. found/HoTTLines — cubical type theory / HoTT as a value of the
  interval coordinate (E, I, Φ) (T127, OrtonPitts: Cubical Agda's I is such
  a value), and its lines to the other points:
  * paths ↔ equality: interval paths in A coincide with Lean equality exactly
    when every map I → A is constant on the endpoints (connectedness of I
    relative to A); equality always gives a path (the A = A chain, T60);
    the two-point interval is not connected (OrtonPitts.two_not_connected),
    so there paths are strictly coarser.
  * setoids / h-sets: at the CIC point every type is an h-set (InfN.collapse,
    T196); the setoid model (T87) lives there.
  * univalence: holds at the Cubical Agda point (work/agda/Univalence.agda:
    ua, uaβ, checked by agda --safe) and FAILS at the CIC point: with proof
    irrelevance, idtoeqv cannot hit the swap of Bool (not_univalent).
  Shulman 2019 (every ∞-topos models HoTT) is the cited instance with a
  Grothendieck E and classical metatheory.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: proof irrelevance (not_univalent: any e : Bool = Bool equals rfl).
-/
import found.OrtonPitts

namespace Found

namespace HoTTL

open OP

theorem path_eq_iff_connected (J : Interval) (A : Type) :
    (∀ f : J.I → A, f J.i0 = f J.i1) ↔ (∀ a b : A, Path J A a b → a = b) :=
  ⟨fun h _ _ q => q.src.symm.trans ((h q.p).trans q.tgt),
   fun h f => h _ _ ⟨f, rfl, rfl⟩⟩

def eq_to_path (J : Interval) {A : Type} {a b : A} (e : a = b) : Path J A a b := ofEq J e

structure Equiv' (A B : Type) where
  to : A → B
  inv : B → A
  li : ∀ a, inv (to a) = a
  ri : ∀ b, to (inv b) = b

def idtoeqv {A B : Type} (e : A = B) : Equiv' A B := by
  cases e
  exact ⟨fun a => a, fun a => a, fun _ => rfl, fun _ => rfl⟩

def notB : Bool → Bool
  | true => false
  | false => true

theorem notB_notB : (b : Bool) → notB (notB b) = b
  | true => rfl
  | false => rfl

def swapEqv : Equiv' Bool Bool := ⟨notB, notB, notB_notB, notB_notB⟩

/-- univalence (surjectivity of idtoeqv at Bool) fails in CIC -/
theorem not_univalent : ¬ ∃ e : Bool = Bool, idtoeqv e = swapEqv := fun ⟨e, h⟩ => by
  have e1 : e = rfl := rfl
  rw [e1] at h
  have : (idtoeqv (rfl : Bool = Bool)).to true = swapEqv.to true := congrArg (fun q => q.to true) h
  exact Bool.noConfusion this

end HoTTL

end Found

#print axioms Found.HoTTL.path_eq_iff_connected
#print axioms Found.HoTTL.not_univalent
#print axioms Found.HoTTL.notB_notB
