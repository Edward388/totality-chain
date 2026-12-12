/-
  found/CoreBridges — the points already proved come from the core's seven
  operations (T59): explicit maps/equalities, no re-proofs.

  * induction:  Aczel's V (T109, T88–T91) is a retract up to ≈ of the core
                W-type of (Type, ULift ∘ id): toW then fromW is ≈ the identity
                (the other round trip would need funext on W, so it is not
                claimed); ℕ (T86) is the core W-type of (Bool, b ↦ if b then
                Unit else Empty) with the NNO iteration as the core fold.
  * power/Ω:    the Ω of T63 is the core's OmegaU at universe 0 (same ↔).
  * quotients:  the quotients of T87 are the core's quotients at universe 0.
  * coinduction: the streams of T105 are the core's StreamS on a discrete setoid.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Core
import found.Mostowski
import found.NNO
import found.Setoid
import found.Topos

namespace Found

namespace CoreBridges

open Core

/-! ## V as a W-type (induction) -/

abbrev VW : Type 1 := Core.W Type (fun I => ULift.{1} I)

def toW : WF.V → VW
  | .sup I f => .sup I (fun i => toW (f i.down))

def fromW : VW → WF.V
  | .sup I f => .sup I (fun i => fromW (f ⟨i⟩))

/-- V → W → V is the identity up to bisimilarity -/
theorem from_to : (x : WF.V) → WF.Eq' (fromW (toW x)) x
  | .sup _ f => ⟨fun i => ⟨i, from_to (f i)⟩, fun i => ⟨i, from_to (f i)⟩⟩

/-! ## ℕ as a W-type, iteration as fold -/

def NB : Bool → Type
  | true => Unit
  | false => Empty

abbrev NW : Type := Core.W Bool NB

def nz : NW := .sup false (fun e => nomatch e)
def ns (n : NW) : NW := .sup true (fun _ => n)

def toNW : Nat → NW
  | 0 => nz
  | n + 1 => ns (toNW n)

/-- the NNO algebra on a setoid X with a point and an endomap -/
def natAlg (X : Setd.{0}) (x0 : X.car) (f : SHom X X) : Core.Alg Bool NB where
  X := X
  alg b k := match b, k with
    | false, _ => x0
    | true, k => f.fn (k ())

/-- the NNO iteration of T86 is the core fold -/
theorem iter_is_fold (X : Setd.{0}) (x0 : X.car) (f : SHom X X) :
    ∀ n, NNOs.iterF x0 f n = Core.fold (natAlg X x0 f) (toNW n)
  | 0 => rfl
  | n + 1 => congrArg f.fn (iter_is_fold X x0 f n)

/-! ## Ω and quotients are the core's -/

theorem omega_is_core (p q : Prop) : Setd.eqv OmegaS p q ↔ (OmegaU.{0}).eqv ⟨p⟩ ⟨q⟩ := Iff.rfl

theorem quot_is_core {X : Setd.{0}} (C : SetoidModel.Coarser X) (a b : X.car) :
    (SetoidModel.quot C).eqv a b ↔
      (Core.quot (⟨C.R, C.refl, C.symm, C.trans, C.coarser⟩ : Core.Coarser X)).eqv a b := Iff.rfl

/-! ## streams are the core's -/

def discrete (A : Type) : Setd.{0} := ⟨A, Eq, fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

theorem stream_is_core {A S : Type} (c : S → A × S) (x : S) (n : Nat) :
    AFA.unfold c x n = Core.unfold (A := discrete A) c x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (c x).2

end CoreBridges

end Found

#print axioms Found.CoreBridges.from_to
#print axioms Found.CoreBridges.iter_is_fold
#print axioms Found.CoreBridges.omega_is_core
#print axioms Found.CoreBridges.quot_is_core
#print axioms Found.CoreBridges.stream_is_core
