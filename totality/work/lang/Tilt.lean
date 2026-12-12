/-
  lang/Tilt — the tilt O♭ = lim_(x ↦ x^ℓ) O_(Q̄_ℓ)/ℓ (item P2d-3 of the LGL model table), on lang/AlgClos.
  O_(ℂ_ℓ)/ℓ = O_(Q̄_ℓ)/ℓ, so this is the usual O_(ℂ_ℓ)♭. In characteristic ℓ the Frobenius x ↦ x^ℓ is a ring map,
  so the ring operations of O♭ are componentwise.
    TiltElt T                a sequence x_n ∈ O_(Q̄_ℓ)/ℓ (AlgClos.EltK T 1)
    IsTilt T x               x_(n+1)^ℓ = x_n for every n
    EqT T x y                x_n = y_n for every n
    addT, mulT, zeroT, oneT  componentwise ring operations
  (ε = (ζ_(ℓ^n)) needs ε^♯ = 1 exactly, i.e. θ([ε]) = 1, so it is defined with θ in the next file, not here.)
  Lean 4 core plus lang/AlgClos; definitions, no axioms.
-/
import lang.AlgClos

namespace Tilt

open NumField GalFin GalRepW AlgClos

/-- a candidate element of O♭: a sequence in O_(Q̄_ℓ)/ℓ. -/
abbrev TiltElt {ℓ : Nat} (T : Tower ℓ) := Nat → EltK T 1

/-- x is in O♭: x_(n+1)^ℓ = x_n. -/
def IsTilt {ℓ : Nat} (T : Tower ℓ) (x : TiltElt T) : Prop := ∀ n, EqK T 1 (powK T 1 (x (n + 1)) ℓ) (x n)

/-- equality in O♭. -/
def EqT {ℓ : Nat} (T : Tower ℓ) (x y : TiltElt T) : Prop := ∀ n, EqK T 1 (x n) (y n)

def addT {ℓ : Nat} (T : Tower ℓ) (x y : TiltElt T) : TiltElt T := fun n => addK T 1 (x n) (y n)

def mulT {ℓ : Nat} (T : Tower ℓ) (x y : TiltElt T) : TiltElt T := fun n => mulK T 1 (x n) (y n)

def zeroT {ℓ : Nat} (T : Tower ℓ) : TiltElt T := fun _ => ⟨0, []⟩

def oneT {ℓ : Nat} (T : Tower ℓ) : TiltElt T := fun _ => ⟨0, [1]⟩

end Tilt

#print axioms Tilt.IsTilt
#print axioms Tilt.EqT
#print axioms Tilt.addT
#print axioms Tilt.mulT
#print axioms Tilt.zeroT
#print axioms Tilt.oneT
