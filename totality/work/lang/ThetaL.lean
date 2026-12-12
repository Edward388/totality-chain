/-
  lang/ThetaL — A_inf = W(O♭) and Fontaine's map θ : A_inf → O_(ℂ_ℓ), read modulo ℓ^k (item P2d-4 of the LGL
  model table), on lang/WittPoly and lang/Tilt.
  O♭ is a setoid (not a Lean quotient), so the Witt polynomials are evaluated through an explicit bundle of
  operations instead of a DetChain.CRing.
  For x ∈ O♭ and any lift x̂_k ∈ O/ℓ^k of x_k ∈ O/ℓ, x^♯ ≡ x̂_k^(ℓ^k) (mod ℓ^k) (independent of the lift).
  A Witt vector (a_0, a_1, …) over the perfect ring O♭ is Σ_i [a_i^(1/ℓ^i)] ℓ^i, and (a^(1/ℓ))_n = a_(n+1), so
      θ(a) ≡ Σ_(i<k) ℓ^i · (â_i at index k + i)^(ℓ^k)   (mod ℓ^k).
    Ops, evalOps             operations bundle and evaluation of an integer polynomial
    tiltOps T                the operations of O♭
    AinfElt T, IsAinf T a    Witt vectors over O♭, all components in O♭
    ainfAdd, ainfMul         the ring operations of A_inf (Witt polynomials)
    teichA                   the Teichmüller lift [x]
    liftK, sharpK            x̂_k ∈ O/ℓ^k and x^♯ mod ℓ^k
    thetaK T k a             θ(a) mod ℓ^k
    EqA T a b                equal componentwise in O♭
    EpsA T e                 e ∈ O♭ with e^♯ = 1 exactly (θ([e]) = 1 modulo every ℓ^k) and (e^(1/ℓ))^♯ ≠ 1
                             (a compatible system of primitive ℓ-power roots of unity)
  Lean 4 core plus lang/WittPoly, lang/Tilt; definitions, no axioms.
-/
import lang.WittPoly
import lang.Tilt

namespace ThetaL

open NumField GalFin GalRepW AlgClos Tilt WittPoly

/-- a bundle of ring operations on α (no laws: used only for evaluation). -/
structure Ops (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α

section
variable {α : Type} (O : Ops α)

def natO : Nat → α
  | 0 => O.zero
  | n + 1 => O.add (natO n) O.one

def intO : Int → α
  | Int.ofNat n => natO O n
  | Int.negSucc n => O.neg (natO O (n + 1))

def powO (a : α) : Nat → α
  | 0 => O.one
  | e + 1 => O.mul (powO a e) a

def monO (x : Nat → α) : MonW → Nat → α
  | [], _ => O.one
  | e :: es, k => O.mul (powO O (x k) e) (monO x es (k + 1))

/-- an integer polynomial evaluated at x. -/
def evalOps (x : Nat → α) : PolW → α
  | [] => O.zero
  | t :: l => O.add (O.mul (intO O t.2) (monO O x t.1 0)) (evalOps x l)
end

/-- the operations of O♭. -/
def tiltOps {ℓ : Nat} (T : Tower ℓ) : Ops (TiltElt T) where
  zero := zeroT T
  one := oneT T
  add := addT T
  mul := mulT T
  neg := fun x n => ⟨(x n).lev, negZ (x n).a⟩

/-- Witt vectors over O♭. -/
abbrev AinfElt {ℓ : Nat} (T : Tower ℓ) := Nat → TiltElt T

/-- every component lies in O♭. -/
def IsAinf {ℓ : Nat} (T : Tower ℓ) (a : AinfElt T) : Prop := ∀ i, IsTilt T (a i)

/-- equality in A_inf (componentwise in O♭). -/
def EqA {ℓ : Nat} (T : Tower ℓ) (a b : AinfElt T) : Prop := ∀ i, EqT T (a i) (b i)

/-- interleave the Witt coordinates of a and b as X_i, Y_i. -/
def interA {ℓ : Nat} {T : Tower ℓ} (a b : AinfElt T) : Nat → TiltElt T :=
  fun k => if k % 2 == 0 then a (k / 2) else b (k / 2)

def ainfAdd {ℓ : Nat} (T : Tower ℓ) (a b : AinfElt T) : AinfElt T :=
  fun n => evalOps (tiltOps T) (interA a b) (wittAdd ℓ n)

def ainfMul {ℓ : Nat} (T : Tower ℓ) (a b : AinfElt T) : AinfElt T :=
  fun n => evalOps (tiltOps T) (interA a b) (wittMul ℓ n)

/-- the Teichmüller lift [x] = (x, 0, 0, …). -/
def teichA {ℓ : Nat} (T : Tower ℓ) (x : TiltElt T) : AinfElt T := fun i => if i == 0 then x else zeroT T

/-- the lift of x ∈ O/ℓ to O/ℓ^k (same representative). -/
def liftK {ℓ : Nat} {T : Tower ℓ} (k : Nat) (x : EltK T 1) : EltK T k := ⟨x.lev, x.a⟩

/-- x^♯ modulo ℓ^k for x ∈ O♭: x̂_k^(ℓ^k). -/
def sharpK {ℓ : Nat} (T : Tower ℓ) (k : Nat) (x : TiltElt T) : EltK T k := powK T k (liftK k (x k)) (ℓ ^ k)

/-- ℓ^i as an element of O/ℓ^k. -/
def ellPow {ℓ : Nat} (T : Tower ℓ) (k i : Nat) : EltK T k := ⟨0, [Int.ofNat (ℓ ^ i)]⟩

/-- **θ(a) modulo ℓ^k**: Σ_(i<k) ℓ^i (a_i^(1/ℓ^i))^♯, with (a_i^(1/ℓ^i))^♯ ≡ (â_i at index k + i)^(ℓ^k). -/
def thetaK {ℓ : Nat} (T : Tower ℓ) (k : Nat) (a : AinfElt T) : EltK T k :=
  (List.range k).foldl (fun acc i =>
    addK T k acc (mulK T k (ellPow T k i) (powK T k (liftK k (a i (k + i))) (ℓ ^ k)))) ⟨0, []⟩

/-- **ε = (1, ζ_ℓ, ζ_(ℓ²), …)**: e ∈ O♭ with e^♯ = 1 modulo every ℓ^k and (e^(1/ℓ))^♯ ≢ 1 modulo some ℓ^k. -/
def EpsA {ℓ : Nat} (T : Tower ℓ) (e : TiltElt T) : Prop :=
  IsTilt T e ∧ (∀ k, EqK T k (sharpK T k e) ⟨0, [1]⟩) ∧
    Exists fun k : Nat => EqK T k (powK T k (liftK k (e (k + 1))) (ℓ ^ k)) ⟨0, [1]⟩ → False

end ThetaL

#print axioms ThetaL.natO
#print axioms ThetaL.intO
#print axioms ThetaL.powO
#print axioms ThetaL.monO
#print axioms ThetaL.evalOps
#print axioms ThetaL.tiltOps
#print axioms ThetaL.IsAinf
#print axioms ThetaL.EqA
#print axioms ThetaL.interA
#print axioms ThetaL.ainfAdd
#print axioms ThetaL.ainfMul
#print axioms ThetaL.teichA
#print axioms ThetaL.liftK
#print axioms ThetaL.sharpK
#print axioms ThetaL.ellPow
#print axioms ThetaL.thetaK
#print axioms ThetaL.EpsA
