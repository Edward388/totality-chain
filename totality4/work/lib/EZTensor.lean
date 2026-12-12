/-
  lib/EZTensor.lean — T46 shared library: Eilenberg–Zilber as a map of complexes into the tensor complex of bicochain
  families, and the Künneth bijection on cohomology in that language (agent1 SC S4e).
  ezF θ p q a b = EZ^*θ (a, b) at bidegree (p, q); tzF = δ⊗ (lib/TensorCob).
    tz_eq          the tensor coboundary of lib/EZCobAux is tzF of the family ezF θ
    ez_tensor      EZ^*(δθ) = δ⊗(EZ^*θ)                      (P + Q ≥ 1)
    ez_cocycle_t   cocycles go to tensor cocycles
    ez_cobd_t      coboundaries go to tensor coboundaries
    kun_inj_t      a cocycle with EZ^*θ = δ⊗β is a coboundary
    kun_surj_t     a normalized tensor cocycle G is EZ^* of the cocycle AW^*G
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TensorCob
import lib.EZClass

namespace LibEZTensor
open DetChain LibRing LibSum SimpCup SimpCob LibNormCochain LibShufSign LibEZCobAux LibEZCob LibEZClass LibKunIso
  LibTensorCob LibEZAWGen LibEZAWCob LibAcycHtpy

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat)

/-- the Eilenberg–Zilber family of θ. -/
def ezF (θ : List Nat → R) (p q : Nat) (a b : List Nat) : R := ezp K pr p q θ a b

theorem tz_eq : ∀ (P Q : Nat) (θ : List Nat → R) (a b : List Nat), tz K pr P Q θ a b = tzF K (ezF K pr θ) P Q a b
  | 0, 0, _, _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | 0, q + 1, θ, a, b => by
    show TB K pr 0 q θ a b = K.add K.zero (K.mul K.one (TB K pr 0 q θ a b)); lib_ring
  | p + 1, 0, θ, a, b => by
    show TA K pr p 0 θ a b = K.add (TA K pr p 0 θ a b) K.zero; lib_ring
  | _ + 1, _ + 1, _, _, _ => rfl

/-- **EZ^* is a map of complexes.** -/
theorem ez_tensor (P Q : Nat) (hPQ : 1 ≤ P + Q) (θ : List Nat → R) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat)
    (ha : a.length = P) (hb : b.length = Q) :
    ezF K pr (cob K (P + Q) θ) P Q (x :: a) (y :: b) = tzF K (ezF K pr θ) P Q (x :: a) (y :: b) :=
  (ez_cob K pr P Q hPQ θ x a y b ha hb).trans (tz_eq K pr P Q θ _ _)

theorem ez_cocycle_t (P Q : Nat) (hPQ : 1 ≤ P + Q) (θ : List Nat → R) (hθ : ∀ σ, cob K (P + Q) θ σ = K.zero)
    (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (ha : a.length = P) (hb : b.length = Q) :
    tzF K (ezF K pr θ) P Q (x :: a) (y :: b) = K.zero :=
  (tz_eq K pr P Q θ _ _).symm.trans (ez_cocycle K pr P Q hPQ θ hθ x a y b ha hb)

theorem ez_cobd_t (P Q : Nat) (hPQ : 1 ≤ P + Q) (θ χ : List Nat → R) (hθ : ∀ σ, θ σ = cob K (P + Q) χ σ)
    (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (ha : a.length = P) (hb : b.length = Q) :
    ezF K pr θ P Q (x :: a) (y :: b) = tzF K (ezF K pr χ) P Q (x :: a) (y :: b) :=
  (ez_cobd K pr P Q hPQ θ χ hθ x a y b ha hb).trans (tz_eq K pr P Q χ _ _)

variable (p1 p2 : Nat → Nat)

/-- **Künneth, injectivity**: EZ^*θ = δ⊗β for a cocycle θ forces θ = δ(AW^*β − Hs θ). -/
theorem kun_inj_t (hpr : ∀ v, pr (p1 v) (p2 v) = v) (vtx : List Nat → Nat) (m : Nat) (θ : List Nat → R)
    (hθ : ∀ τ, cob K (m + 2) θ τ = K.zero) (β : Nat → Nat → List Nat → List Nat → R)
    (hβ : ∀ (P Q : Nat) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat), P + Q = m + 1 → a.length = P → b.length = Q →
      ezF K pr θ P Q (x :: a) (y :: b) = tzF K β P Q (x :: a) (y :: b))
    (σ : List Nat) (hσ : σ.length = m + 2) :
    θ σ = cob K (m + 1) (fun τ => sub K (awG K p1 p2 m β τ) (Hs K (ezawP K pr p1 p2) vtx m θ τ)) σ :=
  kun_inj K p1 p2 pr hpr vtx m θ hθ β hβ σ hσ

/-- **Künneth, surjectivity**: a tensor cocycle normalized in both arguments is EZ^* of the cocycle AW^*G. -/
theorem kun_surj_t (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y) (m : Nat)
    (G : Nat → Nat → List Nat → List Nat → R)
    (hG1 : ∀ p q a b, Deg a → G p q a b = K.zero) (hG2 : ∀ p q a b, Deg b → G p q a b = K.zero)
    (hG : ∀ P Q A B, tzF K G P Q A B = K.zero) :
    (∀ σ, cob K (m + 1) (awG K p1 p2 m G) σ = K.zero) ∧
    (∀ (P Q x : Nat) (a : List Nat) (y : Nat) (b : List Nat), P + Q = m → a.length = P → b.length = Q →
      ezF K pr (awG K p1 p2 m G) P Q (x :: a) (y :: b) = G P Q (x :: a) (y :: b)) :=
  kun_surj K p1 p2 pr hp1 hp2 m G hG1 hG2 hG

end LibEZTensor

#print axioms LibEZTensor.tz_eq
#print axioms LibEZTensor.ez_tensor
#print axioms LibEZTensor.ez_cocycle_t
#print axioms LibEZTensor.ez_cobd_t
#print axioms LibEZTensor.kun_inj_t
#print axioms LibEZTensor.kun_surj_t
