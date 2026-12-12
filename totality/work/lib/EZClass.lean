/-
  lib/EZClass.lean — T46 shared library: the Eilenberg–Zilber pull-back on cohomology classes (agent1 SC S4e).
  For bidegree (P, Q) ≠ (0, 0):
    ez_cocycle     θ a cocycle ⇒ δ⊗(EZ^*θ) = 0
    ez_cobd        θ = δχ ⇒ EZ^*θ = δ⊗(EZ^*χ)
    ez_cobcob      δ⊗(EZ^*(δχ)) = 0
    cross_cobd_tensor   φ normalized, φ × ψ = δχ ⇒ φ(a) ψ(b) = δ⊗(EZ^*χ)(a, b): a cross product that is a coboundary
                   gives a tensor that is a coboundary
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZCob
import lib.SimpCobCob

namespace LibEZClass
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCobCob LibCrossProd LibNormCochain LibShufPath LibAWEZ LibShufSign LibEZCobAux LibEZCob

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat)

theorem ezp_zero (P Q : Nat) (a b : List Nat) : ezp K pr P Q (fun _ => K.zero) a b = K.zero := by
  show sum (toSemi K) (fun w => K.mul (ssg K w) K.zero) (sh (P + Q) P) = K.zero
  rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun w => by show K.mul (ssg K w) K.zero = K.zero; lib_ring)]
  exact sum_zero (toSemi K) _

theorem ez_cocycle (P Q : Nat) (hPQ : 1 ≤ P + Q) (θ : List Nat → R) (hθ : ∀ σ, cob K (P + Q) θ σ = K.zero)
    (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (ha : a.length = P) (hb : b.length = Q) :
    tz K pr P Q θ (x :: a) (y :: b) = K.zero := by
  rw [← ez_cob K pr P Q hPQ θ x a y b ha hb, ezp_ext K pr P Q _ _ hθ]
  exact ezp_zero K pr P Q _ _

theorem ez_cobd (P Q : Nat) (hPQ : 1 ≤ P + Q) (θ χ : List Nat → R) (hθ : ∀ σ, θ σ = cob K (P + Q) χ σ)
    (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (ha : a.length = P) (hb : b.length = Q) :
    ezp K pr P Q θ (x :: a) (y :: b) = tz K pr P Q χ (x :: a) (y :: b) := by
  rw [ezp_ext K pr P Q _ _ hθ]
  exact ez_cob K pr P Q hPQ χ x a y b ha hb

theorem cross_cobd_tensor (p1 p2 : Nat → Nat) (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)
    (p q : Nat) (hpq : 1 ≤ p + q) (φ ψ χ : List Nat → R) (hφ : Normal K φ)
    (hc : ∀ σ, cross K p1 p2 p φ ψ σ = cob K (p + q) χ σ)
    (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (ha : a.length = p) (hb : b.length = q) :
    K.mul (φ (x :: a)) (ψ (y :: b)) = tz K pr p q χ (x :: a) (y :: b) := by
  rw [← ez_cross K pr p1 p2 hp1 hp2 p q φ ψ hφ x a y b ha hb]
  exact ez_cobd K pr p q hpq _ χ hc x a y b ha hb

/-- δ⊗δ⊗ = 0 on the image of EZ^*: δ⊗(EZ^*(δχ)) = 0. -/
theorem ez_cobcob (P Q n : Nat) (h : P + Q = n + 1) (χ : List Nat → R)
    (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (ha : a.length = P) (hb : b.length = Q) :
    tz K pr P Q (cob K n χ) (x :: a) (y :: b) = K.zero := by
  have h1 : 1 ≤ P + Q := by rw [h]; exact Nat.succ_le_succ (Nat.zero_le n)
  refine ez_cocycle K pr P Q h1 _ (fun σ => ?_) x a y b ha hb
  rw [h]; exact cob_cob K n χ σ

end LibEZClass

#print axioms LibEZClass.ezp_zero
#print axioms LibEZClass.ez_cocycle
#print axioms LibEZClass.ez_cobd
#print axioms LibEZClass.cross_cobd_tensor
#print axioms LibEZClass.ez_cobcob
