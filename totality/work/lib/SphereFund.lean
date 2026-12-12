/-
  lib/SphereFund.lean — T46 shared library: the fundamental class of the boundary of a simplex
  (agent1 SC S4c: a fundamental cycle and a cocycle pairing to 1, so the top cohomology is nonzero).
  Δ = x :: y :: t' with x ≠ y (d = |t'|), ∂Δ = bdc (d + 1) [(Δ, 1)], 1_F the indicator of the face F = y :: t'.
    lbeq, lbeq_refl     Boolean equality of vertex lists (no decidable-equality instance)
    sphere_cycle        ∂Δ is a cycle: ⟨ψ, ∂_d ∂Δ⟩ = 0 for every ψ
    sphere_cobd         ⟨δχ, ∂Δ⟩ = 0 for every (d − 1)-cochain χ
    sphere_ind          ⟨1_F, ∂Δ⟩ = 1
    sphere_not_cobd     1 ≠ 0 ⇒ 1_F is not a coboundary on ∂Δ (pairing)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SimpCobCob

namespace LibSphereFund
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibSimpCobCob

def lbeq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && lbeq l m
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem nat_beq_refl : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => nat_beq_refl a

theorem lbeq_refl : ∀ l : List Nat, lbeq l l = true
  | [] => rfl
  | a :: l => by
    show (Nat.beq a a && lbeq l l) = true
    rw [nat_beq_refl a, lbeq_refl l]; rfl

variable {R : Type} (K : CRing R)

/-- Indicator cochain of the simplex F. -/
def ind (F : List Nat) : List Nat → R := fun σ => cond (lbeq σ F) K.one K.zero

/-- The boundary of the simplex Δ as a chain. -/
def bdD (n : Nat) (Δ : List Nat) : Chn R := bdc K (n + 1) [(Δ, K.one)]

theorem sphere_cycle (x y : Nat) (t' : List Nat) (ψ : List Nat → R) :
    ev K ψ (bdc K t'.length (bdD K t'.length (x :: y :: t'))) = K.zero :=
  bd_bd K t'.length ψ _

theorem sphere_cobd (x y : Nat) (t' : List Nat) (χ : List Nat → R) :
    ev K (cob K t'.length χ) (bdD K t'.length (x :: y :: t')) = K.zero := by
  rw [← ev_bd]; exact bd_bd K t'.length χ _

theorem sphere_ind (x y : Nat) (t' : List Nat) (hxy : Nat.beq x y = false) :
    ev K (ind K (y :: t')) (bdD K t'.length (x :: y :: t')) = K.one := by
  show ev K (ind K (y :: t')) (bdc K (t'.length + 1) [(x :: y :: t', K.one)]) = K.one
  rw [ev_bd]
  show K.add (K.mul K.one (sum (toSemi K) (fun i => K.mul (sg K i) (ind K (y :: t') (del (x :: y :: t') i)))
    (rng (t'.length + 1 + 1)))) K.zero = K.one
  rw [sum_shift]
  have z : sum (toSemi K) (fun j => K.mul (sg K (j + 1)) (ind K (y :: t') (del (x :: y :: t') (j + 1)))) (rng (t'.length + 1))
      = sum (toSemi K) (fun _ => K.zero) (rng (t'.length + 1)) :=
    sum_ext (toSemi K) _ _ (fun j => by
      show K.mul (sg K (j + 1)) (cond (Nat.beq x y && lbeq (del (y :: t') j) t') K.one K.zero) = K.zero
      rw [hxy]; show K.mul (sg K (j + 1)) K.zero = K.zero; lib_ring) _
  have z0 : sum (toSemi K) (fun _ => K.zero) (rng (t'.length + 1)) = K.zero := sum_zero (toSemi K) _
  rw [z, z0]
  show K.add (K.mul K.one (K.add (K.mul K.one (cond (lbeq (y :: t') (y :: t')) K.one K.zero)) K.zero)) K.zero = K.one
  rw [lbeq_refl]; show K.add (K.mul K.one (K.add (K.mul K.one K.one) K.zero)) K.zero = K.one; lib_ring

/-- **The indicator of a face is not a coboundary on ∂Δ.** -/
theorem sphere_not_cobd (h10 : K.one ≠ K.zero) (x y : Nat) (t' : List Nat) (hxy : Nat.beq x y = false)
    (χ : List Nat → R) (h : ∀ σ, ind K (y :: t') σ = cob K t'.length χ σ) : False := by
  have a := sphere_ind K x y t' hxy
  rw [ev_ext K h, sphere_cobd] at a
  exact h10 a.symm

end LibSphereFund

#print axioms LibSphereFund.lbeq_refl
#print axioms LibSphereFund.sphere_cycle
#print axioms LibSphereFund.sphere_cobd
#print axioms LibSphereFund.sphere_ind
#print axioms LibSphereFund.sphere_not_cobd
