/-
  lang/HermOne — T51 / G4 (b1) at all n, (sw2b′) minimum-1 case, first step: **a vector u = (u₁, u₂) with H(u) = 1
  for a positive binary Hermitian form of determinant 1 over O = ℤ[θ] has a Bezout relation s u₁ + t u₂ = 1**
  (so u extends to a basis of O²): Euc11.egcd_exists gives d = x u₁ + y u₂ dividing u₁, u₂; lang/HermPrim.prim gives
  N d = ±1, so with ε = N d (ε² = 1), s = ε d̄ x, t = ε d̄ y.
    ml_eq      HermRed.ml is the ring multiplication of O
    cj_mul     d̄ d = N d
    h_zero     H(0, 0) = 0
    one_basis  H(u) = 1 ⇒ ∃ s t, s u₁ + t u₂ = 1
    two_basis  H(u) = 2 ⇒ ∃ s t, s u₁ + t u₂ = 1
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.HermPrim
import lib.IntRing
import lib.RingTac

namespace HermOne

open Euc11 (en nrm)
open HermRed (H ml tr)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem ml_eq (x y : Int × Int) : ml x y = (𝕆).mul x y :=
  Prod.ext (show x.1 * y.1 - 3 * (x.2 * y.2) = x.1 * y.1 + -((x.2 * y.2 + x.2 * y.2) + x.2 * y.2) by lib_int)
    (show x.1 * y.2 + x.2 * y.1 + x.2 * y.2 = (x.1 * y.2 + x.2 * y.1) + x.2 * y.2 by lib_int)

theorem cj_mul (d : Int × Int) : (𝕆).mul (Euc11.cj d) d = (en d, 0) :=
  Prod.ext
    (show (d.1 + d.2) * d.1 + -(((-d.2) * d.2 + (-d.2) * d.2) + (-d.2) * d.2) = d.1 * d.1 + d.1 * d.2 + 3 * (d.2 * d.2) by
      lib_int)
    (show ((d.1 + d.2) * d.2 + (-d.2) * d.1) + (-d.2) * d.2 = 0 by lib_int)

theorem h_zero (a0 c : Nat) (b : Int × Int) : H (a0 + 1) b c (0, 0) (0, 0) = 0 := by
  rw [HermMin.H_zero]
  show ((a0 + 1 : Nat) : Int) * ((0 : Int) * 0 + 0 * 0 + 3 * (0 * 0)) = 0
  generalize ((a0 + 1 : Nat) : Int) = A
  lib_int

theorem sq_one (e : Int) (h : Int.natAbs e = 1) : e * e = 1 := by
  rcases Euc11.sgn e with h' | h'
  · rw [h, show Int.ofNat 1 = 1 from rfl] at h'
    rw [h']
    rfl
  · rw [h, show Int.ofNat 1 = 1 from rfl] at h'
    rw [h']
    rfl

theorem sub_val (a0 c : Nat) (b u1 u2 d q1 q2 : Int × Int) (v : Int)
    (h1 : u1 = (𝕆).mul d q1) (h2 : u2 = (𝕆).mul d q2) (hu : H (a0 + 1) b c u1 u2 = v) :
    H (a0 + 1) b c (ml d q1) (ml d q2) = v := by
  rw [ml_eq, ml_eq, ← h1, ← h2]
  exact hu

theorem nz (a0 c : Nat) (b d q1 q2 : Int × Int) (k : Nat)
    (hu' : H (a0 + 1) b c (ml d q1) (ml d q2) = Int.ofNat (k + 1)) : ¬(q1 = (0, 0) ∧ q2 = (0, 0)) := fun hz => by
  rw [HermPrim.hom, hz.1, hz.2, h_zero] at hu'
  have z : en d * 0 = 0 := by
    generalize en d = E
    lib_int
  rw [z] at hu'
  exact Nat.noConfusion (Int.ofNat.inj hu')

theorem fin (d x y u1 u2 : Int × Int) (hd : d = (𝕆).add ((𝕆).mul x u1) ((𝕆).mul y u2)) (hee : en d * en d = 1) :
    ∃ s t : Int × Int, (𝕆).add ((𝕆).mul s u1) ((𝕆).mul t u2) = (𝕆).one := by
  refine ⟨(𝕆).mul ((𝕆).mul (en d, 0) (Euc11.cj d)) x, (𝕆).mul ((𝕆).mul (en d, 0) (Euc11.cj d)) y, ?_⟩
  have e1 : (𝕆).add ((𝕆).mul ((𝕆).mul ((𝕆).mul (en d, 0) (Euc11.cj d)) x) u1)
        ((𝕆).mul ((𝕆).mul ((𝕆).mul (en d, 0) (Euc11.cj d)) y) u2)
      = (𝕆).mul (en d, 0) ((𝕆).mul (Euc11.cj d) ((𝕆).add ((𝕆).mul x u1) ((𝕆).mul y u2))) := by lib_ring
  rw [e1, ← hd, cj_mul]
  generalize en d = E at hee ⊢
  exact Prod.ext
    ((show E * E + -((0 * 0 + 0 * 0) + 0 * 0) = E * E by lib_int).trans hee)
    (show (E * 0 + 0 * E) + 0 * 0 = 0 by lib_int)

theorem one_basis (a0 c : Nat) (b u1 u2 : Int × Int) (hE : ((a0 + 1 : Nat) : Int) * ((c : Nat) : Int) - en b = 1)
    (hu : H (a0 + 1) b c u1 u2 = 1) :
    ∃ s t : Int × Int, (𝕆).add ((𝕆).mul s u1) ((𝕆).mul t u2) = (𝕆).one :=
  match Euc11.egcd_exists (nrm u2) u1 u2 (Nat.le_refl _) with
  | ⟨d, x, y, hd, ⟨q1, h1⟩, ⟨q2, h2⟩⟩ =>
    have hu' := sub_val a0 c b u1 u2 d q1 q2 1 h1 h2 hu
    fin d x y u1 u2 hd (sq_one (en d)
      (HermPrim.prim a0 c b d q1 q2 hE 1 hu'.symm (Nat.le_refl 1) (Nat.le.intro (k := 1) rfl) (nz a0 c b d q1 q2 0 hu')))

theorem two_basis (a0 c : Nat) (b u1 u2 : Int × Int) (hE : ((a0 + 1 : Nat) : Int) * ((c : Nat) : Int) - en b = 1)
    (hu : H (a0 + 1) b c u1 u2 = 2) :
    ∃ s t : Int × Int, (𝕆).add ((𝕆).mul s u1) ((𝕆).mul t u2) = (𝕆).one :=
  match Euc11.egcd_exists (nrm u2) u1 u2 (Nat.le_refl _) with
  | ⟨d, x, y, hd, ⟨q1, h1⟩, ⟨q2, h2⟩⟩ =>
    have hu' := sub_val a0 c b u1 u2 d q1 q2 2 h1 h2 hu
    fin d x y u1 u2 hd (sq_one (en d)
      (HermPrim.prim a0 c b d q1 q2 hE 2 hu'.symm (Nat.le.intro (k := 1) rfl) (Nat.le_refl 2) (nz a0 c b d q1 q2 1 hu')))

end HermOne

#print axioms HermOne.ml_eq
#print axioms HermOne.cj_mul
#print axioms HermOne.h_zero
#print axioms HermOne.sq_one
#print axioms HermOne.sub_val
#print axioms HermOne.nz
#print axioms HermOne.fin
#print axioms HermOne.one_basis
#print axioms HermOne.two_basis
