/-
  lib/Quat11Iso.lean — T46 shared library (G2218, for agent1 T51/G4 (E1b-iii)): every left ideal I of norm p (p = 2, 3)
  of the level-11 order has the theta series of one of the two classes, r_I(pn) = r₁(n) or r₂(n) (n = 1 … 6):
    p = 2:  I = Λ(1 + j) + 2Λ ↦ r₁;  Λ(θ + j) + 2Λ, Λ(1 + θj) + 2Λ ↦ r₂        (B(2) first row 1, 2)
    p = 3:  I = Λθ + 3Λ, Λ(θ − 1) + 3Λ ↦ r₁;  Λ(θ ± θj) + 3Λ ↦ r₂               (B(3) first row 2, 2)
  using the proved complete lists of lib/Quat11ThetaP (rI) and lib/Quat11Hecke2 (c1, c2).
  Lean 4 core only, decided counts, no axioms.
-/
import lib.Quat11ThetaP
import lib.Quat11Hecke2
import lib.Quat11Ideals3

namespace LibQuat11Iso
open LibQuat11Enum LibQuat11ThetaP LibQuat11Ideals2 LibQuat11Hecke2 LibQuat11Orb3 LibQuat11NonPrin3

def ns6 : List Nat := [1, 2, 3, 4, 5, 6]

def thI (q : Nat) (g : El) (n : Nat) : Nat := (rI q g (((q + 1) * n : Nat) : Int) 5).length

/-- **p = 2: the three ideals of norm 2 have the theta series of Λ, J, J.** -/
theorem iso2 : ns6.map (thI 1 g0) = ns6.map (fun (n : Nat) => c1 (n : Int)) ∧
    ns6.map (thI 1 g1) = ns6.map (fun (n : Nat) => c2 (n : Int)) ∧
    ns6.map (thI 1 g2) = ns6.map (fun (n : Nat) => c2 (n : Int)) := by
  decide +kernel

/-- **p = 3: the four ideals of norm 3 have the theta series of Λ, Λ, J, J.** -/
theorem iso3 : ns6.map (thI 2 th) = ns6.map (fun (n : Nat) => c1 (n : Int)) ∧
    ns6.map (thI 2 th1) = ns6.map (fun (n : Nat) => c1 (n : Int)) ∧
    ns6.map (thI 2 xa) = ns6.map (fun (n : Nat) => c2 (n : Int)) ∧
    ns6.map (thI 2 xb) = ns6.map (fun (n : Nat) => c2 (n : Int)) := by
  decide +kernel

end LibQuat11Iso

#print axioms LibQuat11Iso.iso2
#print axioms LibQuat11Iso.iso3
