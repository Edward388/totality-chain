/-
  lang/GalIrr — irreducibility of an ℓ-adic Galois representation given as a compatible system (needed by rung L6
  of the LGL statement).
  ρ : G_F → GL_n(ℤ_ℓ) is reducible over ℚ_ℓ iff it fixes a saturated sublattice of rank r, 0 < r < n, iff
  (conjugating by some B ∈ GL_n(ℤ_ℓ)) it is block upper triangular with an r × r block. At level k this reads: some
  B, invertible mod ℓ^(k+1), with B⁻¹ ρ_k(σ) B ≡ block upper triangular (entries (i, j), i ≥ r > j, vanish)
  for every σ. A stable summand at level k reduces to one at every lower level, and the sets of stable summands
  are finite, so (König) "at every level" is the same as "one compatible ℓ-adic lattice".
    BlockUpper ℓk r n A     entries (i, j) with r ≤ i < n, j < r vanish mod ℓk
    StableAt ρ k r          some B, B' with B B' ≡ 1 and B' ρ_k(σ) B block upper triangular (mod ℓ^(k+1)) for all σ
    Reducible ρ             at every level some 0 < r < n is stable
    Irreducible ρ           ¬ Reducible ρ                  (irreducible over ℚ_ℓ)
  Lean 4 core plus lang/LGLGal; definitions, no axioms.
-/
import lang.LGLGal

namespace GalIrr

open NumField GalFin GalRep

/-- the entries (i, j) with r ≤ i < n and j < r vanish modulo m. -/
def BlockUpper (m : Int) (r n : Nat) (A : Mat) : Prop :=
  ∀ i j : Nat, r ≤ i → i < n → j < r → Exists fun c : Int => entry A i j = m * c

/-- at level k the rank-r summand spanned by the first r columns of B is stable. -/
def StableAt {F : NF} {ℓ n : Nat} (ρ : GalRepL F ℓ n) (k r : Nat) : Prop :=
  Exists fun B : Mat => Exists fun B' : Mat =>
    MatEqMod (Int.ofNat (ℓ ^ (k + 1))) (mmI n B B') (idI n) ∧ MatEqMod (Int.ofNat (ℓ ^ (k + 1))) (mmI n B' B) (idI n) ∧
    ∀ a : Nat, a < (ρ.lev k).gal.G.length →
      BlockUpper (Int.ofNat (ℓ ^ (k + 1))) r n (mmI n (mmI n B' ((ρ.lev k).rho a)) B)

/-- **ρ is reducible over ℚ_ℓ**. -/
def Reducible {F : NF} {ℓ n : Nat} (ρ : GalRepL F ℓ n) : Prop :=
  ∀ k : Nat, Exists fun r : Nat => 0 < r ∧ r < n ∧ StableAt ρ k r

/-- **ρ is irreducible over ℚ_ℓ**. -/
def Irreducible {F : NF} {ℓ n : Nat} (ρ : GalRepL F ℓ n) : Prop := Reducible ρ → False

end GalIrr

#print axioms GalIrr.BlockUpper
#print axioms GalIrr.StableAt
#print axioms GalIrr.Reducible
#print axioms GalIrr.Irreducible
