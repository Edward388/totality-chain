/-
  lang/RedO11 — T51 / G4 (b2), (E1b uniform) step (L1): **reduction mod p commutes with O-arithmetic**.
  red x = (castZ x₁, castZ x₂) : ℤ² → (O/p) = 𝔽_p²; then
    red_ml    red(x y) = (red x)(red y)          (HermRed.ml ↦ CUnique11.mO)
    red_add   red(x + y) = red x + red y
    red_en    castZ (N x) = N(red x)              (Euc11.en ↦ CUnique11.nO)
  so x ∈ I_ĉ (α ≡ ĉ β mod p) is read off in O/p: red α = c · red β.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CUnique11
import lang.HermFinal
import lang.IntCast
import lang.HasseDavenport
import lib.RingTac

namespace RedO11

open FTAChain ZMod
open LibRing (castZ)
open Euc11 (en)
open HermRed (ml)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

def red (x : Int × Int) : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1) := (castZ (𝔽) x.1, castZ (𝔽) x.2)

theorem cz_add (a b : Int) : castZ (𝔽) (a + b) = (𝔽).add (castZ (𝔽) a) (castZ (𝔽) b) := IntCast.castZ_add (𝔽) a b
theorem cz_mul (a b : Int) : castZ (𝔽) (a * b) = (𝔽).mul (castZ (𝔽) a) (castZ (𝔽) b) := HasseDavenport.castZ_mul (𝔽) a b
theorem cz_sub (a b : Int) : castZ (𝔽) (a - b) = (𝔽).add (castZ (𝔽) a) ((𝔽).neg (castZ (𝔽) b)) := by
  rw [show a - b = a + -b from rfl, cz_add, HasseDavenport.castZ_neg]

/-- **red(x y) = red x · red y.** -/
theorem red_ml (x y : Int × Int) : red m (ml x y) = CUnique11.mO m (red m x) (red m y) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  refine Prod.ext ?_ ?_
  · show castZ (𝔽) (x1 * y1 - 3 * (x2 * y2))
      = (𝔽).add ((𝔽).mul (castZ (𝔽) x1) (castZ (𝔽) y1)) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (castZ (𝔽) x2) (castZ (𝔽) y2))))
    rw [cz_sub, cz_mul, cz_mul, cz_mul]
  · show castZ (𝔽) (x1 * y2 + x2 * y1 + x2 * y2)
      = (𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) x1) (castZ (𝔽) y2)) ((𝔽).mul (castZ (𝔽) x2) (castZ (𝔽) y1))) ((𝔽).mul (castZ (𝔽) x2) (castZ (𝔽) y2))
    rw [cz_add, cz_add, cz_mul, cz_mul, cz_mul]

/-- red(x + y) = red x + red y. -/
theorem red_add (x y : Int × Int) :
    red m (HermChange.add x y) = ((𝔽).add (red m x).1 (red m y).1, (𝔽).add (red m x).2 (red m y).2) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  exact Prod.ext (cz_add m x1 y1) (cz_add m x2 y2)

/-- **castZ (N x) = N (red x).** -/
theorem red_en (x : Int × Int) : castZ (𝔽) (en x) = CUnique11.nO m (red m x) := by
  obtain ⟨x1, x2⟩ := x
  show castZ (𝔽) (x1 * x1 + x1 * x2 + 3 * (x2 * x2))
    = (𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) x1) (castZ (𝔽) x1)) ((𝔽).mul (castZ (𝔽) x1) (castZ (𝔽) x2)))
        ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (castZ (𝔽) x2) (castZ (𝔽) x2)))
  rw [cz_add, cz_add, cz_mul, cz_mul, cz_mul, cz_mul]

end RedO11

#print axioms RedO11.red
#print axioms RedO11.cz_add
#print axioms RedO11.cz_mul
#print axioms RedO11.cz_sub
#print axioms RedO11.red_ml
#print axioms RedO11.red_add
#print axioms RedO11.red_en
