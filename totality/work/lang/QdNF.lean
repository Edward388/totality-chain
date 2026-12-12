/-
  lang/QdNF — the quadratic field ℚ(√d) = ℚ[y]/(y² − d) for an integer d that is not a square (P1g1), and
  y² − d is squarefree modulo every prime p ∤ 2d:  (−2b)(y² − d) + (b y)(2y) = 2 d b ≡ 1 (mod p).
    fD          y² − d
    noroot_d    r² − d ≠ 0 when d is not a square
    nfD         ℚ(√d) as a number field
    sqf_d       SqfreeMod p (y² − d) given 2 d b = 1 + p t
  Lean 4 core plus lang/ZPDeg3; proofs by hand, no axioms.
-/
import lang.ZPDeg3

namespace QdNF

open NumField ZPDeg ZPDeg2 ZPDeg3

/-- y² − d. -/
def fD (d : Int) : ZP := [-d, 0, 1]

theorem noroot_d (d : Int) (hd : ∀ r : Int, r * r = d → False) (r : Int) :
    r * r + cf (fD d) 1 * r + cf (fD d) 0 ≠ 0 := fun e =>
  have e' : r * r + 0 * r + -d = 0 := e
  hd r ((by lib_int : r * r = (r * r + 0 * r + -d) + d).trans (by rw [e']; lib_int))

/-- **ℚ(√d)** for a non-square integer d. -/
def nfD (d : Int) (hd : ∀ r : Int, r * r = d → False) : NF where
  f := fD d
  monic := rfl
  pos := Nat.le_succ 1
  irr := irr_deg2 (fD d) rfl rfl (noroot_d d hd)

/-- **y² − d is squarefree mod p** when 2 d is invertible mod p. -/
theorem sqf_d (d : Int) (p : Nat) (b t : Int) (h : 2 * d * b = 1 + Int.ofNat p * t) : SqfreeMod p (fD d) :=
  ⟨[-2 * b], [0, b], fun i => match i with
    | 0 => ⟨t, by
        show ((-2 * b) * (-d) + 0) + ((0 : Int) * ((1 : Int) * 0) + 0) - 1 = Int.ofNat p * t
        rw [(by lib_int : ((-2 * b) * (-d) + 0) + ((0 : Int) * ((1 : Int) * 0) + 0) - 1 = 2 * d * b - 1), h]
        lib_int⟩
    | 1 => ⟨0, by
        show (-2 * b) * 0 + ((0 : Int) * ((2 : Int) * 1) + (b * ((1 : Int) * 0) + 0)) - 0 = Int.ofNat p * 0
        lib_int⟩
    | 2 => ⟨0, by
        show (-2 * b) * 1 + b * ((2 : Int) * 1) - 0 = Int.ofNat p * 0
        lib_int⟩
    | i + 3 => ⟨0, by
        show cf [] i - cf [] (i + 2) = Int.ofNat p * 0
        rw [cf_nil, cf_nil]; lib_int⟩⟩

end QdNF

#print axioms QdNF.fD
#print axioms QdNF.noroot_d
#print axioms QdNF.nfD
#print axioms QdNF.sqf_d
