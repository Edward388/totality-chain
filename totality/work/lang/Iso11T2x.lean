/-
  lang/Iso11T2x — T51 / G4 (b2), step (E1b-T2): **the 4-dimensional box count is the coefficient of θ_q²**:
    Σ_(x ∈ box4 B) [N α + N β = m] = conv θ_B θ_B m,   θ_B i = Σ_(z ∈ box B) [N z = i]
  (BijCount.sumK_pairsG splits box4 = box × box; Conv11.conv_level turns the double sum into the Cauchy product).
  So the left side of Iso11T2w.t2_row1 with G = 1 is a coefficient of θ_q² (r₁) for B large (Iso11T2e).
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.BijCount
import lang.Conv11
import lib.RingTac
import lib.IntRing

namespace Iso11T2x

open DetChain YMChain GLnLocal
open Inv11 (E Z)
open Euc11 (en nrm nrm_cast)

/-- pointwise: the norm indicator is the shifted delta at nrm α + nrm β. -/
theorem pt (m : Nat) (z y : Int × Int) :
    (if en z + en y = Int.ofNat m then (1 : Int) else 0) =
      Z.mul (Z.mul 1 1) (Trunc.shn Z (nrm y + nrm z) (delta Z) m) := by
  have c : Int.ofNat (nrm y + nrm z) = en z + en y :=
    calc Int.ofNat (nrm y + nrm z) = Int.ofNat (nrm y) + Int.ofNat (nrm z) := rfl
      _ = en y + en z := by rw [nrm_cast, nrm_cast]
      _ = en z + en y := by lib_int
  by_cases h : en z + en y = Int.ofNat m
  · have e : nrm y + nrm z = m := Int.ofNat.inj (c.trans h)
    rw [FiniteRecChain.ite_pos' _ _ h, e, Conv11.shn_delta_eq Z m] <;> rfl
  · have ne : m ≠ nrm y + nrm z := fun e => h (by rw [← c, e])
    rw [FiniteRecChain.ite_neg' _ _ h, Conv11.shn_delta_ne Z (nrm y + nrm z) m ne] <;> rfl

/-- **box4 norm count = θ_q² coefficient.** -/
theorem box4_conv (m B : Nat) :
    sumK Z (fun x : BijCount.P4 => if en x.1 + en x.2 = Int.ofNat m then (1 : Int) else 0) (BijCount.box4 B) =
      conv Z (fun i => sumK Z (fun z => Z.mul (E i z) 1) (HeckeMult.box B))
        (fun j => sumK Z (fun y => Z.mul (E j y) 1) (HeckeMult.box B)) m :=
  calc sumK Z (fun x : BijCount.P4 => if en x.1 + en x.2 = Int.ofNat m then (1 : Int) else 0) (BijCount.box4 B)
      = sumK Z (fun z => sumK Z (fun y => if en z + en y = Int.ofNat m then (1 : Int) else 0) (HeckeMult.box B))
          (HeckeMult.box B) := BijCount.sumK_pairsG _ _ _
    _ = sumK Z (fun z => sumK Z (fun y => Z.mul (Z.mul 1 1) (Trunc.shn Z (nrm y + nrm z) (delta Z) m))
          (HeckeMult.box B)) (HeckeMult.box B) :=
        sumK_ext Z _ _ (fun z => sumK_ext Z _ _ (fun y => pt m z y) _) _
    _ = conv Z (fun i => sumK Z (fun z => Z.mul (E i z) 1) (HeckeMult.box B))
          (fun j => sumK Z (fun y => Z.mul (E j y) 1) (HeckeMult.box B)) m :=
        (Conv11.conv_level (fun _ => (1 : Int)) (fun _ => (1 : Int)) (HeckeMult.box B) m).symm

end Iso11T2x

#print axioms Iso11T2x.pt
#print axioms Iso11T2x.box4_conv
