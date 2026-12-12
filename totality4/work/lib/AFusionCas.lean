/-
  lib/AFusionCas.lean — T46 shared library (for agent3 (SU(2) Casimir / second moment of heat lists)):
    cas          C(c) = c(c+2) (Casimir of the (c+1)-dimensional irrep, times 4)
    ap_cas       Σ_{l ≤ a} (r+2l+1) C(r+2l) = (a+1)(a+r+1)(C(a) + C(a+r))
    fusion_cas   Σ_c N_{a,b}^c (c+1) C(c) = (a+1)(b+1)(C(a) + C(b))     (b = a + r; additivity of the Casimir)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusionAP

namespace LibAFusionCas
open LibInt LibASU2Exp LibAFusion LibAFusionAP

def cas (c : Nat) : Int := (c : Int) * ((c : Int) + 2)

def dc (c : Nat) : Int := ((c : Int) + 1) * cas c

theorem ap_cas (r : Nat) : ∀ a, sr (fun l => dc (r + 2 * l)) (a + 1) =
    ((a : Int) + 1) * ((a : Int) + (r : Int) + 1) * (cas a + cas (a + r))
  | 0 => by
    show 0 + dc (r + 2 * 0) = ((0 : Int) + 1) * ((0 : Int) + (r : Int) + 1) * (cas 0 + cas (0 + r))
    rw [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    show 0 + ((r : Int) + 1) * ((r : Int) * ((r : Int) + 2)) =
      ((0 : Int) + 1) * ((0 : Int) + (r : Int) + 1) * ((0 : Int) * ((0 : Int) + 2) + (r : Int) * ((r : Int) + 2))
    generalize (r : Int) = R; lib_int
  | a + 1 => by
    show sr (fun l => dc (r + 2 * l)) (a + 1) + dc (r + 2 * (a + 1)) = _
    rw [ap_cas r a]
    show ((a : Int) + 1) * ((a : Int) + (r : Int) + 1) * ((a : Int) * ((a : Int) + 2) + ((a : Int) + (r : Int)) * (((a : Int) + (r : Int)) + 2)) +
        (((r : Int) + 2 * ((a : Int) + 1)) + 1) * (((r : Int) + 2 * ((a : Int) + 1)) * (((r : Int) + 2 * ((a : Int) + 1)) + 2)) =
      (((a : Int) + 1) + 1) * (((a : Int) + 1) + (r : Int) + 1) *
        (((a : Int) + 1) * (((a : Int) + 1) + 2) + (((a : Int) + 1) + (r : Int)) * ((((a : Int) + 1) + (r : Int)) + 2))
    generalize (a : Int) = A; generalize (r : Int) = R; lib_int

/-- **Additivity of the Casimir under SU(2) fusion.** -/
theorem fusion_cas (a r : Nat) :
    LibAFusionCount.S 1 dc a r = ((a : Int) + 1) * ((a : Int) + (r : Int) + 1) * (cas a + cas (a + r)) := by
  rw [fusion_ap dc r a, ap_cas r a]

end LibAFusionCas

#print axioms LibAFusionCas.ap_cas
#print axioms LibAFusionCas.fusion_cas
