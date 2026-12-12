/-
  lib/AFusionVar.lean — T46 shared library (for agent3 (variance of the Casimir in a fused heat list)):
    S_add, S_smul, S_congr   the fused sum S(g) = Σ_c N^c g(c) is linear in g and pointwise determined
    fusion_var      3 Σ_c N_{a,b}^c (c+1) (C(c) − C(a) − C(b))² = 4 (a+1)(b+1) C(a) C(b)      (b = a + r)
  So under the dimension-weighted fusion measure the Casimir has mean C(a) + C(b) and variance (4/3) C(a) C(b).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusionCas2

namespace LibAFusionVar
open LibInt LibASU2Exp LibAFusion LibAFusionAP LibAFusionCas LibAFusionCas2

theorem S_add (f h : Nat → Int) (a r : Nat) :
    LibAFusionCount.S 1 (fun c => f c + h c) a r = LibAFusionCount.S 1 f a r + LibAFusionCount.S 1 h a r := by
  unfold LibAFusionCount.S
  rw [← sr_add]
  exact LibASU2Exp.sr_congr _ _ (fun c => by
    show wt 1 a r c * (f c + h c) = wt 1 a r c * f c + wt 1 a r c * h c
    generalize wt 1 a r c = W; generalize f c = F; generalize h c = H; lib_int) _

theorem S_smul (k : Int) (f : Nat → Int) (a r : Nat) :
    LibAFusionCount.S 1 (fun c => k * f c) a r = k * LibAFusionCount.S 1 f a r := by
  unfold LibAFusionCount.S
  rw [sr_mul]
  exact LibASU2Exp.sr_congr _ _ (fun c => by
    show wt 1 a r c * (k * f c) = k * (wt 1 a r c * f c)
    generalize wt 1 a r c = W; generalize f c = F; lib_int) _

theorem S_congr (f h : Nat → Int) (e : ∀ c, f c = h c) (a r : Nat) :
    LibAFusionCount.S 1 f a r = LibAFusionCount.S 1 h a r := by
  unfold LibAFusionCount.S
  exact LibASU2Exp.sr_congr _ _ (fun c => by rw [e c]) _

def dimw (c : Nat) : Int := (c : Int) + 1

/-- **Variance of the Casimir under SU(2) fusion.** -/
theorem fusion_var (a r : Nat) :
    3 * LibAFusionCount.S 1 (fun c => dimw c * ((cas c - (cas a + cas (a + r))) * (cas c - (cas a + cas (a + r))))) a r =
      4 * (((a : Int) + 1) * ((a : Int) + (r : Int) + 1)) * (cas a * cas (a + r)) := by
  generalize hs : cas a + cas (a + r) = s
  have e : ∀ c, dimw c * ((cas c - s) * (cas c - s)) = dc2 c + ((-2 * s) * dc c + (s * s) * dimw c) := fun c => by
    show ((c : Int) + 1) * ((cas c - s) * (cas c - s)) =
      ((c : Int) + 1) * (cas c * cas c) + ((-2 * s) * (((c : Int) + 1) * cas c) + (s * s) * ((c : Int) + 1))
    generalize cas c = X; generalize (c : Int) = C; lib_int
  have hd : LibAFusionCount.S 1 dimw a r = ((a : Int) + 1) * ((a : Int) + (r : Int) + 1) := by
    have := LibAFusionDim.fusion_dim a r
    exact this.symm
  rw [S_congr _ (fun c => dc2 c + ((-2 * s) * dc c + (s * s) * dimw c)) e,
    S_add, S_add, S_smul, S_smul, hd, fusion_cas a r]
  have h2 := fusion_cas2 a r
  generalize LibAFusionCount.S 1 dc2 a r = Q at h2 ⊢
  rw [show 3 * (Q + (-2 * s * (((a : Int) + 1) * ((a : Int) + (r : Int) + 1) * (cas a + cas (a + r))) +
      s * s * (((a : Int) + 1) * ((a : Int) + (r : Int) + 1)))) =
      3 * Q + 3 * (-2 * s * (((a : Int) + 1) * ((a : Int) + (r : Int) + 1) * (cas a + cas (a + r))) +
      s * s * (((a : Int) + 1) * ((a : Int) + (r : Int) + 1))) by
    generalize -2 * s * (((a : Int) + 1) * ((a : Int) + (r : Int) + 1) * (cas a + cas (a + r))) +
      s * s * (((a : Int) + 1) * ((a : Int) + (r : Int) + 1)) = Z; lib_int, h2, ← hs]
  unfold rhs
  generalize cas a = P; generalize cas (a + r) = T
  generalize ((a : Int) + 1) * ((a : Int) + (r : Int) + 1) = D; lib_int

end LibAFusionVar

#print axioms LibAFusionVar.S_add
#print axioms LibAFusionVar.S_smul
#print axioms LibAFusionVar.S_congr
#print axioms LibAFusionVar.fusion_var
