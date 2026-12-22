/-
  lib/acc/AccFieldCost37.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F37: the layer conditions
  of the closed forms ft_le/fc_le (AccFieldCost31/32) for the layer list shL Gl Bd D N of the counted LF. If every layer
  of the recursion has level depth2 N ≤ J and at most Gm gates (ShJ), then
      LayOK2 a W Gm (J·kk a W J) (cb J (a + 1)) (3^J·W) (shL Gl Bd D N)                          (shJ_lay)
  and ShJ holds with J = depth2 of the final norm parameter nF (shJ_of; the norm only grows).
  using ca_le, ta_le, wa_eq and the monotonicity in the level.
    ShJ, shJ_lay, nF, GmOK, n_le_nF, shJ_of
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost36

namespace LibAccFieldCost37
open LibAccSatCostB9 LibAccSatCostB16 LibAccTopMajC LibAccDepthBd LibAccDepth2 LibAccFoldI LibAccFieldCost30
  LibAccFieldCost31 LibAccFieldCost32 LibAccFieldCost33

/-- every layer of the shL recursion has level ≤ J and at most Gm gates. -/
def ShJ (J Gm : Nat) : GL → List (Nat × Nat) → Nat → Nat → Prop
  | [], _, _, _ => True
  | (gs, _, _, _) :: Gl, Bd, D, N => (depth2 N ≤ J ∧ gs.length ≤ Gm) ∧
    ShJ J Gm Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)

theorem shJ_lay (a W J Gm : Nat) : ∀ (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat), ShJ J Gm Gl Bd D N →
    LayOK2 a W Gm (J * kk a W J) (cb J (a + 1)) (3 ^ J * W) (shL Gl Bd D N)
  | [], _, _, _, _ => trivial
  | (gs, _, _, _) :: Gl, Bd, D, N, ⟨⟨hj, hg⟩, h⟩ => by
    refine ⟨hg, ?_, ?_, ?_, shJ_lay a W J Gm Gl _ _ _ h⟩
    · exact Nat.le_trans (ca_le a W _) (Nat.mul_le_mul hj (kk_mono a W hj))
    · exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (ta_le a _) (cb_mono (Nat.le_add_left 1 a) hj))
    · rw [wa_eq]; exact Nat.mul_le_mul_right W (pw3_mono hj)

/-- the final norm parameter of the recursion. -/
def nF : GL → List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _, N => N
  | (_, _, _, _) :: Gl, Bd, D, N => nF Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)

/-- the gate counts of the layers are at most Gm. -/
def GmOK (Gm : Nat) : GL → Prop
  | [] => True
  | (gs, _, _, _) :: Gl => gs.length ≤ Gm ∧ GmOK Gm Gl

theorem n_le_nF : ∀ (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat), LibAccDNBound.B1 Bd → 1 ≤ N → N ≤ nF Gl Bd D N
  | [], _, _, _, _, _ => Nat.le_refl _
  | (_, _, _, _) :: Gl, Bd, D, N, hB, hN => by
    have h1 : 1 ≤ aN (depth2 N) (hdB Bd).2 ^ D :=
      LibAccClosedArith.one_le_pow (LibAccMixedSize.one_le_aN _ _ (LibAccDNBound.hdB_two Bd hB)) D
    have h2 : N ≤ N * aN (depth2 N) (hdB Bd).2 ^ D := LibAccClosedBound.le_mul_r N _ h1
    exact Nat.le_trans h2 (n_le_nF Gl (tlB Bd) _ _ (LibAccDNBound.tlB_B1 Bd hB) (Nat.le_trans hN h2))

/-- **The level bound from the final norm.** -/
theorem shJ_of (Gm : Nat) : ∀ (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat), LibAccDNBound.B1 Bd → 1 ≤ N →
    GmOK Gm Gl → ShJ (depth2 (nF Gl Bd D N)) Gm Gl Bd D N
  | [], _, _, _, _, _, _ => trivial
  | (gs, k, n, t) :: Gl, Bd, D, N, hB, hN, ⟨hg, hG⟩ => by
    have h1 : 1 ≤ aN (depth2 N) (hdB Bd).2 ^ D :=
      LibAccClosedArith.one_le_pow (LibAccMixedSize.one_le_aN _ _ (LibAccDNBound.hdB_two Bd hB)) D
    have h2 : N ≤ N * aN (depth2 N) (hdB Bd).2 ^ D := LibAccClosedBound.le_mul_r N _ h1
    have hN' : 1 ≤ N * aN (depth2 N) (hdB Bd).2 ^ D := Nat.le_trans hN h2
    have hle : N ≤ nF ((gs, k, n, t) :: Gl) Bd D N :=
      Nat.le_trans h2 (n_le_nF Gl (tlB Bd) _ _ (LibAccDNBound.tlB_B1 Bd hB) hN')
    exact ⟨⟨LibAccMixedSize.depth2_mono hle, hg⟩, shJ_of Gm Gl (tlB Bd) _ _ (LibAccDNBound.tlB_B1 Bd hB) hN' hG⟩

end LibAccFieldCost37

#print axioms LibAccFieldCost37.shJ_lay
#print axioms LibAccFieldCost37.n_le_nF
#print axioms LibAccFieldCost37.shJ_of
