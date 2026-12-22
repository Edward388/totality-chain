import lib.acc.AccDep3Fan
/-
  lib/acc/AccDep4Red.lean — T46 shared library, P vs NP cell 5' (round 413, wall W60: depth 4 reduces to depth 3).
  A depth-4 MOD_6 circuit has bottom gates (ab, hb), first middle gates (wm, hm), second middle gates (wm2, hm2) and
  a top MOD_6 gate with any output map (m4v). Under a block substitution sub bl z whose blocks satisfy the depth-3
  hypotheses (each bottom gate nonzero on one block only, block sizes 1 mod q), each first middle gate becomes a
  bottom gate in z with weights WzA and output map hbZ (mid_bv, from AccDep3Red.mid_val), so the substituted circuit
  is a depth-3 MOD_6 circuit on K variables computing MOD_q (red4), whose bottom wires are at most the first middle
  wires W_m1 (zw_le). With AccDep3Fan on it (dep4_blocks): if 2 θ W_m1 ≤ (D+1) K, then some K' has
  K ≤ 2 (D+1) 6^{s'} (6uK'+6u), (θ+1) s' ≤ W_m1, and 2K'J ≤ 8(12+2Q) W_m2 + K' whenever 8(12+2Q) 2^J ≤ K'.
    mid_bv, red4, zw_le, dep4_blocks
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep4Red
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccHashAvg (cX)
open LibAccBlockSub (sub colsum md_sub_congr)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (bv mv Wz Cc mid_val)
open LibAccDep3Wire (Nm zwires_le)
open LibAccIndep (gsum_le')
open LibAccDep3Fan (Bth dep3_fan)

/-- depth-4 second middle gate. -/
def m4v (n R R1 : Nat) (ab hb wm hm wm2 hm2 : Nat → Nat → Nat) (i : Nat) (x : Nat → Bool) : Nat :=
  hm2 i (md 6 (gsum (fun i1 => wm2 i i1 * mv n R ab hb wm hm i1 x) R1))

/-- first middle gates as bottom gates in z. -/
def WzA (n R : Nat) (ab hb wm : Nat → Nat → Nat) (bl kt : Nat → Nat) : Nat → Nat → Nat :=
  fun i1 => Wz n R ab hb wm bl kt i1

def hbZ (R : Nat) (hb wm hm : Nat → Nat → Nat) : Nat → Nat → Nat := fun i1 y => hm i1 (md 6 (Cc R hb wm i1 + y))

theorem mid_bv (n R K : Nat) (ab hb wm hm : Nat → Nat → Nat) (bl kt : Nat → Nat) (hK : ∀ j, j < n → bl j ≤ K)
    (hkt : ∀ t, t < R → kt t < K) (h0 : ∀ t, t < R → ∀ k, k < K → k ≠ kt t → md 6 (colsum (ab t) bl n k) = 0)
    (i1 : Nat) (z : Nat → Bool) :
    mv n R ab hb wm hm i1 (sub bl z) = bv K (WzA n R ab hb wm bl kt) (hbZ R hb wm hm) i1 z :=
  mid_val n R K ab hb wm hm bl kt hK hkt h0 i1 z

/-- **Depth 4 to depth 3.** -/
theorem red4 (Q n R R1 r K : Nat) (ab hb wm hm wm2 hm2 : Nat → Nat → Nat) (T : Nat → Bool) (bl kt : Nat → Nat)
    (hc : ∀ x, T (md 6 (gsum (fun i => m4v n R R1 ab hb wm hm wm2 hm2 i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hK : ∀ j, j < n → bl j ≤ K) (hkt : ∀ t, t < R → kt t < K)
    (h0 : ∀ t, t < R → ∀ k, k < K → k ≠ kt t → md 6 (colsum (ab t) bl n k) = 0)
    (h1 : ∀ k, k < K → md (Q + 1) (colsum (fun _ => 1) bl n k) = md (Q + 1) 1) :
    ∀ z, T (md 6 (gsum (fun i => mv K R1 (WzA n R ab hb wm bl kt) (hbZ R hb wm hm) wm2 hm2 i z) r))
      = Nat.beq (md (Q + 1) (sw (fun _ => 1) z K)) 0 := by
  intro z
  have each : ∀ i, m4v n R R1 ab hb wm hm wm2 hm2 i (sub bl z)
      = mv K R1 (WzA n R ab hb wm bl kt) (hbZ R hb wm hm) wm2 hm2 i z := by
    intro i
    show hm2 i (md 6 (gsum (fun i1 => wm2 i i1 * mv n R ab hb wm hm i1 (sub bl z)) R1))
      = hm2 i (md 6 (gsum (fun i1 => wm2 i i1 * bv K (WzA n R ab hb wm bl kt) (hbZ R hb wm hm) i1 z) R1))
    rw [gsum_congr _ _ R1 (fun i1 _ => by rw [mid_bv n R K ab hb wm hm bl kt hK hkt h0 i1 z])]
  rw [← gsum_congr _ _ r (fun i _ => each i), hc (sub bl z), md_sub_congr (Q + 1) (Nat.succ_pos Q) bl n K hK h1 z]

/-- the z-bottom wires are at most the first middle wires. -/
theorem zw_le (n R R1 K : Nat) (ab hb wm : Nat → Nat → Nat) (bl kt : Nat → Nat) (hkt : ∀ t, t < R → kt t < K) :
    gsum (fun i1 => cX (Ns (WzA n R ab hb wm bl kt) i1) K) R1 ≤ gsum (fun i1 => cX (Nm (wm i1)) R) R1 :=
  gsum_le' _ _ R1 (fun i1 _ => zwires_le n R K ab hb wm (fun _ _ => 0) bl kt hkt i1)

/-- **Depth-4 bound from blocks:** the depth-3 trade-off one level up. -/
theorem dep4_blocks (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R R1 r K u D θ : Nat) (ab hb wm hm wm2 hm2 : Nat → Nat → Nat)
    (T : Nat → Bool) (bl kt : Nat → Nat) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => m4v n R R1 ab hb wm hm wm2 hm2 i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hK : ∀ j, j < n → bl j ≤ K) (hkt : ∀ t, t < R → kt t < K)
    (h0 : ∀ t, t < R → ∀ k, k < K → k ≠ kt t → md 6 (colsum (ab t) bl n k) = 0)
    (h1 : ∀ k, k < K → md (Q + 1) (colsum (fun _ => 1) bl n k) = md (Q + 1) 1)
    (hW : 2 * (θ * gsum (fun i1 => cX (Nm (wm i1)) R) R1) ≤ (D + 1) * K) :
    (θ + 1) * cntS (Bth (WzA n R ab hb wm bl kt) K θ) R1 ≤ gsum (fun i1 => cX (Nm (wm i1)) R) R1 ∧
    ∃ K', K ≤ 2 * ((D + 1) * (6 ^ cntS (Bth (WzA n R ab hb wm bl kt) K θ) R1 * (K' * (6 * u) + 6 * u))) ∧
      ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K' →
        2 * K' * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm2 i)) R1) r + K' := by
  have hz := zw_le n R R1 K ab hb wm bl kt hkt
  have f := dep3_fan Q h6 K R1 r u D θ (WzA n R ab hb wm bl kt) (hbZ R hb wm hm) wm2 hm2 T hu0 hu
    (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left θ hz)) hW)
    (red4 Q n R R1 r K ab hb wm hm wm2 hm2 T bl kt hc hK hkt h0 h1)
  exact ⟨Nat.le_trans f.1 hz, f.2⟩

end LibAccDep4Red

#print axioms LibAccDep4Red.mid_bv
#print axioms LibAccDep4Red.red4
#print axioms LibAccDep4Red.zw_le
#print axioms LibAccDep4Red.dep4_blocks
