import lib.acc.AccDepBlk
/-
  lib/acc/AccDepInd.lean — T46 shared library, P vs NP cell 5' (round 419, wall W60: the trade-off for every depth).
  For a MOD_6 circuit of any depth (bottom (ab, hb), layers L, top MOD_6 gate over r gates with any output map)
  computing MOD_q on n inputs, Tr L r n W_b holds (dep_ind), where Tr is defined by recursion on the layers:
  with no layer left it is the depth-2 bound 2nJ ≤ c W + n (c = 8(12+2Q), whenever c 2^J ≤ n); with a layer
  (R, w, h) on top of the bottom it says: for all θ, D with 2θW ≤ (D+1)n there are s ≤ W/(θ+1) and K0 with
  n ≤ 2(D+1) 6^s (6uK0+6u) and, if K0 > 0, Tr for the remaining layers on K0 inputs with W = the wires of
  this layer. Proof: blk_exist (AccDepBlk), red_gen (AccDepGen), zw_le (AccDep4Red), the depth-2 bound mix_modq.
    rb, Tr (definitions); tr_mono, dep2_base, dep_ind
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDepInd
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (bv)
open LibAccDep3Wire (Nm)
open LibAccDep3Fan (Bth)
open LibAccDep4Red (WzA hbZ zw_le)
open LibAccDepGen (Lay up outT red_gen)
open LibAccDepBlk (blk_exist)

/-- number of bottom gates: the fan-in range of the first layer, or r with no layer. -/
def rb : List Lay → Nat → Nat
  | [], r => r
  | (R, _, _) :: _, _ => R

/-- the trade-off statement, by recursion on the layers. -/
def Tr (c u : Nat) : List Lay → Nat → Nat → Nat → Prop
  | [], _, n, W => ∀ J, c * 2 ^ J ≤ n → 2 * n * J ≤ c * W + n
  | (R, w, _) :: L, r, n, W => ∀ θ D, 2 * (θ * W) ≤ (D + 1) * n → ∃ s K0, (θ + 1) * s ≤ W ∧
      n ≤ 2 * ((D + 1) * (6 ^ s * (K0 * (6 * u) + 6 * u))) ∧
      (0 < K0 → Tr c u L r K0 (gsum (fun i => cX (Nm (w i)) R) (rb L r)))

theorem tr_mono (c u : Nat) : ∀ (L : List Lay) (r n W W' : Nat), W ≤ W' → Tr c u L r n W → Tr c u L r n W'
  | [], _, _, _, _, hle, h => fun J hJ => Nat.le_trans (h J hJ) (Nat.add_le_add_right (Nat.mul_le_mul_left c hle) _)
  | (_, _, _) :: _, _, _, _, _, hle, h => fun θ D hW =>
    match h θ D (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left θ hle)) hW) with
    | ⟨s, K0, h1, h2, h3⟩ => ⟨s, K0, Nat.le_trans h1 hle, h2, h3⟩

/-- **Depth 2:** the bound of AccMixWire for MOD_6 bottom gates. -/
theorem dep2_base (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (u n r : Nat) (ab hb : Nat → Nat → Nat) (T : Nat → Bool)
    (hc : ∀ x, outT T r [] (fun t => bv n ab hb t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    Tr (8 * (12 + 2 * Q)) u [] r n (gsum (fun t => cX (Ns ab t) n) r) := by
  intro J hJ
  cases n with
  | zero =>
    exact absurd hJ (Nat.not_le_of_gt (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.lt_of_lt_of_le (by decide : 0 < 12) (Nat.le_add_right 12 _))) (LibAccScaleSum.pow2_pos J)))
  | succ m =>
    exact LibAccMixWire.mix_modq Q h6 m r (fun t => LibAccAOKill.LG.md (ab t) (hb t)) T J hJ hc

/-- **The trade-off for every depth.** -/
theorem dep_ind (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (u r : Nat) (T : Nat → Bool) (hu0 : 0 < u)
    (hu : md (Q + 1) (6 * u) = md (Q + 1) 1) :
    ∀ (L : List Lay) (n : Nat) (ab hb : Nat → Nat → Nat),
      (∀ x, outT T r L (fun t => bv n ab hb t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) →
      Tr (8 * (12 + 2 * Q)) u L r n (gsum (fun t => cX (Ns ab t) n) (rb L r))
  | [], n, ab, hb, hc => dep2_base Q h6 u n r ab hb T hc
  | (R, w, h) :: L, n, ab, hb, hc => fun θ D hW =>
    match blk_exist Q n R r u D θ ab hb ((R, w, h) :: L) T hu0 hu hW hc with
    | ⟨hs, n', ab', K0, bl, kt, hc', hn, hb4⟩ =>
      ⟨cntS (Bth ab n θ) R, K0, hs, hn, fun hpos =>
        match hb4 hpos with
        | ⟨hK, hkt, h0, h1⟩ =>
          tr_mono _ u L r K0 _ _ (zw_le n' R (rb L r) K0 ab' hb w bl kt hkt)
            (dep_ind Q h6 u r T hu0 hu L K0 (WzA n' R ab' hb w bl kt) (hbZ R hb w h)
              (red_gen Q n' R r K0 ab' hb w h L T bl kt hc' hK hkt h0 h1))⟩

end LibAccDepInd

#print axioms LibAccDepInd.tr_mono
#print axioms LibAccDepInd.dep2_base
#print axioms LibAccDepInd.dep_ind
