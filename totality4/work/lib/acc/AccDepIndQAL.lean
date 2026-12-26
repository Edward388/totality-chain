/-
  lib/acc/AccDepIndQAL.lean — T46 shared library, P vs NP cell 5' (round 1031, wall W60: depth trade-off, linear loss).
  AccDepIndQA.dep_indQA with the block step AccDepBlkQL.blk_existQL: TrQAL ends in 4 n J <= 192 W + n whenever
  8 (24 + 2p) 2^J <= n, and each layer step has loss (K0+1) p (10s+1) when 10s+1 <= p (instead of (2s+1)(s+1) <= p).
  With q = p + 1 of size n^delta this allows n^delta / 10 big gates per layer (n^(delta/2) before).
    TrQAL (definition); trQAL_mono, dep2_baseQAL, dep_indQAL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepInd
import lib.acc.AccDepBlkQL
import lib.acc.AccMixWireA
namespace LibAccDepIndQAL
set_option autoImplicit false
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
open LibAccDepInd (rb)
open LibAccBlkZsQPartL (MzL)
open LibAccDepBlkQL (blk_existQL)

/-- the trade-off statement, modulus-free base, by recursion on the layers. -/
def TrQAL (p : Nat) : List Lay → Nat → Nat → Nat → Prop
  | [], _, n, W => ∀ J, 8 * (2 * 12 + 2 * p) * 2 ^ J ≤ n → 4 * n * J ≤ 16 * 12 * W + n
  | (R, w, _) :: L, r, n, W => ∀ θ D, 2 * (θ * W) ≤ (D + 1) * n → ∃ s, (θ + 1) * s ≤ W ∧
      (10 * s + 1 ≤ p → ∃ K0, n ≤ 2 * ((D + 1) * ((K0 + 1) * MzL p s)) ∧
        (0 < K0 → TrQAL p L r K0 (gsum (fun i => cX (Nm (w i)) R) (rb L r))))

theorem trQAL_mono (p : Nat) : ∀ (L : List Lay) (r n W W' : Nat), W ≤ W' → TrQAL p L r n W → TrQAL p L r n W'
  | [], _, _, _, _, hle, h => fun J hJ => Nat.le_trans (h J hJ) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _)
  | (_, _, _) :: _, _, _, _, _, hle, h => fun θ D hW =>
    match h θ D (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left θ hle)) hW) with
    | ⟨s, h1, h2⟩ => ⟨s, Nat.le_trans h1 hle, h2⟩

theorem dep2_baseQAL (p : Nat) (h6 : md (p + 1) 6 ≠ 0) (n r : Nat) (ab hb : Nat → Nat → Nat) (T : Nat → Bool)
    (hc : ∀ x, outT T r [] (fun t => bv n ab hb t x) = Nat.beq (md (p + 1) (sw (fun _ => 1) x n)) 0) :
    TrQAL p [] r n (gsum (fun t => cX (Ns ab t) n) r) := by
  intro J hJ
  cases n with
  | zero =>
    exact absurd hJ (Nat.not_le_of_gt (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.lt_of_lt_of_le (by decide : 0 < 24) (Nat.le_add_right 24 _))) (LibAccScaleSum.pow2_pos J)))
  | succ m =>
    exact LibAccMixWireA.mix_modqA p h6 m r (fun t => LibAccAOKill.LG.md (ab t) (hb t)) T J hJ hc

/-- **The trade-off for every depth, loss p (10s+1), modulus-free base.** -/
theorem dep_indQAL (p : Nat) (hp : LibZp.Prime1 p) (h6 : md (p + 1) 6 ≠ 0) (r : Nat) (T : Nat → Bool) :
    ∀ (L : List Lay) (n : Nat) (ab hb : Nat → Nat → Nat),
      (∀ x, outT T r L (fun t => bv n ab hb t x) = Nat.beq (md (p + 1) (sw (fun _ => 1) x n)) 0) →
      TrQAL p L r n (gsum (fun t => cX (Ns ab t) n) (rb L r))
  | [], n, ab, hb, hc => dep2_baseQAL p h6 n r ab hb T hc
  | (R, w, h) :: L, n, ab, hb, hc => fun θ D hW =>
    ⟨cntS (Bth ab n θ) R, LibAccDep3Fan.big_cnt ab n θ R, fun hB =>
      match blk_existQL p hp n R r D θ ab hb ((R, w, h) :: L) T hB hW hc with
      | ⟨_, n', ab', K0, bl, kt, hc', hn, hb4⟩ =>
        ⟨K0, hn, fun hpos =>
          match hb4 hpos with
          | ⟨hK, hkt, h0, h1⟩ =>
            trQAL_mono p L r K0 _ _ (zw_le n' R (rb L r) K0 ab' hb w bl kt hkt)
              (dep_indQAL p hp h6 r T L K0 (WzA n' R ab' hb w bl kt) (hbZ R hb w h)
                (red_gen p n' R r K0 ab' hb w h L T bl kt hc' hK hkt h0 h1))⟩⟩


end LibAccDepIndQAL

#print axioms LibAccDepIndQAL.TrQAL
#print axioms LibAccDepIndQAL.trQAL_mono
#print axioms LibAccDepIndQAL.dep2_baseQAL
#print axioms LibAccDepIndQAL.dep_indQAL
