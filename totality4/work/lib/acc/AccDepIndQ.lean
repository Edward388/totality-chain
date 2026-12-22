/-
  lib/acc/AccDepIndQ.lean — T46 shared library, P vs NP cell 5' (round 461, wall W60: the depth trade-off with
  polynomial loss). AccDepInd.dep_ind for MOD_q with q = p + 1 prime (6 nonzero mod q), with the block step
  AccDepBlkQ.blk_existQ: TrQ is Tr with 6^s (6uK0 + 6u) replaced by (K0+1) p (2s+1)(s+1), valid whenever the number s
  of big bottom gates (fan-in > θ, s <= W/(θ+1)) satisfies (2s+1)(s+1) <= p. dep_indQ proves TrQ for every depth. With
  q of size n^δ this allows n^{δ/2} big gates per layer at polynomial cost.
    TrQ (definition); trQ_mono, dep2_baseQ, dep_indQ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepInd
import lib.acc.AccDepBlkQ
namespace LibAccDepIndQ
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
open LibAccBlkZsQPart (Mz)
open LibAccDepBlkQ (blk_existQ)

/-- the trade-off statement with polynomial loss, by recursion on the layers. -/
def TrQ (c p : Nat) : List Lay → Nat → Nat → Nat → Prop
  | [], _, n, W => ∀ J, c * 2 ^ J ≤ n → 2 * n * J ≤ c * W + n
  | (R, w, _) :: L, r, n, W => ∀ θ D, 2 * (θ * W) ≤ (D + 1) * n → ∃ s, (θ + 1) * s ≤ W ∧
      ((2 * s + 1) * (s + 1) ≤ p → ∃ K0, n ≤ 2 * ((D + 1) * ((K0 + 1) * Mz p s)) ∧
        (0 < K0 → TrQ c p L r K0 (gsum (fun i => cX (Nm (w i)) R) (rb L r))))

theorem trQ_mono (c p : Nat) : ∀ (L : List Lay) (r n W W' : Nat), W ≤ W' → TrQ c p L r n W → TrQ c p L r n W'
  | [], _, _, _, _, hle, h => fun J hJ => Nat.le_trans (h J hJ) (Nat.add_le_add_right (Nat.mul_le_mul_left c hle) _)
  | (_, _, _) :: _, _, _, _, _, hle, h => fun θ D hW =>
    match h θ D (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left θ hle)) hW) with
    | ⟨s, h1, h2⟩ => ⟨s, Nat.le_trans h1 hle, h2⟩

theorem dep2_baseQ (p : Nat) (h6 : md (p + 1) 6 ≠ 0) (n r : Nat) (ab hb : Nat → Nat → Nat) (T : Nat → Bool)
    (hc : ∀ x, outT T r [] (fun t => bv n ab hb t x) = Nat.beq (md (p + 1) (sw (fun _ => 1) x n)) 0) :
    TrQ (8 * (12 + 2 * p)) p [] r n (gsum (fun t => cX (Ns ab t) n) r) :=
  LibAccDepInd.dep2_base p h6 1 n r ab hb T hc

/-- **The trade-off for every depth, loss p (2s+1)(s+1).** -/
theorem dep_indQ (p : Nat) (hp : LibZp.Prime1 p) (h6 : md (p + 1) 6 ≠ 0) (r : Nat) (T : Nat → Bool) :
    ∀ (L : List Lay) (n : Nat) (ab hb : Nat → Nat → Nat),
      (∀ x, outT T r L (fun t => bv n ab hb t x) = Nat.beq (md (p + 1) (sw (fun _ => 1) x n)) 0) →
      TrQ (8 * (12 + 2 * p)) p L r n (gsum (fun t => cX (Ns ab t) n) (rb L r))
  | [], n, ab, hb, hc => dep2_baseQ p h6 n r ab hb T hc
  | (R, w, h) :: L, n, ab, hb, hc => fun θ D hW =>
    ⟨cntS (Bth ab n θ) R, LibAccDep3Fan.big_cnt ab n θ R, fun hB =>
      match blk_existQ p hp n R r D θ ab hb ((R, w, h) :: L) T hB hW hc with
      | ⟨_, n', ab', K0, bl, kt, hc', hn, hb4⟩ =>
        ⟨K0, hn, fun hpos =>
          match hb4 hpos with
          | ⟨hK, hkt, h0, h1⟩ =>
            trQ_mono _ p L r K0 _ _ (zw_le n' R (rb L r) K0 ab' hb w bl kt hkt)
              (dep_indQ p hp h6 r T L K0 (WzA n' R ab' hb w bl kt) (hbZ R hb w h)
                (red_gen p n' R r K0 ab' hb w h L T bl kt hc' hK hkt h0 h1))⟩⟩

end LibAccDepIndQ

#print axioms LibAccDepIndQ.trQ_mono
#print axioms LibAccDepIndQ.dep2_baseQ
#print axioms LibAccDepIndQ.dep_indQ
