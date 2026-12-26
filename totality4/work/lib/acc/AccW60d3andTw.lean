/-
  lib/acc/AccW60d3andTw.lean — T46 shared library, P vs NP cell 5' (round 1046, W60d3 for AND).
  Complementing the inputs of a depth-3 MOD_6 circuit changes only the bottom layer: weights 5 ab and output maps
  shifted by the constant sum (bv_neg), with no more nonzero bottom weights (AccDep2AndW.ns_le). So
  AccW60d3orTw.w60d3or_tw gives: a depth-3 MOD_6 circuit computing AND_n on n >= 2 tw_L(2L) inputs has more than
  L n bottom wires or more than L n middle wires (w60d3and_tw), i.e. n log* n / c wires.
    bv_neg, w60d3and_tw
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDep2AndW
import lib.acc.AccW60d3orTw
namespace LibAccW60d3andTw
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashAvg (cX gsum_le)
open LibAccMod2Affine (sw)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up outT up_congr)
open LibAccDep3Fail (dg)
open LibAccDep2AndW (allT all_neg gate_neg ns_le)
open LibAccW60d3orTw (tw)

theorem bv_neg (n : Nat) (ab hb : Nat → Nat → Nat) (t : Nat) (y : Nat → Bool) :
    bv n ab hb t (fun j => !y j) =
      bv n (fun i j => 5 * ab i j) (fun i v => hb i (md 6 (sw (ab i) (fun _ => true) n + v))) t y := by
  show hb t (md 6 (sw (ab t) (fun j => !y j) n)) = hb t (md 6 (sw (ab t) (fun _ => true) n + md 6 (sw (fun j => 5 * ab t j) y n)))
  rw [gate_neg]

/-- **n log* n wires for AND at depth 3.** A depth-3 MOD_6 circuit computing AND_n on n = m + 1 >= 2 tw_L(2L)
    inputs has more than L n bottom wires or more than L n middle wires. -/
theorem w60d3and_tw (m R r L : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool) (hL : 0 < L)
    (hn : 2 * tw L (2 * L) ≤ m + 1)
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv (m + 1) ab hb t x) = allT x (m + 1))
    (hWb : gsum (fun t => dg (m + 1) ab t) R ≤ L * (m + 1))
    (hWm : gsum (fun i => cX (Ns w i) R) r ≤ L * (m + 1)) : False := by
  refine LibAccW60d3orTw.w60d3or_tw m R r L (fun i j => 5 * ab i j)
    (fun i v => hb i (md 6 (sw (ab i) (fun _ => true) (m + 1) + v))) w h (fun v => !T v) hL hn (fun y => ?_)
    (Nat.le_trans (gsum_le _ _ R (fun t _ => ns_le ab t (m + 1))) hWb) hWm
  have q := hc (fun j => !y j)
  rw [all_neg] at q
  show (!T (md 6 (gsum (up [(R, w, h)] (fun t => bv (m + 1) (fun i j => 5 * ab i j)
    (fun i v => hb i (md 6 (sw (ab i) (fun _ => true) (m + 1) + v))) t y)) r))) = LibAccDavCover.anyT y (m + 1)
  have e : gsum (up [(R, w, h)] (fun t => bv (m + 1) (fun i j => 5 * ab i j)
      (fun i v => hb i (md 6 (sw (ab i) (fun _ => true) (m + 1) + v))) t y)) r =
      gsum (up [(R, w, h)] (fun t => bv (m + 1) ab hb t (fun j => !y j))) r :=
    gsum_congr _ _ r (fun i _ => up_congr _ _ _ (fun t => (bv_neg (m + 1) ab hb t y).symm) i)
  rw [e]
  show (!(outT T r [(R, w, h)] (fun t => bv (m + 1) ab hb t (fun j => !y j)))) = _
  rw [q]
  cases LibAccDavCover.anyT y (m + 1) <;> rfl

end LibAccW60d3andTw

#print axioms LibAccW60d3andTw.bv_neg
#print axioms LibAccW60d3andTw.w60d3and_tw
