/-
  lib/acc/AccW60ddAnd.lean — T46 shared library, P vs NP cell 5' (round 1068, wall W60 at any depth for AND).
  Complementing the inputs of a MOD_6 circuit of any depth changes only the bottom layer (AccW60d3andTw.bv_neg) and
  not its wire count (AccDep2AndW.ns_le), so AccW60dd.w60dd gives the same bound for AND_n: with at most Lc n wires
  in every layer, n < 160 2^(54 Lc (1 + V) + 1) (w60dd_and).
    w60dd_and
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW60dd
import lib.acc.AccW60d3andTw
namespace LibAccW60ddAnd
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashAvg (cX gsum_le)
open LibAccMod2Affine (sw)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up up_congr)
open LibAccDep2AndW (allT all_neg ns_le)
open LibAccW60d3andTw (bv_neg)
open LibAccThrL (tcL)
open LibAccThrBound (WL Vf)
open LibAccW60dd (Fd w60dd)

/-- **W60dd for AND.** A MOD_6 circuit with bottom layer, d = |Ls| further layers and a top, computing AND on
    n = m + 1 inputs with at most Lc n wires in every layer, needs n < 160 2^(54 Lc (1 + V) + 1) (V as in w60dd):
    complementing the inputs changes only the bottom layer (bv_neg) and not its wire count (ns_le). -/
theorem w60dd_and (m r Lc : Nat) (ab hb : Nat → Nat → Nat) (Ls : List Lay) (T : Nat → Bool) (hL : 0 < Lc)
    (hW0 : gsum (fun t => cX (Ns ab t) (m + 1)) (tcL r Ls) ≤ Lc * (m + 1))
    (hW : WL r (Lc * (m + 1)) Ls)
    (hc : ∀ x, T (md 6 (gsum (up Ls (fun t => bv (m + 1) ab hb t x)) r)) = allT x (m + 1))
    (hn : 160 * 2 ^ (54 * Lc * (1 + Vf (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc) (Ls.length + 1) 1) + 1) ≤ m + 1) :
    False := by
  refine w60dd m r Lc (fun i j => 5 * ab i j) (fun i v => hb i (md 6 (sw (ab i) (fun _ => true) (m + 1) + v))) Ls
    (fun v => !T v) hL (Nat.le_trans (gsum_le _ _ _ (fun t _ => ns_le ab t (m + 1))) hW0) hW (fun y => ?_) hn
  have q := hc (fun j => !y j)
  rw [all_neg] at q
  have e : gsum (up Ls (fun t => bv (m + 1) (fun i j => 5 * ab i j)
      (fun i v => hb i (md 6 (sw (ab i) (fun _ => true) (m + 1) + v))) t y)) r =
      gsum (up Ls (fun t => bv (m + 1) ab hb t (fun j => !y j))) r :=
    gsum_congr _ _ r (fun i _ => up_congr _ _ _ (fun t => (bv_neg (m + 1) ab hb t y).symm) i)
  show (!T (md 6 (gsum (up Ls (fun t => bv (m + 1) (fun i j => 5 * ab i j)
    (fun i v => hb i (md 6 (sw (ab i) (fun _ => true) (m + 1) + v))) t y)) r))) = LibAccDavCover.anyT y (m + 1)
  rw [e, q]
  cases LibAccDavCover.anyT y (m + 1) <;> rfl

end LibAccW60ddAnd

#print axioms LibAccW60ddAnd.w60dd_and
