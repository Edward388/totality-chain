/-
  ym/ChartFree — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 14): ym/ChartGrid with the comparison
  of ym/CmpEx put in.
    half2     a number l ≥ 0 with l + l = 1
    ch_free   **for every κ ≥ 1 + ω, ω > 0, and every small set 0 < η with 8 η ≤ i(ω), the exact sums over the 2 m small coordinates of the
              slice kernel are replaced by a finite grid near 0, with the factor 3 κ^(2 m)**
  No comparison is assumed any more.  The factor enters the loss with its power in the time and 2 m grows with the box, so this alone gives no
  bound which is uniform in the box.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CmpEx

namespace ChartFree

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open GridCmp GridBump BumpIn GridCount BumpPick GridBe GridCnt GridPt GridCon GridIv LinkNr
open YMChain (Pos)
open CubeMono (I)
open LargeCut (ws)
open SliceGp (Un unG Cf)
open PolyInv (Ri Li)
open LinkInv (Pd wn ln)
open NaProd (wB lB fB)
open PushProd (ww px)
open PowMod GridUn
open MixGrid (Dx)
open KerChart (emb Kc)
open KerCont (K0)
open SliceTree (Pb)

open ChartGrid (Cmp ch_un)

/-- the factor 3 κ^n -/
def sg3 (κ : Q) (n : Nat) : Q := ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (MeasLoss.sp κ n)

theorem half2 : ∃ l : Q, ratO.le ratR.zero l ∧ ratR.add l l = ratR.one := by
  obtain ⟨h, hp, _, e⟩ := ChartGrid.half_ex
  exact ⟨h, hp.1, e⟩

/-- **the slice and the grid, without a hypothesis about the comparison** -/
theorem ch_free (κ ω : Q) (w0 : Pos ratR ratO ω) (w1 : ratO.le ω ratR.one) (hκ : ratO.le (ratR.add ratR.one ω) κ) :
    ∃ i, Pos ratR ratO i ∧ ∀ (q m v : Nat) (hV : (BoxKer.cu (q + 1)).1 * (BoxKer.cu (q + 1)).2.1 * (BoxKer.cu (q + 1)).2.2 = m + 1) (s t : Nat → Nat) (T0 : GaugeFix.Tree v m s t)
      (a b : Q) (L : List Nat) (N : Nat) (hP : ∀ p, p ∈ Pb (BoxKer.cu (q + 1)) m → GaugeAct.Cl (m + m + 3 + m) s t p)
      (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero)
      (r : Q) (r0 : ratO.le ratR.zero r) (d : Nat) (hr : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b r))
      (η : Q) (η0 : ratO.le ratR.zero η) (η1 : ratO.le η ratR.one) (hη : ratO.le (ratR.mul (cN ratR (FibFlat.Nf q * FibFlat.Nf q)) r) (ratR.mul η η))
      (ρ : Q) (ρ0 : Pos ratR ratO ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR (Pb (BoxKer.cu (q + 1)) m).length) (cN ratR (Pb (BoxKer.cu (q + 1)) m).length))) ratR.one)
      (e1 e2 : Q) (e10 : ratO.le ratR.zero e1) (e12 : Pos ratR ratO (ratR.add e2 (ratR.neg e1))) (hρ2 : ratO.le (ratR.mul ρ e2) ratR.one) (he : ratO.le (ratR.mul b e2) (cN ratR (d + 1)))
      (η' : Q) (k : Nat) (d0 : Pos ratR ratO η')
      (_ : Pos ratR ratO η) (_ : ratO.le (GridBe.D8 η) i),
      ∃ M M' : Nat, ratO.le (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e1))) M))) (M' + 1)) η' ∧
      ∃ (E0 ag : Nat) (hg : Q), ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), E0 ≤ E → (∀ u, ratO.le ratR.zero (w1 u)) → GaussSum.sm ratR w1 l1 = ratR.one →
        (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) → ChiExp.Exa w1 l1 E →
        ∃ bg cg, ratO.le ratR.zero bg ∧ ratO.le ratR.zero cg ∧
          MeasLoss.Un (ws ratR (ChartSum.uw w1 m) (fun z => PolySg.gq (m + m + 3 + m) (Pb (BoxKer.cu (q + 1)) m) ρ M (M' + 1) (emb q m z))) (ChartSum.ul l1 m)
            (Kc q m v s t a b L (Pb (BoxKer.cu (q + 1)) m) N w1 l1)
            (UnNa.wc (fun z => PolySg.gq (m + m + 3 + m) (Pb (BoxKer.cu (q + 1)) m) ρ M (M' + 1) (emb q m z)) (ww ratR (wn w1 3) (wB (fun _ => bg) (m + m))) (fun z => (z.1, fB (gu η hg) (m + m) z.2)) cg)
            (px (lB (t3 (ag * 8)) (m + m)) (ln l1 3)) (fun z => (z.1, fB (gu η hg) (m + m) z.2)) (sg3 κ (m + m)) k := by
  obtain ⟨l, l0, hl⟩ := half2
  obtain ⟨i, i0, C⟩ := CmpEx.cmp κ ω l w0 w1 hκ hl l0
  refine ⟨i, i0, fun q m v hV s t T0 a b L N hP a0 b0 bn r r0 d hr η _ η1 hη ρ ρ0 hρ e1 e2 e10 e12 hρ2 he η' k d0 e0 hi => ?_⟩
  obtain ⟨vp, v1, _, _⟩ := KerCont.ker (m + m + 3 + m) a b L (Pb (BoxKer.cu (q + 1)) m) a0 b0 N ρ 0 0
  have k0 : ratO.le ratR.zero κ := ratO.le_trans _ _ _ (nn_add ratR ratO _ _ one_nn w0.1) hκ
  exact ch_un q m v hV s t T0 a b L N hP a0 b0 bn r r0 d hr η e0.1 η1 hη ρ ρ0 hρ e1 e2 e10 e12 hρ2 he κ l _ η' k k0 hl l0 d0 (C η e0 hi _ (m + m) k vp v1)

end ChartFree
#print axioms ChartFree.half2
#print axioms ChartFree.ch_free
