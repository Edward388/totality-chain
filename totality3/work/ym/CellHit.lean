/-
  ym/CellHit — T45, CL1-b3 (Band0, region of BandP, step 47m-15dh): **the function of a cell at the configurations with the number of the centre**.
    fr        the free link with the number v + m of the configuration y is the m-th entry of y
    half2     1 − u ≤ (1 + w)/2 from 2 − 2 w ≤ 4 u
    hit       **if two configurations are within W ≤ 4 u at every link and 2 L k u ≤ 1 then 1 ≤ 2 g_a(y)**, L the number of the free links
    dbl       a bound J + r of the grid sum at y is a bound (2 J) g_a(y) + r
  The nearness is ym/SmallPt (close); the numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SmallPt
import ym.BmpMean

namespace CellHit

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open AxOne hiding ex
open GaugeNear (di)
open SliceGp (Cf cfG vl vl_un)
open SU2Char (cN)
open GridCfg (yc nu ty ty_2 d4_l)
open BmpMean (gf zi zf half0 hf0)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- **the free links** -/
theorem fr (y : Cf ratR S.b) (m : Nat) (hm : m < S.b) : S.t1 (T.v + m) < 4 ∧ yc S y (S.t1 (T.v + m), T.κ (S.t2 (T.v + m))) = vl ratR S.b y m := by
  obtain ⟨a1, a2, a3⟩ := S.hb.inv (T.v + m) (Nat.add_lt_add_left hm T.v)
  refine ⟨a1, ?_⟩
  have e : nu S (S.t1 (T.v + m), T.κ (S.t2 (T.v + m))) = T.v + m := by
    show S.σ ((1 + T.v) * S.t1 (T.v + m) + T.κ' (T.κ (S.t2 (T.v + m)))) = T.v + m
    rw [(N1 T).2.2.1 _ a2]
    exact a3
  refine Eq.trans (d4_l _ _ a1) ?_
  show ty (fun m => vl ratR S.b y m) T.v (nu S (S.t1 (T.v + m), T.κ (S.t2 (T.v + m)))) = _
  rw [e, ty_2]

theorem half2 (x w u D : Q) (hx : ratR.add x x = ratR.one) (hD : ratR.add D (ratR.add w w) = ratR.add ratR.one ratR.one) (h : ratO.le D (ratR.add (ratR.add u u) (ratR.add u u))) :
    ratO.le (ratR.add ratR.one (ratR.neg u)) (ratR.mul x (ratR.add ratR.one w)) := by
  have x0 := half0 x hx
  have eD : D = ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.add w w)) := by
    rw [← hD]
    lib_ring
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ x0 x0) (to_sub ratR ratO _ _ h)) ?_
  rw [eD]
  have e1 : ratR.add (ratR.mul x (ratR.add ratR.one w)) (ratR.neg (ratR.add ratR.one (ratR.neg u))) =
      ratR.add (ratR.add (ratR.add x x) (ratR.neg ratR.one)) (ratR.add u (ratR.add (ratR.neg x) (ratR.mul x w))) := by lib_ring
  have e2 : ratR.mul (ratR.mul x x) (ratR.add (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.neg (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.add w w))))) =
      ratR.add (ratR.mul (ratR.mul (ratR.add x x) (ratR.add x x)) u) (ratR.add (ratR.neg (ratR.mul x (ratR.add x x))) (ratR.mul (ratR.mul x (ratR.add x x)) w)) := by lib_ring
  rw [e1, e2, hx]
  lib_ring

theorem di_w (y a : H4 Q) (hy : TwistGap.qn ratR y = ratR.one) (ha : TwistGap.qn ratR a = ratR.one) :
    ratR.add (TwistGap.qn ratR (di ratR y a)) (ratR.add (TwistGap.qm ratR (TwistGap.qc ratR a) y).w (TwistGap.qm ratR (TwistGap.qc ratR a) y).w) = ratR.add ratR.one ratR.one := by
  refine Eq.trans (b := ratR.add (TwistGap.qn ratR y) (TwistGap.qn ratR a)) ?_ (by rw [hy, ha])
  cases y with | mk y0 y =>
  cases y
  cases a with | mk a0 a =>
  cases a
  dsimp only [di, qa, qg, TwistGap.qm, TwistGap.qc, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng, TwistGap.sc, TwistGap.cr]
  lib_ring

/-- **the function of the cell is at least 1/2** -/
theorem hit (k : Nat) (u : Q) (u0 : ratO.le ratR.zero u) (u1 : ratO.le u ratR.one) (a y : Cf ratR S.b) (W : Q) (hW : ratO.le W (ratR.add (ratR.add u u) (ratR.add u u)))
    (h : ∀ d z, d < 4 → ratO.le (TwistGap.qn ratR (di ratR (yc S y (d, z)) (yc S a (d, z)))) W)
    (hu : ratO.le (ratR.add (ratR.mul (cN ratR S.b) (ratR.mul (cN ratR k) u)) (ratR.mul (cN ratR S.b) (ratR.mul (cN ratR k) u))) ratR.one) :
    ratO.le ratR.one (ratR.add (gf k S.b a y) (gf k S.b a y)) := by
  have n := BmpMean.near k S.b a y u u1 (fun m => by
    have w := di_w (vl ratR S.b y m) (vl ratR S.b a m) (vl_un ratR _ y m) (vl_un ratR _ a m)
    refine half2 _ _ u _ LinkMass.hh1 w ?_
    cases Nat.lt_or_ge m S.b with
    | inl hm =>
      have f := fr S y m hm
      rw [← f.2, ← (fr S a m hm).2]
      exact ratO.le_trans _ _ _ (h _ _ f.1) hW
    | inr hm =>
      rw [ChartQuad.vl_ge S.b y m hm, ChartQuad.vl_ge S.b a m hm]
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ u0 u0) (nn_add ratR ratO _ _ u0 u0))
      dsimp only [qo, di, qa, qg, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
      lib_ring)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ n) (to_sub ratR ratO _ _ n)) (to_sub ratR ratO _ _ hu)) ?_
  generalize ratR.mul (cN ratR S.b) (ratR.mul (cN ratR k) u) = x
  generalize gf k S.b a y = g
  lib_ring
end

theorem dbl (A J g r : Q) (J0 : ratO.le ratR.zero J) (h : ratO.le A (ratR.add J r)) (hg : ratO.le ratR.one (ratR.add g g)) : ratO.le A (ratR.add (ratR.mul (ratR.add J J) g) r) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (ratO.mul_nonneg _ _ J0 (to_sub ratR ratO _ _ hg))) ?_
  lib_ring

end CellHit
#print axioms CellHit.fr
#print axioms CellHit.half2
#print axioms CellHit.di_w
#print axioms CellHit.hit
#print axioms CellHit.dbl
