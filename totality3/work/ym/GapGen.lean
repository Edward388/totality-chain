/-
  ym/GapGen — T45C-g1 step 25: strong-coupling clustering for every gauge group of T45C.  For every Haar integral h
  of a gauge group G (stmt/clay/GaugeGrp.HaarOK) and every box of L links, the polynomial model (ym/HaarGenE.haarGen:
  codes = polynomials in the link coordinates, I = product Haar integral, certificates = sums of squares modulo the
  ideal of G) with its duplicated system (ym/DupGenM.dupGen) satisfies the clustering bound of ym/GapHE.gap_HE.
    HG        the polynomial model of (G, h) on L links
    gap_gen   −B Z₁² ≤ 2 (Z_{U_pU_q} Z₁ − Z_{U_p} Z_{U_q}) ≤ B Z₁²  for polynomial plaquette weights with certified bounds
  Lean 4 core only, no axioms.
-/
import ym.GapHE
import ym.DupGenM

namespace GapGen

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarE HaarPolyE ProdSOSE AreaE DupHE DupAlgHE GapG GapHE
  LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing

/-- the polynomial model of (G, h) on a box of L links -/
abbrev HG (G : GG) (h : MP → Q) (hh : HaarOK G h) (L : Nat) : HaarE.HaarE ratR ratO (Nat → Q) L :=
  HaarGenE.haarGen G h hh L

/-- **strong-coupling clustering for every gauge group** (ym/GapHE.gap_HE for the polynomial model of (G, h)) -/
theorem gap_gen (G : GG) (h : MP → Q) (hh : HaarOK G h) (L : Nat) (h1 : ratO.le ratR.zero ratR.one) (h10 : ratR.one ≠ ratR.zero) (P : List (List Nat))
    (hP : ∀ i, i < P.length → (nthL P i).length = L)
    (p q : List Nat) (hpL : p.length = L) (hqL : q.length = L) (hpq : disjN p q)
    (f : Nat → (HG G h hh L).A) (Up Uq : (HG G h hh L).A) (c0 m κ ε K1 u x y : Q) (Dg Rr : Nat)
    (hfd : ∀ i, depOn (spP L P i) ((HG G h hh L).ev (f i))) (hUp : depOn (p.map nzb) ((HG G h hh L).ev Up))
    (hUq : depOn (q.map nzb) ((HG G h hh L).ev Uq))
    (hc0 : ratO.le ratR.zero c0) (hc1 : ratO.le c0 ratR.one) (hm : ratO.le ratR.zero m) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hw : ∀ i, (HG G h hh L).Cert ((HG G h hh L).add ((HG G h hh L).add ((HG G h hh L).const c0) (f i)) ((HG G h hh L).neg ((HG G h hh L).const m))))
    (he : ratO.le ratR.zero ε) (hf1 : ∀ i, (HG G h hh L).Cert ((HG G h hh L).add ((HG G h hh L).const ε) ((HG G h hh L).neg (f i))))
    (hf2 : ∀ i, (HG G h hh L).Cert ((HG G h hh L).add ((HG G h hh L).const ε) (f i)))
    (hK1 : ratO.le ratR.zero K1)
    (hUp1 : (HG G h hh L).Cert ((HG G h hh L).add ((HG G h hh L).const K1) ((HG G h hh L).neg Up))) (hUp2 : (HG G h hh L).Cert ((HG G h hh L).add ((HG G h hh L).const K1) Up))
    (hUq1 : (HG G h hh L).Cert ((HG G h hh L).add ((HG G h hh L).const K1) ((HG G h hh L).neg Uq))) (hUq2 : (HG G h hh L).Cert ((HG G h hh L).add ((HG G h hh L).const K1) Uq))
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hdeg : ∀ r, memL r P → cnt (P.map (fun q' => touch q' r)) ≤ Dg)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add ε ε) (ratR.mul ε ε)) (pwR ratR (ratR.mul κ κ) (Dg + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (pwR ratR (ratR.add ratR.one y) Dg)) y)
    (hfar : ∀ i, i < P.length → nthB (ball (fun r => touch r p) P Rr) i = true → touch (nthL P i) q = false)
    (M : List Bool) (hM : M.length = P.length) :
    let w : Nat → (HG G h hh L).A := wC ratR ratO (HG G h hh L) f c0
    let Dd := ratR.add (ratR.mul (ZxE ratR ratO (HG G h hh L) w M ((HG G h hh L).mul Up Uq)) (ZxE ratR ratO (HG G h hh L) w M ((HG G h hh L).const ratR.one)))
      (ratR.neg (ratR.mul (ZxE ratR ratO (HG G h hh L) w M Up) (ZxE ratR ratO (HG G h hh L) w M Uq)))
    let s := cnt (P.map (fun r => touch r (zadd p q)))
    let B := ratR.mul (ratR.mul (ratR.mul (ratR.add K1 K1) (ratR.add K1 K1)) (pwR ratR (ratR.mul κ κ) s))
      (ratR.mul (pwR ratR (ratR.add ratR.one y) s) (pwR ratR u Rr))
    ratO.le (ratR.neg (ratR.mul B (ratR.mul (ZxE ratR ratO (HG G h hh L) w M ((HG G h hh L).const ratR.one)) (ZxE ratR ratO (HG G h hh L) w M ((HG G h hh L).const ratR.one))))) (ratR.add Dd Dd) ∧
      ratO.le (ratR.add Dd Dd) (ratR.mul B (ratR.mul (ZxE ratR ratO (HG G h hh L) w M ((HG G h hh L).const ratR.one)) (ZxE ratR ratO (HG G h hh L) w M ((HG G h hh L).const ratR.one)))) :=

  gap_HE ratR ratO (HG G h hh L) (DupGenM.dupGen G h hh L) h1 h10 P hP p q hpL hqL hpq f Up Uq c0 m κ ε K1 u x y Dg Rr
    hfd hUp hUq hc0 hc1 hm hm1 hκ1 hκm hw he hf1 hf2 hK1 hUp1 hUp2 hUq1 hUq2 hu0 hu1 hx hy hdeg hsmall hxy hfar M hM

end GapGen

#print axioms GapGen.gap_gen
