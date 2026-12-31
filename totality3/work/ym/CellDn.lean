/-
  ym/CellDn — T45, CL1-b3 (Band0, region of BandP, step 47m-15dn): **the lower bound of a cell of the doubled box**, the hypothesis hL of ym/CellDat for the lattice.
  The cell has a base in the torus as its centre.  At a configuration near the base the grid sum of the weight is at least a constant times the Gaussian sum of the base with
  the shifts of the configuration (ym/BoxLow), and the grid covers the support for these shifts (ym/ShiftSz); at the others the function of the cell is small (ym/BasePlain).
    frm     the form of the box lies between μ |x|² and (Kc + μ) |x|²
    dn      **if the Gaussian sum W of the base satisfies m ≤ A W for every shift which the grid covers, then E(K) m ≤ A C (grid sum at y) or 2^(k₂) g(y) ≤ 1**
  The numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BasePlain
import ym.ShiftSz
import ym.BoxLow

namespace CellDn

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open AxOne hiding ex
open FreeLnk
open GridBox hiding mv
open SliceGp (Un Cf cfG)
open SU2Char (cN)
open LinkIntegral (pwR)
open PivAdd (PD)
open PivFun (Is su fe)
open CellDbl (pvs)
open PivGau (Vn JJ jj_mo)
open PivGrid (J1 Wi)
open ExpGain (ex ex_nn)
open TreeExp (T4 cp)
open ActLow (as Fa lam)
open ExpWei (xv)
open BoxLow (nP q4)
open BoxTurn (gp Ad)
open TorCurl (n2 pm)
open GridCfg (yc tv fw pts)
open BasePlain (y0 bs)
open BmpMean (gf)
open PivRan (Kc)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- **the size of the form** -/
theorem frm (w0 w1 w2 w3 : Q × Q) (h0 : PowTree.C1 w0) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) (μ : Q) (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (FF S w0 w1 w2 w3 μ)) (x : PivAdd.Vc (T.b + S.b)) :
    ratO.le (ratR.mul μ (PivMove.nr (T.b + S.b) x)) (PivAdd.S (T.b + S.b) E x) ∧ ratO.le (PivAdd.S (T.b + S.b) E x) (ratR.mul (ratR.add Kc μ) (PivMove.nr (T.b + S.b) x)) := by
  refine ⟨?_, ?_⟩
  · rw [← PivFun.sur _ x, hE.2, PivFun.nr_tv, GridBox.mass]
    refine of_cert ratR ratO _ _ _ (PivRan.f0_nn S w0 w1 w2 w3 (fe _ x)) ?_
    generalize F0 S w0 w1 w2 w3 (fe _ x) = y1
    generalize su (T.b + S.b) (fun i => ratR.mul (fe _ x i) (fe _ x i)) = y2
    lib_ring
  · rw [← PivFun.sur _ x, hE.2, PivFun.nr_tv, GridBox.mass]
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (PivRan.f0_t S w0 w1 w2 w3 h0 h1 h2 h3 (fe _ x))) ?_
    generalize F0 S w0 w1 w2 w3 (fe _ x) = y1
    generalize su (T.b + S.b) (fun i => ratR.mul (fe _ x i) (fe _ x i)) = y2
    generalize Kc = k'
    lib_ring

variable (v0 v1 v2 v3 : Q × Q)

/-- **the lower bound of the cell** -/
theorem dn (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)
    (c0 : PowTree.C1 (pm ratR v0 v0)) (c1 : PowTree.C1 (pm ratR v1 v1)) (c2 : PowTree.C1 (pm ratR v2 v2)) (c3 : PowTree.C1 (pm ratR v3 v3))
    (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h e : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (R : T4 B ε (N + 1)) (G : Nat)
    (μ : Q) (μ0 : ratO.le ratR.zero μ) (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ))
    (s : Q) (s0 : ratO.le ratR.zero s) (t X : Q) (t0 : ratO.le ratR.zero t) (X0 : ratO.le ratR.zero X) (hX : ∀ a : Q, ratO.le (ratR.mul (ratR.mul io μ) a) (cN ratR (T.b + S.b)) → ratO.le a X)
    (ht : ratO.le (ratR.add (ratR.add X X) (ratR.add (ratR.mul s s) (ratR.mul s s))) (ratR.mul t t))
    (K K' : Q) (K0 : ratO.le ratR.zero K) (hK : ratO.le (ratR.mul (cN ratR (M + 1)) (cN ratR (T.b + S.b))) K) (hKB : ratO.le K B) (hr : ratO.le (ratR.add K (ratR.mul (lam io M) (ratR.mul (nP i j) (BoxNear.ee ratR t s)))) K')
    (ha : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K')
    (d Y : Q) (d0 : ratO.le ratR.zero d) (hd : ∀ v : Q, ratO.le (ratR.mul io (ratR.mul μ v)) (cN ratR (T.b + S.b)) → ratO.le v (ratR.mul d d))
    (g1 : ratO.le e (ratR.neg (ratR.add Y (ratR.add s d)))) (g2 : ratO.le (ratR.add Y (ratR.add s d)) (ratR.add e (ratR.mul (cN ratR G) h)))
    (m A : Q) (A0 : ratO.le ratR.zero A)
    (Hg : ∀ a2 : (n : Nat) → Vn Nat n → Q, (∀ k, k < T.b + S.b → ∀ r : Vn Nat k, Wi io M h e (pvs (T.b + S.b) E) a2 k r = ratR.zero ∨
        (ratO.le (ratR.add (a2 k r) e) (ratR.neg Y) ∧ ratO.le Y (ratR.add (ratR.add (a2 k r) e) (ratR.mul (cN ratR G) h)))) →
      ratO.le m (ratR.mul A (JJ (J1 G) (T.b + S.b) (Wi io M h e (pvs (T.b + S.b) E) a2 (T.b + S.b)))))
    (k1 k2 : Nat) (u : Q) (u0 : ratO.le ratR.zero u) (hk : ratO.le ratR.one (ratR.mul (cN ratR k1) u)) (hs : ratO.le (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.mul s s)) (y : Cf ratR S.b) :
    ratO.le (ratR.mul (ex (N + 1) K) m) (ratR.mul A (ratR.mul (ratR.mul (cp ε ((T.b + S.b) * (M + 1) + 1)) ratR.one)
        (GridAve.Sg (fun (z : Vn Nat (T.b + S.b)) y => (cfG ratR S.b).mu (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z))) y) (fw S (N + 1) (lam io M) K') (pts G (T.b + S.b)) y))) ∨
      ratO.le (ratR.mul (pwR ratR (ratR.add ratR.one ratR.one) k2) (gf (k1 * k2) S.b (bs v0 v1 v2 v3 h0 h1 h2 h3 S) y)) ratR.one := by
  cases BasePlain.split S.b k1 k2 (bs v0 v1 v2 v3 h0 h1 h2 h3 S) y u u0 hk with
  | inr f => exact Or.inr f
  | inl n =>
    refine Or.inl ?_
    have hn := BasePlain.sees v0 v1 v2 v3 h0 h1 h2 h3 S y u s s0 hs n
    have a := BoxLow.low S v0 v1 v2 v3 h0 h1 h2 h3 io i0 M h e B ε hB hε (N + 1) R G μ μ0 E hE (y0 v0 v1 v2 v3 (yc S y)) (BasePlain.one_p v0 v1 v2 v3 T (yc S y) (GridCfg.yc_t S y))
      (BasePlain.y0_u v0 v1 v2 v3 h0 h1 h2 h3 (yc S y) (GridCfg.yc_u S y)) s s0 hn t X t0 X0 hX ht K K' hK hKB hr ha
    have cv := ShiftSz.cover io i0 M h e (sh S v0 v1 v2 v3 (y0 v0 v1 v2 v3 (yc S y))) μ μ0 (T.b + S.b) E hE.1 (fun x => (frm S _ _ _ _ c0 c1 c2 c3 μ E hE x).1)
      s d Y s0 d0 (BoxLow.sh_n S v0 v1 v2 v3 h0 h1 h2 h3 (y0 v0 v1 v2 v3 (yc S y)) s hn) hd G g1 g2
    have b := Hg _ cv
    have q : ratO.le (JJ (J1 G) (T.b + S.b) (Fa io M h e (N + 1) (BoxLow.Ac S v0 v1 v2 v3 (y0 v0 v1 v2 v3 (yc S y))) K' (T.b + S.b))) (JJ (J1 G) (T.b + S.b) (Fa io M h e (N + 1) (fun x => Ad i j (gp S x (yc S y))) K' (T.b + S.b))) :=
      jj_mo (J1 G) (PivGrid.mo G) (T.b + S.b) _ _ (fun z => R2aAbs.leq ratR ratO _ _ (by
        show ex (N + 1) (ratR.add K' (ratR.neg (ratR.mul (lam io M) (BoxLow.Ac S v0 v1 v2 v3 (y0 v0 v1 v2 v3 (yc S y)) (fe (T.b + S.b) (xv h e (T.b + S.b) z)))))) = ex (N + 1) (ratR.add K' (ratR.neg (ratR.mul (lam io M) (Ad i j (gp S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) (yc S y))))))
        rw [BasePlain.plain v0 v1 v2 v3 h0 h1 h2 h3 S]))
    rw [GridCfg.grid]
    have C0 : ratO.le ratR.zero (ratR.mul (cp ε ((T.b + S.b) * (M + 1) + 1)) ratR.one) := ratO.mul_nonneg _ _ (TreeExp.cp_nn ε hε _) RootLow.o1
    have e0 := ex_nn (N + 1) K K0
    generalize JJ (J1 G) (T.b + S.b) (Fa io M h e (N + 1) (BoxLow.Ac S v0 v1 v2 v3 (y0 v0 v1 v2 v3 (yc S y))) K' (T.b + S.b)) = z1 at a q
    generalize JJ (J1 G) (T.b + S.b) (Fa io M h e (N + 1) (fun x => Ad i j (gp S x (yc S y))) K' (T.b + S.b)) = z2 at q ⊢
    generalize JJ (J1 G) (T.b + S.b) (Wi io M h e (pvs (T.b + S.b) E) (as h e (sh S v0 v1 v2 v3 (y0 v0 v1 v2 v3 (yc S y))) (T.b + S.b) E) (T.b + S.b)) = z3 at a b
    generalize ratR.mul (cp ε ((T.b + S.b) * (M + 1) + 1)) ratR.one = C at a C0 ⊢
    generalize ex (N + 1) K = x at a e0 ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ b)) (ratO.mul_nonneg _ _ A0 (to_sub ratR ratO _ _ a))) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ A0 C0) (to_sub ratR ratO _ _ q))) ?_
    lib_ring
end

end CellDn
#print axioms CellDn.frm
#print axioms CellDn.dn
