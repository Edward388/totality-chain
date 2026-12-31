/-
  ym/LatNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15fi): **ym/LatWt.lat with the chosen numbers**.
    lat   the loss of the lattice where every condition on the numbers is an inequality for the natural numbers W, E, t, n, M and the coupling λ:
          W ≥ 2^16, W^60 ≤ E ≤ 2^t, 16 ≤ t ≤ W, the counts are at most W, and W^(-1) ≤ 1 / (λ E^-12) ≤ 1
          the two grids (ym/GridTwo) and the comparison of the two forms (ym/GauAny) are still hypotheses, as facts about h, G, G₂, v, v₂, S₁ and as HG
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatWt
import ym.GridTwo
import ym.NatNum
import ym.ZlNum

namespace LatNum

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open AxOne hiding ex
open FreeLnk
open GridBox hiding mv
open CurlMove (m1)
open PlaqMove (Nb)
open SliceGp (Un Cf unG cfG)
open SU2Char (cN)
open LinkIntegral (pwR)
open PivAdd (PD pd ok)
open PivFun (Is su fe)
open CellDbl (pvs)
open PivGau (Vn JJ)
open PivGrid (J1 Wi)
open ExpGain (ex ex_nn)
open TreeExp (T4 cp)
open ActLow (as lam)
open ActUp (Qa)
open ExpWei (xv)
open BoxLow (nP q4)
open BoxTurn (yt)
open CurvUp (et)
open TorCurl (n2 pm)
open GridCfg (yc tv fw pts de)
open BasePlain (bs)
open BmpMean (gf)
open PivRan (Kc)
open BoxAt (u1)
open BoxHol (Rg)
open BaseAny (c1 c2)
open TorBase (Bd)
open GaussSum (sm)
open CubeMono (I)
open PolyInv (Ri Li)
open LinkInv (Pd wn ln)
open SmallPt (pp kk)
open LibRat (invQ)
open UVRec (of_cert)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm pl pl_nn)
open PeakSum (cn)
open OneRat (cm)
open StpPick (c2e)
open MonNum (m m_mul nn mono)
open GridTwo (lo3)
open LinkMass (ck)

/-- a product with a positive number and an inverse -/
theorem can (l r a c : Q) (h : ratR.mul l r = ratR.one) (r0 : ratO.le ratR.zero r) (k : ratO.le (ratR.mul l a) (ratR.mul l c)) : ratO.le a c := by
  refine of_cert ratR ratO _ _ _ (mn r0 (sb k)) ?_
  refine Eq.trans (b := ratR.mul (ratR.mul l r) (ratR.add c (ratR.neg a))) (by rw [h, ratR.one_mul]) ?_
  lib_ring

theorem kk_e (W E : Nat) : E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) = E ^ 8 * W ^ 22 * W ^ 4 := by
  rw [show E ^ 8 = E ^ 4 * E ^ 4 from WidNum.pwa E 4 4, show W ^ 22 = W ^ 9 * W ^ 13 from WidNum.pwa W 9 13, show W ^ 13 = W ^ 9 * W ^ 4 from WidNum.pwa W 9 4]
  generalize E ^ 4 = a
  generalize W ^ 9 = b
  generalize W ^ 4 = c
  lib_nat

section
variable {i j i' j' : Nat} {T : Trs i j} {T2 : Trs i' j'} (S : Sg T) (S2 : Sg T2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **the loss of the lattice, with the numbers** -/
theorem lat (wq : Un ratR → Q) (lq : List (Un ratR)) (Dq : Nat) (wp : ∀ x, ratO.le ratR.zero (wq x)) (w1 : sm ratR wq lq = ratR.one) (hinv : ∀ f, Pd Dq f → Ri ratR (unG ratR) wq lq f ∧ Li ratR (unG ratR) wq lq f) (hx : ChiExp.Exa wq lq Dq)
    -- the scales
    (W E t n : Nat) (y z : Q) (hy : ratR.mul (cN ratR W) y = ratR.one) (hz : ratR.mul (cN ratR E) (m y z 60 1) = ratR.one)
    (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one) (yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one)
    (hW : 65536 ≤ W) (h1 : W ≤ 2 ^ t) (h2 : E ≤ 2 ^ t) (t1 : 16 ≤ t) (ht : t ≤ W) (hn : n ≤ W) (hb : S.b ≤ n) (b1 : 1 ≤ S.b) (hb2 : S2.b ≤ n)
    -- the coupling
    (io : Q) (i0 : ratO.le ratR.zero io) (R : Q) (R0 : ratO.le ratR.zero R) (hR : ratR.mul io (ratR.mul R R) = ratR.one) (M : Nat) (hM : M + 1 ≤ W ^ 7) (hM2 : 2 * ((W ^ 3 + 2) * (W ^ 3 + 2)) ≤ M + 1)
    (lo : ratO.le ratR.one (ratR.mul (lam io M) (m y z 720 12))) (hl : ratO.le (ratR.mul (lam io M) (m y z 721 12)) ratR.one)
    -- the counts
    (hP : ratO.le (ratR.mul (nP i j) y) ratR.one) (hP2 : ratO.le (ratR.mul (nP i' j') y) ratR.one) (hc : ratO.le (ratR.mul (cN ratR (T.b + S.b)) y) ratR.one) (hc2 : ratO.le (cN ratR (T2.b + S2.b)) (cN ratR W))
    -- the truncated exponential
    (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (n0 : Nat) (P : T4 B ε (n0 + (400 * (t * n) + 1)))
    (K' K2 K2' : Q) (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K') (hS : ratO.le (cN ratR (W ^ 3)) K') (hKB : ratO.le (ratR.add K' (cN ratR 4)) B) (hn0 : ratO.le (ratR.add K' K') (cN ratR (n0 + 1)))
    (hK2 : ratO.le (ratR.mul (cN ratR (M + 1)) (cN ratR (T2.b + S2.b))) K2) (hKB2 : ratO.le K2 B) (hr2 : ratO.le (ratR.add K2 ratR.one) K2') (hq2 : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i' j') q4)) K2')
    -- the classes of the holonomies
    (nt ns : Nat) (qt : HalfOb.Pt i → Nat) (qs : HalfOb.Pt j → Nat) (hqt : Rg i nt qt) (hqs : Rg j ns qs) (L : Nat) (hN : nt + 1 ≤ L) (hNs : ns + 1 ≤ L)
    (hc1 : ratO.le (ratR.mul (c1 T L) (m y z 6 0)) ratR.one) (hc2' : ratO.le (ratR.mul (c2 L) (m y z 6 0)) ratR.one) (hc10 : ratO.le ratR.zero (c1 T L)) (hc20 : ratO.le ratR.zero (c2 L))
    -- the two grids
    (G G2 r : Nat) (hr : r + 2 ≤ E ^ 2 * W ^ 40) (hG : G = 48 * W ^ 2 * (r + 2) + 48 * W ^ 2 * (r + 2) + 48 * W ^ 2 * (r + 2)) (h v v2 S1 : Q)
    (g2 : ratR.add (lo3 v2) (ratR.mul (cN ratR G2) h) = ratR.add (ratR.add v2 v2) v2) (hv : v = ratR.mul (cN ratR 24) (m y z 251 4)) (hv2 : v2 = ratR.mul (cN ratR 24) (m y z 242 4))
    (gX : ∀ x, x < G → ratO.le (ratR.mul (ratR.add (lo3 v) (ratR.mul (cN ratR x) h)) (ratR.add (lo3 v) (ratR.mul (cN ratR x) h))) (ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v))))
    (s1 : ratO.le ratR.one (ratR.mul (ratR.add ratR.one ratR.one) S1)) (s0 : ratO.le ratR.zero S1)
    (glo : ∀ b y : Cf ratR S.b, CellRat.Nb v S b y → ratO.le (pl S1 S.b) (ratR.mul (ratR.add ratR.one ratR.one) (sm ratR (fun z => gf (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13)) S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h (lo3 v) (T.b + S.b) z)))) y)) (pts G (T.b + S.b)))))
    (ghi : ∀ b y : Cf ratR S2.b, ratO.le (sm ratR (fun z => gf (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13)) S2.b b ((cfG ratR S2.b).mu ((cfG ratR S2.b).iv (tv S2 (fe (T2.b + S2.b) (xv h (lo3 v2) (T2.b + S2.b) z)))) y)) (pts G2 (T2.b + S2.b))) (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 S2.b)))
    (hh : ratO.le (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ck wq lq (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13)))))) (ratR.mul (ratR.add ratR.one ratR.one) S1))
    -- the comparison of the two forms
    (m1' A : Q) (A0 : ratO.le ratR.zero A) (m10 : ratO.le ratR.zero m1')
    (HG : ∀ (w0 w1 w2 w3 : Q × Q), PowTree.C1 w0 → PowTree.C1 w1 → PowTree.C1 w2 → PowTree.C1 w3 →
      ∃ (E' : PD (T.b + S.b)) (E2 : PD (T2.b + S2.b)), Is (T.b + S.b) E' (FF S w0 w1 w2 w3 (m y z 223 4)) ∧ Is (T2.b + S2.b) E2 (FF S2 u1 w1 w2 w3 (m y z 228 4)) ∧
      ∀ E : PD (T.b + S.b), ok (T.b + S.b) E → pd (T.b + S.b) E = pd (T.b + S.b) E' → (∀ k, k < T.b + S.b → ratO.le (m y z 223 4) (pvs (T.b + S.b) E k) ∧ ratO.le (pvs (T.b + S.b) E k) (ratR.add Kc (m y z 223 4))) →
      ∀ (a a2 : (n : Nat) → Vn Nat n → Q), (∀ k, k < T2.b + S2.b → ∀ r : Vn Nat k, Wi io M h (lo3 v2) (pvs (T2.b + S2.b) E2) a2 k r = ratR.zero ∨
          (ratO.le (ratR.add (a2 k r) (lo3 v2)) (ratR.neg (m y z 242 4)) ∧ ratO.le (m y z 242 4) (ratR.add (ratR.add (a2 k r) (lo3 v2)) (ratR.mul (cN ratR G2) h)))) →
        ratO.le (ratR.mul m1' (ratR.mul (JJ (J1 G) (T.b + S.b) (Wi io M h (lo3 v) (pvs (T.b + S.b) E) a (T.b + S.b))) (JJ (J1 G) (T.b + S.b) (Wi io M h (lo3 v) (pvs (T.b + S.b) E) a (T.b + S.b)))))
          (ratR.mul A (JJ (J1 G2) (T2.b + S2.b) (Wi io M h (lo3 v2) (pvs (T2.b + S2.b) E2) a2 (T2.b + S2.b)))))
    (D : Q) (D0 : ratO.le ratR.zero D) (hD : ratR.mul D (ratR.mul A (ratR.mul (cp ε ((T2.b + S2.b) * (M + 1) + 1)) ratR.one)) = ratR.one)
    (hkk : E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + de 4 (n0 + (400 * (t * n) + 1) + 1) ≤ Dq) (hkl : E ^ 12 * W ^ 4 * (400 * (t * n)) ≤ Dq) (dln : 2 * ((E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + 2) * (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + 2)) ^ S2.b ≤ 2 ^ (W ^ 4))
    (R1 : Q) (hR1 : ratR.add R1 R1 = pl S1 S.b) :
    ∃ er : Q, ratO.le ratR.zero er ∧ ratO.le er (ratR.add ratR.one ratR.one) ∧
    ratO.le (ratR.mul (ratR.mul (ratR.mul R1 (I ratR (wn wq S.b) (ln lq S.b) (fw S (n0 + (400 * (t * n) + 1)) (lam io M) K'))) (ratR.mul R1 (I ratR (wn wq S.b) (ln lq S.b) (fw S (n0 + (400 * (t * n) + 1)) (lam io M) K')))) (ratR.mul (ratR.mul D (ratR.mul (ex (n0 + (400 * (t * n) + 1)) K2) m1')) (pwR ratR (ck wq lq (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13))) S2.b)))
      (ratR.mul (ratR.mul (ratR.mul (ratR.add (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4))) (ratR.add (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4))))
          (ratR.mul (ratR.mul (Qa ε (T.b + S.b) M (n0 + 400 * (t * n)) (ratR.add K' er) ratR.one) (pwR ratR (ck wq lq (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13))) S.b)) (ratR.mul (Qa ε (T.b + S.b) M (n0 + 400 * (t * n)) (ratR.add K' er) ratR.one) (pwR ratR (ck wq lq (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13))) S.b))))
        (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 S2.b)) (I ratR (wn wq S2.b) (ln lq S2.b) (fw S2 (n0 + (400 * (t * n) + 1)) (lam io M) K2'))) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 S2.b)) (I ratR (wn wq S2.b) (ln lq S2.b) (fw S2 (n0 + (400 * (t * n) + 1)) (lam io M) K2'))))) := by
  have h4 := ErrNum.y4 y y0 yb
  have q := nn y z y0 z0
  have mo := mono y z y0 z0 z1 h4
  have l0 : ratO.le ratR.zero (lam io M) := mn (cn (M + 1)) i0
  have W1 : 1 ≤ W := Nat.le_trans (by decide) hW
  have P0 : ratO.le ratR.zero (nP i j) := cn _
  have P20 : ratO.le ratR.zero (nP i' j') := cn _
  -- the inverse of the coupling
  obtain ⟨wi, wi0⟩ := RatPick.inv (M + 1) (Nat.succ_le_succ (Nat.zero_le M))
  generalize invQ (cN ratR (M + 1)) = w at wi wi0
  have li : ratR.mul (lam io M) (ratR.mul w (ratR.mul R R)) = ratR.one := by
    unfold lam
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (M + 1)) w) (ratR.mul io (ratR.mul R R))) ?_ (by rw [wi, hR, ratR.one_mul])
    generalize cN ratR (M + 1) = p
    lib_ring
  have li0 : ratO.le ratR.zero (ratR.mul w (ratR.mul R R)) := mn wi0 (mn R0 R0)
  have hSa : cN ratR (W ^ 3) = ratR.mul (lam io M) (ratR.mul (cN ratR (W ^ 3)) (ratR.mul w (ratR.mul R R))) := by
    refine Eq.trans (b := ratR.mul (ratR.mul (lam io M) (ratR.mul w (ratR.mul R R))) (cN ratR (W ^ 3))) (by rw [li, ratR.one_mul]) ?_
    generalize lam io M = l
    generalize cN ratR (W ^ 3) = p
    lib_ring
  have W3 := WidNum.w_pw W y z hy 3
  -- the bound of the action of a configuration in a cell
  have sa1 : ratO.le (cN ratR (W ^ 3)) (ratR.mul (lam io M) (m y z 717 12)) := by
    rw [← show ratR.mul (m y z 717 12) (m y z 3 0) = m y z 720 12 from m_mul y z 717 12 3 0] at lo
    refine of_cert ratR ratO _ _ _ (mn (cn (W ^ 3)) (sb lo)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (cN ratR (W ^ 3)) (m y z 3 0)) (ratR.mul (lam io M) (m y z 717 12))) (ratR.neg (cN ratR (W ^ 3)))) (by rw [W3, ratR.one_mul]) ?_
    generalize lam io M = l
    generalize cN ratR (W ^ 3) = p
    generalize m y z 717 12 = a
    generalize m y z 3 0 = b
    lib_ring
  have hC : ∀ c : Q, ratO.le ratR.zero c → ratO.le (ratR.mul c (m y z 6 0)) ratR.one → ratO.le (ratR.mul c (m y z 717 12)) (m y z 711 12) := fun c _ hc => by
    rw [← show ratR.mul (m y z 6 0) (m y z 711 12) = m y z 717 12 from m_mul y z 6 0 711 12]
    refine of_cert ratR ratO _ _ _ (mn (q 711 12) (sb hc)) ?_
    generalize m y z 711 12 = a
    generalize m y z 6 0 = b
    lib_ring
  -- the error of the first box
  have bx := ErrNum.box1 y z y0 z0 z1 yb (lam io M) (nP i j) (cN ratR (T.b + S.b)) l0 P0 (cn _) hl hP hc (m y z 3 0) (cN ratR (W ^ 3)) (ratR.mul (cN ratR (W ^ 3)) (ratR.mul w (ratR.mul R R))) (cN ratR (W ^ 3)) (m y z 223 4) (cn _) (by
      have a := MonNum.four y z y0 z0 z1 h4 0 0 3 0
      change ratO.le (ratR.add (ratR.add (m y z 4 0) (m y z 4 0)) (ratR.add (m y z 4 0) (m y z 4 0))) (m y z 0 0) at a
      have o : m y z 0 0 = ratR.one := by
        show ratR.mul ratR.one ratR.one = ratR.one
        lib_ring
      rw [o] at a
      have b := MonNum.four y z y0 z0 z1 h4 0 0 0 0
      change ratO.le (ratR.add (ratR.add (m y z 1 0) (m y z 1 0)) (ratR.add (m y z 1 0) (m y z 1 0))) (m y z 0 0) at b
      rw [o] at b
      have e : ratR.mul (cN ratR (W ^ 3)) (m y z 4 0) = m y z 1 0 := by
        rw [← show ratR.mul (m y z 3 0) (m y z 1 0) = m y z 4 0 from m_mul y z 3 0 1 0]
        refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (W ^ 3)) (m y z 3 0)) (m y z 1 0)) ?_ (by rw [W3, ratR.one_mul])
        generalize cN ratR (W ^ 3) = p
        lib_ring
      have e' : ratR.mul (ratR.add ratR.one (cN ratR (W ^ 3))) (m y z 4 0) = ratR.add (m y z 4 0) (m y z 1 0) := by
        rw [← e]
        generalize cN ratR (W ^ 3) = p
        lib_ring
      rw [e']
      refine ErrNum.hv _ _ (of_cert ratR ratO _ _ _ (an (an (sb a) (sb b)) (an (an (q 4 0) (q 4 0)) (an (q 1 0) (q 1 0)))) ?_)
      lib_ring) hSa (R2aAbs.leq ratR ratO _ _ (by rw [ratR.mul_comm, W3])) (q 223 4) (ratO.le_refl _)
  have er0 : ratO.le ratR.zero (ratR.mul (lam io M) (ratR.add (ratR.add (ratR.mul (m y z 3 0) (ratR.mul (cN ratR (W ^ 3)) (ratR.mul w (ratR.mul R R)))) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one (cN ratR (W ^ 3))) (ratR.mul (et (m y z 250 4) (m y z 176 3)) (et (m y z 250 4) (m y z 176 3)))))) (ratR.mul (m y z 223 4) (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul (m y z 250 4) (m y z 250 4)))))) :=
    mn l0 (an (an (mn (q 3 0) (mn (cn _) li0)) (mn P0 (mn (an o1 (cn _)) (TwistGap.sq0 ratR ratO _)))) (mn (q 223 4) (mn (cn _) (mn (q 250 4) (q 250 4)))))
  generalize her : ratR.mul (lam io M) (ratR.add (ratR.add (ratR.mul (m y z 3 0) (ratR.mul (cN ratR (W ^ 3)) (ratR.mul w (ratR.mul R R)))) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one (cN ratR (W ^ 3))) (ratR.mul (et (m y z 250 4) (m y z 176 3)) (et (m y z 250 4) (m y z 176 3)))))) (ratR.mul (m y z 223 4) (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul (m y z 250 4) (m y z 250 4))))) = er at bx er0
  refine ⟨er, er0, bx, ?_⟩
  -- the number of the factors
  have S30 : ratO.le ratR.zero (cN ratR (W ^ 3)) := cn _
  have c3 : cN ratR (W ^ 3 + 2) = ratR.add (cN ratR (W ^ 3)) (ratR.add ratR.one ratR.one) := by rw [SU2Char.cN_add, c2e]
  have M2 := RatPick.cmo hM2
  rw [cm, cm, c3, c2e] at M2
  have g1' : ratO.le ratR.one (ratR.add (cN ratR (W ^ 3)) (ratR.add ratR.one ratR.one)) := of_cert ratR ratO _ _ _ (an S30 o1) (by
    generalize cN ratR (W ^ 3) = p
    lib_ring)
  have xe : ratO.le (ratR.add (cN ratR (W ^ 3)) er) (ratR.add (cN ratR (W ^ 3)) (ratR.add ratR.one ratR.one)) := of_cert ratR ratO _ _ _ (sb bx) (by
    generalize cN ratR (W ^ 3) = p
    lib_ring)
  have x0 := an S30 er0
  have sq2 : ratO.le (ratR.mul w (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) ratR.zero) (ratR.mul (ratR.add (cN ratR (W ^ 3)) (ratR.add ratR.one ratR.one)) (ratR.add (cN ratR (W ^ 3)) (ratR.add ratR.one ratR.one))))) ratR.one := by
    refine of_cert ratR ratO _ _ _ (mn wi0 (sb M2)) ?_
    rw [← wi]
    generalize cN ratR (M + 1) = p
    generalize cN ratR (W ^ 3) = p'
    lib_ring
  -- the widths
  have uk : ratR.mul (cN ratR (E ^ 8 * W ^ 22)) (m y z 502 8) = ratR.one := by
    have a := WidNum.e_pw E y z hz 8
    have b := WidNum.w_pw W y z hy 22
    change ratR.mul (cN ratR (E ^ 8)) (m y z 480 8) = ratR.one at a
    rw [cm, ← show ratR.mul (m y z 480 8) (m y z 22 0) = m y z 502 8 from m_mul y z 480 8 22 0]
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (E ^ 8)) (m y z 480 8)) (ratR.mul (cN ratR (W ^ 22)) (m y z 22 0))) ?_ (by rw [a, b, ratR.one_mul])
    generalize cN ratR (E ^ 8) = p
    generalize cN ratR (W ^ 22) = q
    generalize m y z 480 8 = r
    generalize m y z 22 0 = s
    lib_ring
  have ss : ratR.add (ratR.add (m y z 502 8) (m y z 502 8)) (ratR.add (m y z 502 8) (m y z 502 8)) = ratR.mul (ratR.add (m y z 251 4) (m y z 251 4)) (ratR.add (m y z 251 4) (m y z 251 4)) := by
    rw [← show ratR.mul (m y z 251 4) (m y z 251 4) = m y z 502 8 from m_mul y z 251 4 251 4]
    generalize m y z 251 4 = q
    lib_ring
  have kn := WidNum.k_in W E y z hy hz
  have eh : ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (ratR.add (m y z 253 4) (m y z 253 4)) = ratR.add ratR.one ratR.one := by
    refine Eq.trans (b := ratR.add (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (m y z 253 4)) (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (m y z 253 4))) ?_ (by rw [kn])
    generalize cN ratR (E ^ 4 * W ^ 13) = p
    generalize m y z 253 4 = q
    lib_ring
  have v0 : ratO.le ratR.zero v := by
    rw [hv]
    exact mn (cn 24) (q 251 4)
  have vm : ratO.le (m y z 251 4) v := by
    rw [hv]
    have a := mm _ _ _ _ o1 (q 251 4) (RatPick.one_c (by decide : 1 ≤ 24)) (ratO.le_refl (m y z 251 4))
    rw [ratR.one_mul] at a
    exact a
  have o00 : m y z 0 0 = ratR.one := by
    show ratR.mul ratR.one ratR.one = ratR.one
    lib_ring
  have v1 : ratO.le v ratR.one := by
    rw [hv, ← o00]
    exact ratO.le_trans _ _ _ (ErrNum.pay y z y0 z0 yb 24 (by decide) 250 4) (mo 0 0 250 4)
  have Kne : ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (cN ratR (E ^ 4 * W ^ 13)) ≠ ratR.zero := fun e => HaarGenS.one_ne (by
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (m y z 253 4)) (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (m y z 253 4))) (by rw [kn, ratR.one_mul]) ?_
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (cN ratR (E ^ 4 * W ^ 13))) (ratR.mul (m y z 253 4) (m y z 253 4))) ?_ ?_
    · generalize cN ratR (E ^ 4 * W ^ 13) = p
      generalize m y z 253 4 = q
      lib_ring
    · rw [e]
      generalize m y z 253 4 = q
      lib_ring)
  -- positive numbers
  have mp : ratR.mul (cN ratR (E ^ 6)) (m y z 360 6) = ratR.one := WidNum.e_pw E y z hz 6
  have rp : Pos ratR ratO (m y z 356 6) := ⟨q 356 6, fun e => HaarGenS.one_ne (by
    rw [← mp, ← show ratR.mul (m y z 356 6) (m y z 4 0) = m y z 360 6 from m_mul y z 356 6 4 0, e]
    generalize cN ratR (E ^ 6) = p
    generalize m y z 4 0 = q
    lib_ring)⟩
  have f1 := MonNum.four y z y0 z0 z1 h4 355 6 0 0
  change ratO.le (ratR.add (ratR.add (m y z 356 6) (m y z 356 6)) (ratR.add (m y z 356 6) (m y z 356 6))) (m y z 355 6) at f1
  have f2 := mo 356 6 356 6
  change ratO.le (m y z 712 12) (m y z 356 6) at f2
  have f3 := MonNum.four y z y0 z0 z1 h4 0 0 354 6
  change ratO.le (ratR.add (ratR.add (m y z 355 6) (m y z 355 6)) (ratR.add (m y z 355 6) (m y z 355 6))) (m y z 0 0) at f3
  rw [o00] at f3
  have e712 : ratR.mul (m y z 356 6) (m y z 356 6) = m y z 712 12 := m_mul y z 356 6 356 6
  have hgr : Pos ratR ratO (ratR.add (m y z 355 6) (ratR.neg (ratR.mul (m y z 356 6) (m y z 356 6)))) := by
    rw [e712]
    have r0 := q 356 6
    have big : ratO.le (m y z 356 6) (ratR.add (m y z 355 6) (ratR.neg (m y z 712 12))) := by
      generalize m y z 355 6 = a at f1 ⊢
      generalize m y z 356 6 = b at f1 f2 r0 ⊢
      generalize m y z 712 12 = c at f2 ⊢
      exact of_cert ratR ratO _ _ _ (an (sb f1) (an (sb f2) (an r0 r0))) (by lib_ring)
    exact ⟨ratO.le_trans _ _ _ r0 big, fun e => rp.2 (ratO.le_antisymm _ _ (by rw [← e]; exact big) r0)⟩
  have p1 : ratO.le (ratR.add (m y z 355 6) (m y z 355 6)) ratR.one := by
    have r0 := q 355 6
    generalize m y z 355 6 = a at f3 r0 ⊢
    exact of_cert ratR ratO _ _ _ (an (sb f3) (an r0 r0)) (by lib_ring)
  -- the coverage
  have cv := WidNum.cover y z y0 z0 z1 yb v2 hv2
  have fa := fun a k => WidNum.far_a W E y z hy hz y0 z0 io (lam io M) M i0 rfl lo hM R (cN ratR (T2.b + S2.b)) a hR R0 hc2 k
  have b2 := ErrNum.box2 y z y0 z0 z1 yb (lam io M) (nP i' j') l0 P20 hl hP2
  -- the function of a cell far away
  obtain ⟨di, di0⟩ := RatPick.inv (2 ^ (W ^ 4)) (WidNum.pos 2 (by decide) _)
  rw [WidNum.cpw 2 (W ^ 4), c2e, ratR.mul_comm] at di
  rw [WidNum.cpw 2 (W ^ 4), c2e] at di0
  generalize invQ (pwR ratR (ratR.add ratR.one ratR.one) (W ^ 4)) = δ at di di0
  have hK0 : ratO.le ratR.zero K' := ratO.le_trans _ _ _ S30 hS
  have hG1 : G ≤ 2 ^ (60 * t) := by
    rw [hG]
    exact NatNum.g_n W E t hW h1 h2 t1 2 r (by decide) hr
  have k20 : ratO.le ratR.zero K2 := ratO.le_trans _ _ _ (mn (cn _) (cn _)) hK2
  have R10 : ratO.le ratR.zero R1 := ErrNum.hv _ _ (by
    rw [hR1]
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (pl_nn S1 s0 S.b)
    lib_ring)
  have hkD : E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) ≤ Dq := Nat.le_trans (Nat.le_add_right _ _) hkk
  have zz := ZlNum.zl S wq lq Dq wp w1 hinv hx W E y z hy hz y0 z0 z1 yb io i0 M hl hP K' (cN ratR (W ^ 3)) hK hS n0 (400 * (t * n)) (400 * (t * n)) (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4) (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13)) (W ^ 4) G hkl hkD (by
      rw [NatNum.sz_e, NatNum.sz_e]
      exact WidNum.pos _ (WidNum.pos _ (Nat.succ_le_succ (Nat.zero_le _)) 4) 4) (RatPick.cmo (NatNum.s0_n W t n hW ht hn)) hn0 (NatNum.n20 W E t n S.b hW h1 h2 t1 ht hn hb b1) (NatNum.n4 W E t n S.b hW h1 h2 t1 ht hn hb b1)
      (by
        rw [ConNum.three S]
        exact NatNum.nG W t n S.b hW t1 ht hn hb b1 G hG1) δ di0 di S1 R1 s0 s1 hR1 hh
  have dl := ConNum.dl wq lq Dq w1 hx _ hkD S2.b (W ^ 4) dln δ di0 di
  rw [kk_e] at glo ghi zz dl hkk ⊢
  refine LatWt.lat S S2 wq lq Dq wp w1 hinv io i0 M h (lo3 v2) B ε hB hε (n0 + 400 * (t * n)) P G2 (lo3 v) G
    (m y z 223 4) (m y z 228 4) (q 223 4) (q 228 4) (m y z 242 4) m1' A A0 HG
    (E ^ 8 * W ^ 22) (W ^ 4) (m y z 502 8) (q 502 8) (m y z 176 3) (q 176 3) (m y z 250 4) (q 250 4) (m y z 3 0) (cN ratR (W ^ 3)) (q 3 0) (cn _) (by rw [ratR.mul_comm, W3]) (ratR.mul (cN ratR (W ^ 3)) (ratR.mul w (ratR.mul R R))) (mn (cn _) li0)
    K' (cN ratR (W ^ 3)) ratR.one w wi0 wi hSa er her.symm ?_ ?_ o1 hS ?_ er0 hK0 hK _ gX (WidNum.near_t y z y0 z0 yb _ hc (cn _) v _ hv rfl)
    nt ns (E ^ 4 * W ^ 13) qt qs hqt hqs L hN hNs (m y z 717 12) (q 717 12) (fun a k => can _ _ _ _ li li0 (ratO.le_trans _ _ _ k sa1))
    (ratR.add (m y z 253 4) (m y z 253 4)) (an (q 253 4) (q 253 4)) Kne ?_ (m y z 355 6) (m y z 356 6) rp hgr p1 (MonNum.cond_c y z y0 z0 z1 h4 _ (hC _ hc20 hc2')) (MonNum.cond_s y z y0 z0 z1 h4 _ (hC _ hc10 hc1))
    _ rfl v v0 (ratO.le_trans _ _ _ (mm _ _ _ _ v0 o1 v1 v1) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _))) (MonNum.cond_v y z y0 z0 z1 h4 _ v (hC _ hc10 hc1) vm)
    (ratR.add (m y z 251 4) (m y z 251 4)) (an (q 251 4) (q 251 4)) (m y z 241 4) (m y z 484 8) (q 241 4) (q 484 8) fa (WidNum.wid_t y z y0 z0 z1 yb) K2 K2' k20 hK2 hKB2 (ratO.le_trans _ _ _ ?_ hr2) hq2
    (m y z 242 4) (q 242 4) (fun a k => ?_) ?_ ?_ (R2aAbs.leq ratR ratO _ _ uk.symm) (R2aAbs.leq ratR ratO _ _ ss) hkk δ di0 di D D0 hD m10 R1 (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 S2.b)) R10 (mn (an o1 o1) (pl_nn S1 s0 S2.b))
    (fun b y k => ErrNum.hv _ _ ?_) ghi dl _ _ _ rfl rfl rfl zz
  · generalize ratR.add (cN ratR (W ^ 3)) er = x at xe x0 ⊢
    generalize ratR.add (cN ratR (W ^ 3)) (ratR.add ratR.one ratR.one) = X at xe g1' sq2 ⊢
    have X0 := ratO.le_trans _ _ _ o1 g1'
    exact of_cert ratR ratO _ _ _ (an (sb sq2) (an (mn (mn wi0 (an o1 o1)) (sb xe)) (mn (mn wi0 (mn (an o1 o1) X0)) (sb g1')))) (by lib_ring)
  · have x2 := mm _ _ _ _ x0 (ratO.le_trans _ _ _ o1 g1') xe xe
    generalize ratR.add (cN ratR (W ^ 3)) er = x at x2 ⊢
    generalize ratR.add (cN ratR (W ^ 3)) (ratR.add ratR.one ratR.one) = X at x2 g1' sq2 ⊢
    have X0 := ratO.le_trans _ _ _ o1 g1'
    exact of_cert ratR ratO _ _ _ (an (sb sq2) (an (mn wi0 (sb x2)) (mn wi0 (mn X0 X0)))) (by lib_ring)
  · refine ratO.le_trans _ _ _ ?_ hKB
    rw [ErrNum.c4e]
    exact of_cert ratR ratO _ _ _ (sb bx) (by lib_ring)
  · refine R2aAbs.leq ratR ratO _ _ ?_
    rw [ErrNum.c4e, ← eh]
    generalize cN ratR (E ^ 4 * W ^ 13) = p
    generalize ratR.add (m y z 253 4) (m y z 253 4) = q
    lib_ring
  · refine of_cert ratR ratO _ _ _ (sb b2) ?_
    generalize ratR.mul (lam io M) _ = x
    lib_ring
  · rw [show ratR.mul (m y z 242 4) (m y z 242 4) = m y z 484 8 from m_mul y z 242 4 242 4]
    exact fa a (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by
      generalize m y z 228 4 = p
      lib_ring)) k)
  · refine of_cert ratR ratO _ _ _ (sb cv) ?_
    unfold GridTwo.lo3
    lib_ring
  · rw [g2]
    exact cv
  · rw [hR1]
    refine ratO.le_trans _ _ _ (glo b y k) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring
end

end LatNum
#print axioms LatNum.can
#print axioms LatNum.kk_e
#print axioms LatNum.lat
