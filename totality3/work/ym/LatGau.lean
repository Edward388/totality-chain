/-
  ym/LatGau — T45, CL1-b3 (Band0, region of BandP, step 47m-15fj): **the loss of the lattice without hypotheses on the grids and on the forms**.
    r_low   the length R with io R² = 1 is at least y^361 z^6
    x_n     the size of the grid step is small enough for ym/StpPick
    lat     ym/LatNum.lat for the box of ym/GauAny and the box with the time doubled, with the grids of ym/GridTwo and the comparison of the forms proved
  What is left: inequalities for W, E, t, n, M, the coupling between E^12 and W E^12, R a quotient of natural numbers, and the truncated exponential at a large order.
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatNum
import ym.GauAny
import ym.CorrAny

namespace LatGau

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
open NumSys (nj)
open TreeMass (Cm)
open BoxTwo (Ka)
open BoxAny (Kd)
open FitAny (Stp)

section
variable (W E : Nat) (y z : Q) (hy : ratR.mul (cN ratR W) y = ratR.one) (hz : ratR.mul (cN ratR E) (m y z 60 1) = ratR.one) (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z)

include hy hz y0 z0 in
theorem m_pos (a b : Nat) : Pos ratR ratO (m y z a b) := ⟨nn y z y0 z0 a b, fun e => HaarGenS.one_ne (by
  have u := WidNum.w_pw W y z hy a
  have v := WidNum.e_pw E y z hz b
  have k : ratR.mul (m y z a 0) (m y z (60 * b) (1 * b)) = ratR.mul (m y z a b) (m y z (60 * b) 0) := by
    rw [m_mul, m_mul, Nat.zero_add, Nat.add_zero, Nat.one_mul]
  refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (W ^ a)) (m y z a 0)) (ratR.mul (cN ratR (E ^ b)) (m y z (60 * b) (1 * b)))) (by rw [u, v, ratR.one_mul]) ?_
  refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (W ^ a)) (cN ratR (E ^ b))) (ratR.mul (m y z a 0) (m y z (60 * b) (1 * b)))) ?_ ?_
  · generalize cN ratR (W ^ a) = p
    generalize m y z a 0 = q
    generalize cN ratR (E ^ b) = r
    generalize m y z (60 * b) (1 * b) = s
    lib_ring
  · rw [k, e]
    generalize ratR.mul (cN ratR (W ^ a)) (cN ratR (E ^ b)) = p
    generalize m y z (60 * b) 0 = q
    lib_ring)⟩

variable (z1 : ratO.le z ratR.one) (yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one) (io : Q) (i0 : ratO.le ratR.zero io) (R : Q) (R0 : ratO.le ratR.zero R) (hR : ratR.mul io (ratR.mul R R) = ratR.one) (M : Nat)

include y0 z0 i0 R0 hR z1 yb in
/-- **the length R from below** -/
theorem r_low (hl : ratO.le (ratR.mul (lam io M) (m y z 721 12)) ratR.one) : ratO.le (m y z 361 6) R := by
  refine CorrAny.of_sq _ _ R0 ?_
  rw [m_mul]
  have a := mono y z y0 z0 z1 (ErrNum.y4 y y0 yb) 721 12 1 0
  change ratO.le (m y z 722 12) (m y z 721 12) at a
  refine ratO.le_trans _ _ _ a ?_
  have q := nn y z y0 z0 721 12
  have c : ratO.le (ratR.mul io (m y z 721 12)) ratR.one := by
    refine ratO.le_trans _ _ _ ?_ hl
    have b := mm _ _ _ _ o1 (mn i0 q) (RatPick.one_c (Nat.succ_le_succ (Nat.zero_le M))) (ratO.le_refl (ratR.mul io (m y z 721 12)))
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm) (ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_))
    unfold lam
    generalize cN ratR (M + 1) = p
    lib_ring
  refine of_cert ratR ratO _ _ _ (mn (mn R0 R0) (sb c)) ?_
  generalize m y z 721 12 = x
  refine Eq.trans (b := ratR.add (ratR.mul R R) (ratR.neg (ratR.mul (ratR.mul io (ratR.mul R R)) x))) (by rw [hR, ratR.one_mul]) ?_
  lib_ring
end

theorem ge2 (a x : Nat) (h : 65536 ≤ x) (ha : a ≤ 65536) : a ≤ x := Nat.le_trans ha h

/-- **the number of the pieces** -/
theorem x_n (W M : Nat) (hW : 65536 ≤ W) (hM : M + 1 ≤ W ^ 7) : 32 * ((M + 1) * ((M + 2) * (65 * (7 * W ^ 9) + 2))) ≤ W ^ 26 := by
  have W1 : 1 ≤ W := Nat.le_trans (by decide) hW
  have p9 := WidNum.pos W W1 9
  have p7 := WidNum.pos W W1 7
  have a : 65 * (7 * W ^ 9) + 2 ≤ W * W ^ 9 := by
    refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl 2) p9) _) ?_
    refine Nat.le_trans (Nat.le_of_eq (?_ : _ = (65 * 7 + 2) * W ^ 9)) (Nat.mul_le_mul (ge2 _ _ hW (by decide)) (Nat.le_refl _))
    rw [← NatNum.ds]
    generalize W ^ 9 = x
    generalize 65 = k
    lib_nat
  have b : M + 2 ≤ W * W ^ 7 := by
    refine Nat.le_trans (show M + 1 + 1 ≤ _ from Nat.add_le_add hM p7) ?_
    refine Nat.le_trans (Nat.le_of_eq (?_ : _ = 2 * W ^ 7)) (Nat.mul_le_mul (ge2 _ _ hW (by decide)) (Nat.le_refl _))
    generalize W ^ 7 = x
    lib_nat
  refine Nat.le_trans (Nat.mul_le_mul (ge2 32 W hW (by decide)) (Nat.mul_le_mul hM (Nat.mul_le_mul b a))) (Nat.le_of_eq ?_)
  rw [show W ^ 26 = W ^ 3 * W ^ 23 from WidNum.pwa W 3 23, show W ^ 23 = W ^ 14 * W ^ 9 from WidNum.pwa W 14 9, show W ^ 14 = W ^ 7 * W ^ 7 from WidNum.pwa W 7 7, show W ^ 3 = 1 * W * W * W from rfl]
  generalize W ^ 7 = x
  generalize W ^ 9 = x'
  lib_nat

section
variable {i j : Nat} {T : Trs i (j + 1)} {T2 : Trs (i + 1) (j + 1)} (S : Sg T) (S2 : Sg T2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **the loss of the lattice** -/
theorem lat (wq : Un ratR → Q) (lq : List (Un ratR)) (Dq : Nat) (wp : ∀ x, ratO.le ratR.zero (wq x)) (w1 : sm ratR wq lq = ratR.one) (hinv : ∀ f, Pd Dq f → Ri ratR (unG ratR) wq lq f ∧ Li ratR (unG ratR) wq lq f) (hx : ChiExp.Exa wq lq Dq)
    -- the scales
    (W E t n : Nat) (y z : Q) (hy : ratR.mul (cN ratR W) y = ratR.one) (hz : ratR.mul (cN ratR E) (m y z 60 1) = ratR.one)
    (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one) (yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one)
    (hW : 65536 ≤ W) (h1 : W ≤ 2 ^ t) (h2 : E ≤ 2 ^ t) (t1 : 16 ≤ t) (ht : t ≤ W) (hn : n ≤ W) (hb : S.b ≤ n) (b1 : 1 ≤ S.b) (hb2 : S2.b ≤ n)
    -- the coupling
    (io : Q) (i0 : ratO.le ratR.zero io) (R : Q) (R0 : ratO.le ratR.zero R) (hR : ratR.mul io (ratR.mul R R) = ratR.one) (M : Nat) (hM : M + 1 ≤ W ^ 7) (hM2 : 2 * ((W ^ 3 + 2) * (W ^ 3 + 2)) ≤ M + 1)
    (lo : ratO.le ratR.one (ratR.mul (lam io M) (m y z 720 12))) (hl : ratO.le (ratR.mul (lam io M) (m y z 721 12)) ratR.one)
    -- the counts
    (hP : ratO.le (ratR.mul (nP i (j + 1)) y) ratR.one) (hP2 : ratO.le (ratR.mul (nP (i + 1) (j + 1)) y) ratR.one) (hc : ratO.le (ratR.mul (cN ratR (T.b + S.b)) y) ratR.one) (hc2 : ratO.le (cN ratR (T2.b + S2.b)) (cN ratR W))
    -- the truncated exponential
    (B : Q) (hB : ratO.le ratR.zero B) (n0 : Nat) (P : T4 B (m y z 9 0) (n0 + (400 * (t * n) + 1)))
    (K' K2 K2' : Q) (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i (j + 1)) q4)) K') (hS : ratO.le (cN ratR (W ^ 3)) K') (hKB : ratO.le (ratR.add K' (cN ratR 4)) B) (hn0 : ratO.le (ratR.add K' K') (cN ratR (n0 + 1)))
    (hK2 : ratO.le (ratR.mul (cN ratR (M + 1)) (cN ratR (T2.b + S2.b))) K2) (hKB2 : ratO.le K2 B) (hr2 : ratO.le (ratR.add K2 ratR.one) K2') (hq2 : ratO.le (ratR.mul (lam io M) (ratR.mul (nP (i + 1) (j + 1)) q4)) K2')
    -- the classes of the holonomies
    (nt ns : Nat) (qt : HalfOb.Pt i → Nat) (qs : HalfOb.Pt (j + 1) → Nat) (hqt : Rg i nt qt) (hqs : Rg (j + 1) ns qs) (L : Nat) (hN : nt + 1 ≤ L) (hNs : ns + 1 ≤ L)
    (hc1 : ratO.le (ratR.mul (c1 T L) (m y z 6 0)) ratR.one) (hc2' : ratO.le (ratR.mul (c2 L) (m y z 6 0)) ratR.one) (hc10 : ratO.le ratR.zero (c1 T L)) (hc20 : ratO.le ratR.zero (c2 L))
    -- the sides
    (p g nh : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ nh) (hnn : nj i 1 = nh + nh) (c : Q) (c0 : ratO.le ratR.zero c)
    (hcc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (nh + nh)) (cN ratR (nh + nh))) (m y z 223 4))))
    (hCm : ratO.le (ratR.mul (Cm 4 (T2.v + T2.v)) (m y z 5 0)) ratR.one) (k0 : ratO.le ratR.zero (Ka p (m y z 223 4))) (C0 : ratO.le ratR.zero (Kd p T2.v (m y z 223 4) c))
    (hn2 : 280 * n ≤ W ^ 2) (hE : W ^ 60 ≤ E) (p1 q1 : Nat) (hp1 : 1 ≤ p1) (hq1 : 1 ≤ q1) (hpq : ratR.mul (cN ratR q1) R = cN ratR p1)
    (hkk : E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + de 4 (n0 + (400 * (t * n) + 1) + 1) ≤ Dq) (hkl : E ^ 12 * W ^ 4 * (400 * (t * n)) ≤ Dq) (dln : 2 * ((E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + 2) * (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + 2)) ^ S2.b ≤ 2 ^ (W ^ 4)) :
    ∃ (G G2 r : Nat) (h S1 R1 D er : Q), r + 2 = E ^ 2 * W ^ 40 ∧ G = 48 * W ^ 2 * (r + 2) + 48 * W ^ 2 * (r + 2) + 48 * W ^ 2 * (r + 2) ∧ ratR.mul (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (cN ratR (r + 2))) h = ratR.one ∧
      ratR.mul (cN ratR G2) h = ratR.mul (cN ratR 144) (m y z 242 4) ∧ ratO.le ratR.one (ratR.mul (ratR.add ratR.one ratR.one) S1) ∧ ratR.add R1 R1 = pl S1 S.b ∧
      ratO.le (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ck wq lq (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13)))))) (ratR.mul (ratR.add ratR.one ratR.one) S1) ∧
      ratR.mul D (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR G2) (cN ratR G2)) (ratR.add Kc (m y z 223 4)))) (ratR.mul (ratR.mul (Kd p T2.v (m y z 223 4) c) (ratR.add (Kd p T2.v (m y z 223 4) c) (Ka p (m y z 223 4)))) (ratR.add Kc (m y z 223 4)))) (cN ratR G2))) (ratR.mul (cp (m y z 9 0) ((T2.b + S2.b) * (M + 1) + 1)) ratR.one)) = ratR.one ∧ ratO.le ratR.zero D ∧
      ratO.le ratR.zero er ∧ ratO.le er (ratR.add ratR.one ratR.one) ∧
    ratO.le (ratR.mul (ratR.mul (ratR.mul R1 (I ratR (wn wq S.b) (ln lq S.b) (fw S (n0 + (400 * (t * n) + 1)) (lam io M) K'))) (ratR.mul R1 (I ratR (wn wq S.b) (ln lq S.b) (fw S (n0 + (400 * (t * n) + 1)) (lam io M) K')))) (ratR.mul (ratR.mul D (ratR.mul (ex (n0 + (400 * (t * n) + 1)) K2) (ratR.mul (Ka p (m y z 223 4)) (Ka p (m y z 223 4))))) (pwR ratR (ck wq lq (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13))) S2.b)))
      (ratR.mul (ratR.mul (ratR.mul (ratR.add (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4))) (ratR.add (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4))))
          (ratR.mul (ratR.mul (Qa (m y z 9 0) (T.b + S.b) M (n0 + 400 * (t * n)) (ratR.add K' er) ratR.one) (pwR ratR (ck wq lq (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13))) S.b)) (ratR.mul (Qa (m y z 9 0) (T.b + S.b) M (n0 + 400 * (t * n)) (ratR.add K' er) ratR.one) (pwR ratR (ck wq lq (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13))) S.b))))
        (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 S2.b)) (I ratR (wn wq S2.b) (ln lq S2.b) (fw S2 (n0 + (400 * (t * n) + 1)) (lam io M) K2'))) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 S2.b)) (I ratR (wn wq S2.b) (ln lq S2.b) (fw S2 (n0 + (400 * (t * n) + 1)) (lam io M) K2'))))) := by
  have h4 := ErrNum.y4 y y0 yb
  have q := nn y z y0 z0
  have W1 : 1 ≤ W := Nat.le_trans (by decide) hW
  have n1 : 1 ≤ n := Nat.le_trans b1 hb
  have E1 : 1 ≤ E := Nat.le_trans (WidNum.pos W W1 60) hE
  obtain ⟨r, er⟩ : ∃ r, r + 2 = E ^ 2 * W ^ 40 := by
    have x : 2 ≤ E ^ 2 * W ^ 40 := by
      have a := Nat.mul_le_mul (WidNum.pos E E1 2) (Nat.mul_le_mul (WidNum.pos W W1 39) (Nat.le_trans (by decide : 2 ≤ 65536) hW))
      exact Nat.le_trans (by decide : 2 ≤ 1 * (1 * 2)) a
    obtain ⟨r, e⟩ := BasePlain.le_ex _ _ x
    exact ⟨r, (Nat.add_comm r 2).trans e.symm⟩
  have hr2' : 2 * W ^ 2 ≤ r := by
    have a : 2 * W ^ 2 + 2 ≤ r + 2 := by
      rw [er]
      have b := WidNum.pos W W1 2
      refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl 2) b) _) ?_
      refine Nat.le_trans (Nat.le_of_eq (?_ : _ = 4 * W ^ 2)) (Nat.le_trans (Nat.mul_le_mul (ge2 4 W hW (by decide)) (Nat.le_refl (W ^ 2))) ?_)
      · generalize W ^ 2 = x
        lib_nat
      have k := Nat.mul_le_mul (WidNum.pos E E1 2) (Nat.mul_le_mul (Nat.le_refl (W ^ 3)) (WidNum.pos W W1 37))
      rw [← WidNum.pwa W 3 37, Nat.mul_one, Nat.one_mul] at k
      refine Nat.le_trans (Nat.le_of_eq ?_) k
      show W * W ^ 2 = W ^ 2 * W
      exact Nat.mul_comm _ _
    exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ a)
  have m12 : W ^ 2 ≤ W ^ 11 := by
    have k := Nat.mul_le_mul (Nat.le_refl (W ^ 2)) (WidNum.pos W W1 9)
    rw [← WidNum.pwa W 2 9, Nat.mul_one] at k
    exact k
  obtain ⟨G, G2, h, v, v2, S1, G1, h0, hh, g1, g2, v0, kv, kv2, eG, s1, s0, gX, _, glo, ghi, ha⟩ := GridTwo.two S S2 n (W ^ 2) (W ^ 11) r (E ^ 4 * W ^ 13) n1 hb hb2 hn2 m12 hr2' (WidNum.big W E hW hE)
  have ev := WidNum.v_g W E y z hy hz 2 11 rfl v kv
  have ev2 := WidNum.v_g W E y z hy hz 11 2 rfl v2 kv2
  change v = ratR.mul (cN ratR 24) (m y z 251 4) at ev
  change v2 = ratR.mul (cN ratR 24) (m y z 242 4) at ev2
  have ph : Pos ratR ratO h := ⟨h0, fun e => HaarGenS.one_ne (by
    rw [← hh, e]
    generalize ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (cN ratR (r + 2)) = x
    lib_ring)⟩
  have Rp : Pos ratR ratO R := ⟨R0, fun e => HaarGenS.one_ne (by
    rw [← hR, e]
    lib_ring)⟩
  have mp := m_pos W E y z hy hz y0 z0
  have o00 : m y z 0 0 = ratR.one := by
    show ratR.mul ratR.one ratR.one = ratR.one
    lib_ring
  have mo := mono y z y0 z0 z1 h4
  have ms1 : ∀ a b, ratO.le (m y z a b) ratR.one := fun a b => by
    have k := mo 0 0 a b
    rw [o00, Nat.zero_add, Nat.zero_add] at k
    exact k
  -- the step
  have hs : h = m y z 413 6 := by
    have a := WidNum.k_in W E y z hy hz
    have b := WidNum.e_pw E y z hz 2
    have d := WidNum.w_pw W y z hy 40
    change ratR.mul (cN ratR (E ^ 2)) (m y z 120 2) = ratR.one at b
    have f : ratR.mul (cN ratR (r + 2)) (m y z 160 2) = ratR.one := by
      rw [er, cm, ← show ratR.mul (m y z 120 2) (m y z 40 0) = m y z 160 2 from m_mul y z 120 2 40 0]
      refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (E ^ 2)) (m y z 120 2)) (ratR.mul (cN ratR (W ^ 40)) (m y z 40 0))) ?_ (by rw [b, d, ratR.one_mul])
      generalize cN ratR (E ^ 2) = p
      generalize cN ratR (W ^ 40) = q
      generalize m y z 120 2 = r
      generalize m y z 40 0 = s
      lib_ring
    rw [← show ratR.mul (m y z 253 4) (m y z 160 2) = m y z 413 6 from m_mul y z 253 4 160 2]
    refine Eq.trans (b := ratR.mul (ratR.mul (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (m y z 253 4)) (ratR.mul (cN ratR (r + 2)) (m y z 160 2))) h) (by rw [a, f, ratR.one_mul, ratR.one_mul]) ?_
    refine Eq.trans (b := ratR.mul (ratR.mul (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (cN ratR (r + 2))) h) (ratR.mul (m y z 253 4) (m y z 160 2))) ?_ (by rw [hh, ratR.one_mul])
    generalize cN ratR (E ^ 4 * W ^ 13) = p
    generalize cN ratR (r + 2) = q
    generalize m y z 253 4 = r'
    generalize m y z 160 2 = s
    lib_ring
  have rl := r_low y z y0 z0 z1 yb io i0 R R0 hR M hl
  have st : Stp R io M (ratR.add Kc (m y z 223 4)) (m y z 9 0) h := by
    refine StpPick.stp R io Rp hR M _ _ h (7 * W ^ 9) (W ^ 26) (p1 * (E ^ 4 * W ^ 13 * (r + 2))) q1 (Nat.le_trans (WidNum.pos W W1 9) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul (by decide) (Nat.le_refl _)))) ?_ (x_n W M hW hM) ?_ ?_ hq1 ?_
    · have a := WidNum.w_pw W y z hy 9
      rw [cm]
      refine R2aAbs.leq ratR ratO _ _ ?_
      refine Eq.trans (b := ratR.mul (cN ratR 7) (ratR.mul (cN ratR (W ^ 9)) (m y z 9 0))) (by
        rw [a]
        generalize cN ratR 7 = k
        lib_ring) ?_
      generalize cN ratR 7 = k
      generalize cN ratR (W ^ 9) = p
      lib_ring
    · refine ratO.le_trans _ _ _ ?_ rl
      have a := WidNum.w_pw W y z hy 26
      have e27 : ratO.le (ratR.add (ratR.add Kc (m y z 223 4)) PivFit.t2) (cN ratR 28) := by
        have k := ms1 223 4
        have e : cN ratR 28 = ratR.add (ratR.add Kc ratR.one) (ratR.add PivFit.t2 ratR.one) := by decide
        rw [e]
        generalize Kc = K
        generalize PivFit.t2 = t
        exact of_cert ratR ratO _ _ _ (an (sb k) o1) (by lib_ring)
      rw [hs, ← show ratR.mul (m y z 387 6) (m y z 26 0) = m y z 413 6 from m_mul y z 387 6 26 0]
      have p := ErrNum.pay y z y0 z0 yb 28 (by decide) 386 6
      have b := mo 361 6 25 0
      change ratO.le (m y z 386 6) (m y z 361 6) at b
      refine ratO.le_trans _ _ _ ?_ (ratO.le_trans _ _ _ p b)
      change ratO.le _ (ratR.mul (cN ratR 28) (m y z 387 6))
      refine of_cert ratR ratO _ _ _ (mn (q 387 6) (sb e27)) ?_
      generalize ratR.add (ratR.add Kc (m y z 223 4)) PivFit.t2 = x
      refine Eq.trans (b := ratR.add (ratR.mul (cN ratR 28) (m y z 387 6)) (ratR.neg (ratR.mul (ratR.mul (m y z 387 6) x) (ratR.mul (cN ratR (W ^ 26)) (m y z 26 0))))) ?_ ?_
      · generalize cN ratR (W ^ 26) = p
        generalize cN ratR 28 = k
        generalize m y z 387 6 = a'
        generalize m y z 26 0 = b'
        lib_ring
      · rw [a]
        generalize cN ratR 28 = k
        generalize m y z 387 6 = a'
        lib_ring
    · exact Nat.mul_le_mul hp1 (Nat.mul_le_mul (Nat.mul_le_mul (WidNum.pos E E1 4) (WidNum.pos W W1 13)) (Nat.succ_le_succ (Nat.zero_le (r + 1))))
    · rw [hpq, cm, cm]
      refine Eq.trans (b := ratR.mul (cN ratR p1) (ratR.mul (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (cN ratR (r + 2))) h)) ?_ ?_
      · generalize cN ratR (E ^ 4 * W ^ 13) = x
        generalize cN ratR (r + 2) = x'
        generalize cN ratR p1 = k
        lib_ring
      · rw [hh]
        generalize cN ratR p1 = k
        lib_ring
  -- the comparison of the forms
  have Wn := WidNum.w_pw W y z hy 1
  have hle := mo 223 4 5 0
  change ratO.le (m y z 228 4) (m y z 223 4) at hle
  have cp' := WidNum.coup W y z hy y0 z0 io (lam io M) M i0 rfl lo hM
  have hX : ratO.le (ratR.mul R R) (ratR.mul (m y z 228 4) (ratR.mul (m y z 242 4) (m y z 242 4))) := by
    rw [m_mul y z 242 4 242 4, show ratR.mul (m y z 228 4) (m y z (242 + 242) (4 + 4)) = m y z 712 12 from m_mul y z 228 4 484 8]
    have a := ratO.le_trans _ _ _ (RatPick.one_c W1) cp'
    refine of_cert ratR ratO _ _ _ (mn (mn R0 R0) (sb a)) ?_
    generalize m y z 712 12 = x
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul io (ratR.mul R R)) x) (ratR.neg (ratR.mul R R))) (by rw [hR, ratR.one_mul]) ?_
    lib_ring
  have e3 : ratO.le (ratR.add (ratR.mul (cN ratR (T2.b + S2.b + 3)) (m y z 9 0)) (ratR.mul (cN ratR (T2.b + S2.b + 3)) (m y z 9 0))) ratR.one := by
    have a : ratO.le (cN ratR (T2.b + S2.b + 3)) (cN ratR (W * W)) := by
      have b : ratO.le (cN ratR (W + 3)) (cN ratR (W * W)) := RatPick.cmo (Nat.le_trans (Nat.add_le_add_left (ge2 3 W hW (by decide)) W) (Nat.le_trans (Nat.le_of_eq (by lib_nat : W + W = 2 * W)) (Nat.mul_le_mul (ge2 2 W hW (by decide)) (Nat.le_refl W))))
      refine ratO.le_trans _ _ _ ?_ b
      rw [SU2Char.cN_add, SU2Char.cN_add ratR W 3]
      refine of_cert ratR ratO _ _ _ (sb hc2) ?_
      generalize cN ratR (T2.b + S2.b) = x
      generalize cN ratR W = x'
      generalize cN ratR 3 = k
      lib_ring
    have b := WidNum.w_pw W y z hy 2
    have e2 : ratR.mul (cN ratR (W * W)) (m y z 2 0) = ratR.one := by
      rw [← b, show W ^ 2 = W * W from by
        show 1 * W * W = W * W
        rw [Nat.one_mul]]
    have f := mm _ _ _ _ (cn _) (q 9 0) a (ratO.le_refl (m y z 9 0))
    have f' : ratR.mul (cN ratR (W * W)) (m y z 9 0) = m y z 7 0 := by
      rw [← show ratR.mul (m y z 2 0) (m y z 7 0) = m y z 9 0 from m_mul y z 2 0 7 0]
      refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (W * W)) (m y z 2 0)) (m y z 7 0)) ?_ (by rw [e2, ratR.one_mul])
      generalize cN ratR (W * W) = p
      lib_ring
    rw [f'] at f
    have k := ErrNum.pay y z y0 z0 yb 2 (by decide) 6 0
    have k' := ratO.le_trans _ _ _ k (ms1 6 0)
    change ratO.le (ratR.mul (cN ratR 2) (m y z 7 0)) ratR.one at k'
    rw [c2e] at k'
    exact of_cert ratR ratO _ _ _ (an (sb k') (an (sb f) (sb f))) (by lib_ring)
  have hm : ratO.le (ratR.mul (m y z 228 4) (Cm 4 (T2.v + T2.v))) (m y z 223 4) := by
    rw [← show ratR.mul (m y z 223 4) (m y z 5 0) = m y z 228 4 from m_mul y z 223 4 5 0]
    refine of_cert ratR ratO _ _ _ (mn (q 223 4) (sb hCm)) ?_
    generalize Cm 4 (T2.v + T2.v) = x
    generalize m y z 223 4 = a
    generalize m y z 5 0 = b
    lib_ring
  have HG0 := GauAny.gau i j p g nh hH hT hnn (m y z 223 4) (m y z 228 4) c (mp 223 4) (mp 228 4) hle c0 hcc T T2 S S2 hm k0 C0 R Rp io i0 hR M h (m y z 9 0) ph (mp 9 0) (ms1 9 0) e3 st (m y z 242 4) (q 242 4) hX
  have cv := WidNum.cover y z y0 z0 z1 yb v2 ev2
  have cv' : ratO.le (m y z 242 4) (ratR.add (ratR.add v2 v2) v2) := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (an (an (q 251 4) (q 251 4)) (q 242 4)) (by
    generalize m y z 242 4 = a
    generalize m y z 251 4 = b
    lib_ring)) cv
  have Kc0 : ratO.le ratR.zero (ratR.add Kc (m y z 223 4)) := an PivRan.kc_nn (q 223 4)
  have A0 : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR G2) (cN ratR G2)) (ratR.add Kc (m y z 223 4)))) (ratR.mul (ratR.mul (Kd p T2.v (m y z 223 4) c) (ratR.add (Kd p T2.v (m y z 223 4) c) (Ka p (m y z 223 4)))) (ratR.add Kc (m y z 223 4)))) (cN ratR G2)) :=
    mn (mn (mn (an o1 o1) (mn (mn (cn _) (cn _)) Kc0)) (mn (mn C0 (an C0 k0)) Kc0)) (cn _)
  have cp0 : ∀ k, ratO.le ratR.one (cp (m y z 9 0) k) := fun k => by
    induction k with
    | zero => exact ratO.le_refl _
    | succ k ih =>
      refine ratO.le_trans _ _ _ ih ?_
      show ratO.le _ (ratR.mul (ratR.add ratR.one (ratR.add (m y z 9 0) (m y z 9 0))) (cp (m y z 9 0) k))
      refine of_cert ratR ratO _ _ _ (mn (an (q 9 0) (q 9 0)) (ratO.le_trans _ _ _ o1 ih)) ?_
      generalize cp (m y z 9 0) k = x
      generalize m y z 9 0 = a
      lib_ring
  obtain ⟨hf, hf0⟩ := RatPick.inv 2 (by decide)
  rw [c2e] at hf hf0
  generalize invQ (ratR.add ratR.one ratR.one) = hh2 at hf hf0
  have hR1 : ratR.add (ratR.mul hh2 (pl S1 S.b)) (ratR.mul hh2 (pl S1 S.b)) = pl S1 S.b := by
    refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) hh2) (pl S1 S.b)) ?_ (by rw [hf, ratR.one_mul])
    generalize pl S1 S.b = x
    lib_ring
  have c1' := cp0 ((T2.b + S2.b) * (M + 1) + 1)
  generalize hA : ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR G2) (cN ratR G2)) (ratR.add Kc (m y z 223 4)))) (ratR.mul (ratR.mul (Kd p T2.v (m y z 223 4) c) (ratR.add (Kd p T2.v (m y z 223 4) c) (Ka p (m y z 223 4)))) (ratR.add Kc (m y z 223 4)))) (cN ratR G2) = A at A0
  have X1 : ratO.le ratR.one (ratR.mul (ratR.add ratR.one A) (ratR.mul (cp (m y z 9 0) ((T2.b + S2.b) * (M + 1) + 1)) ratR.one)) := by
    generalize cp (m y z 9 0) ((T2.b + S2.b) * (M + 1) + 1) = x at c1'
    exact of_cert ratR ratO _ _ _ (an (sb c1') (mn A0 (ratO.le_trans _ _ _ o1 c1'))) (by lib_ring)
  have Dp := HomPos.pos_ge _ X1
  have eD := LibRat.mul_invQ _ Dp.2
  have D0 : ratO.le ratR.zero (invQ (ratR.mul (ratR.add ratR.one A) (ratR.mul (cp (m y z 9 0) ((T2.b + S2.b) * (M + 1) + 1)) ratR.one))) := by
    generalize invQ (ratR.mul (ratR.add ratR.one A) (ratR.mul (cp (m y z 9 0) ((T2.b + S2.b) * (M + 1) + 1)) ratR.one)) = u at eD
    have eD' : ratR.mul (ratR.mul (ratR.add ratR.one A) (ratR.mul (cp (m y z 9 0) ((T2.b + S2.b) * (M + 1) + 1)) ratR.one)) u = ratR.one := eD
    refine ratO.le_trans _ _ _ (mn Dp.1 (TwistGap.sq0 ratR ratO u)) (R2aAbs.leq ratR ratO _ _ ?_)
    rw [← ratR.mul_assoc, eD', ratR.one_mul]
  have N := LatNum.lat S S2 wq lq Dq wp w1 hinv hx W E t n y z hy hz y0 z0 z1 yb hW h1 h2 t1 ht hn hb b1 hb2 io i0 R R0 hR M hM hM2 lo hl hP hP2 hc hc2 B (m y z 9 0) hB (q 9 0) n0 P K' K2 K2' hK hS hKB hn0 hK2 hKB2 hr2 hq2
    nt ns qt qs hqt hqs L hN hNs hc1 hc2' hc10 hc20 G G2 r (Nat.le_of_eq er) eG h v v2 S1 g2 ev ev2 gX s1 s0 glo ghi (ha wq lq Dq wp w1 hinv (Nat.le_trans (Nat.le_add_right _ _) hkk))
    (ratR.mul (Ka p (m y z 223 4)) (Ka p (m y z 223 4))) (ratR.add ratR.one A) (an o1 A0) (mn k0 k0) (fun w0 w1 w2 w3 k0 k1 k2 k3 => by
      obtain ⟨E', E2, x1, x2, x3⟩ := HG0 w0 w1 w2 w3 k0 k1 k2 k3
      refine ⟨E', E2, x1, x2, fun E a1 a2 a3 a a2' a4 => ?_⟩
      have k := x3 E a1 a2 a3 (lo3 v2) G2 (of_cert ratR ratO _ _ _ (sb cv') (by
        unfold GridTwo.lo3
        lib_ring)) (by
        rw [g2]
        exact cv') (lo3 v) G a a2' a4
      have j0 : ratO.le ratR.zero (JJ (J1 G2) (T2.b + S2.b) (Wi io M h (lo3 v2) (pvs (T2.b + S2.b) E2) a2' (T2.b + S2.b))) := CellFull.jnn G2 (T2.b + S2.b) _ (fun r => PivGrid.wi_nn io M h (lo3 v2) _ a2' (T2.b + S2.b) r)
      rw [← hA]
      refine ratO.le_trans _ _ _ k (of_cert ratR ratO _ _ _ j0 ?_)
      generalize JJ (J1 G2) (T2.b + S2.b) (Wi io M h (lo3 v2) (pvs (T2.b + S2.b) E2) a2' (T2.b + S2.b)) = x
      generalize Kd p T2.v (m y z 223 4) c = d
      generalize Ka p (m y z 223 4) = a
      generalize m y z 223 4 = u
      generalize Kc = kc
      generalize cN ratR G2 = q
      lib_ring)
    (invQ (ratR.mul (ratR.add ratR.one A) (ratR.mul (cp (m y z 9 0) ((T2.b + S2.b) * (M + 1) + 1)) ratR.one))) D0 ((ratR.mul_comm _ _).trans eD) hkk hkl dln (ratR.mul hh2 (pl S1 S.b)) hR1
  obtain ⟨e, e0, e1, fin⟩ := N
  refine ⟨G, G2, r, h, S1, ratR.mul hh2 (pl S1 S.b), invQ (ratR.mul (ratR.add ratR.one A) (ratR.mul (cp (m y z 9 0) ((T2.b + S2.b) * (M + 1) + 1)) ratR.one)), e, er, eG, hh, ?_, s1, hR1, ha wq lq Dq wp w1 hinv (Nat.le_trans (Nat.le_add_right _ _) hkk), ?_, D0, e0, e1, fin⟩
  · have a : ratR.mul (cN ratR G2) h = ratR.add (ratR.add (ratR.add v2 v2) v2) (ratR.add (ratR.add v2 v2) v2) := by
      refine Eq.trans (b := ratR.add (ratR.add (lo3 v2) (ratR.mul (cN ratR G2) h)) (ratR.add (ratR.add v2 v2) v2)) ?_ (by rw [g2])
      unfold GridTwo.lo3
      generalize ratR.mul (cN ratR G2) h = x
      lib_ring
    rw [a, ev2, show (144 : Nat) = 2 * 3 * 24 from rfl, cm, cm, c2e, ErrNum.c3e]
    generalize cN ratR 24 = k
    lib_ring
  · rw [hA]
    exact (ratR.mul_comm _ _).trans eD
end

end LatGau
#print axioms LatGau.m_pos
#print axioms LatGau.r_low
#print axioms LatGau.ge2
#print axioms LatGau.x_n
#print axioms LatGau.lat
