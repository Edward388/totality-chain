/-
  ym/LenLin — T45, MK-start: the gain of one product of a two-slope list needs a length linear in 1/(1−pS) only.
  ym/TwoSlopeGen.all_gen gives a gain and a length L1 that are only known to exist.  The Wilson list lies below a heat list up to a
  length of the order 1/(1−pS) times a logarithm, so L1 must be known.  With the explicit gain of ym/HeatExp and the Gaussian tail of
  ym/TailGauss:
    pw_half    P^n ≤ (1/2)^32 when n (1−P) ≥ 2³²
    low_lin    the rows m ≤ n1 for 19/20 ≤ P ≤ pS from L ≥ 2 n1 + 5n + 13 on
    all_lin    **there is one number C0 such that, whenever n (1−pS) ≥ 2³², some μ > 0 serves all b ≤ 1, 0 < P ≤ min(b, pS),
               L ≥ 16 n + C0, N ≥ L and all rows m: (1 + μ)(m+1) A_{m+1} ≤ (m+2) t_m A_m**
  Hypothesis on the ordered field: Archimedean (only for C0).  Lean 4 core only, no axioms.
-/
import ym.TailGauss
import ym.HeatExp

namespace LenLin

open YMChain LinkIntegral SU2Char HeatR HeatPair MKDecFlow MKHalf MKSplit HeatHalfJoin HeatLowPf TwoParent
open TwoSlopeTail (rT_low)
open TwoSlopeLow (dbl_mono dbl_nn d4 head uu uu_nn row_cert co_dbl)
open TwoSlopeSmall (uu_bdP)
open TwoSlopeGen (co_nn tail_list)
open TailGauss (tail_gauss uu_gauss small_lin)

def rest (m n z : Nat) : Nat := 7 * (m * m) + 8 * (m * (n + z)) + 4 * (n * z) + 2 * (z * z) + 16 * m + 11 * (n + z) + 7

theorem expo (m n z : Nat) : 2 * ((2 * m + (n + z) + 2) * (2 * m + (n + z) + 3)) + (2 * m + (n + z) + 3)
    = (2 * m + 3) + ((m + 2) * (m + 2) + 1 + (n * n + n * n + rest m n z)) := by
  unfold rest
  lib_nat

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

section half
variable (h : R) (hh : O.le K.zero h) (eh : K.add h h = K.one)

include eh in
theorem two_h : K.mul (cN K 2) h = K.one := by
  rw [← eh]
  show K.mul (K.add K.one (K.add K.one K.zero)) h = _
  lib_ring

include h1 hh eh in
theorem pw_half (P : R) (hP : O.le K.zero P) (P1 : O.le P K.one) (n : Nat)
    (hK : O.le (cN K (2 ^ (16 + 16))) (K.mul (cN K n) (K.add K.one (K.neg P)))) : O.le (pwR K P n) (pwR K h (16 + 16)) := by
  have g := VTailEv.geo K O h1 P hP P1 n
  have p := ThetaDup5.pw_nn K O P hP h1 n
  have hn := ThetaDup5.pw_nn K O h hh h1 (16 + 16)
  have e : K.mul (cN K (2 ^ (16 + 16))) (pwR K h (16 + 16)) = K.one := by
    rw [UpperRat.pw_c, ← GKS2.pwR_mul, two_h K h eh]
    exact LinkIntegral.pw_one' K _
  have z1 : O.le (K.mul (cN K (2 ^ (16 + 16))) (pwR K P n)) K.one := by
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ g) p)
      (O.mul_nonneg _ _ p (UVRec.to_sub K O _ _ hK))) ?_
    generalize pwR K P n = x
    generalize cN K (2 ^ (16 + 16)) = y
    generalize cN K n = z
    lib_ring
  refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hn (UVRec.to_sub K O _ _ z1)) ?_
  generalize pwR K h (16 + 16) = y at e ⊢
  generalize cN K (2 ^ (16 + 16)) = x at e ⊢
  generalize pwR K P n = q
  have z : K.mul q (K.add K.one (K.neg (K.mul x y))) = K.zero := by rw [e]; lib_ring
  refine Eq.trans (b := K.add (K.mul y (K.add K.one (K.neg (K.mul x q)))) (K.neg (K.mul q (K.add K.one (K.neg (K.mul x y)))))) (by lib_ring) (by rw [z]; lib_ring)

include h1 h10 hh eh in
/-- the two factors P^(n²) pay for d4(P) and for the gain -/
theorem pay (P : R) (hP : O.le K.zero P) (P1 : O.le P K.one) (n : Nat) (n1 : 1 ≤ n)
    (hK : O.le (cN K (2 ^ (16 + 16))) (K.mul (cN K n) (K.add K.one (K.neg P)))) :
    O.le (K.mul (cN K 2) (K.mul (pwR K P (n * n)) (pwR K P (n * n)))) (K.mul (d4 K P) (K.mul (K.mul h (pwR K h (11 * n))) (pwR K h 4))) := by
  have hle : O.le h K.one := UVRec.of_cert K O _ _ _ hh (by rw [← eh]; lib_ring)
  have p := ThetaDup5.pw_nn K O P hP h1 (n * n)
  have a : O.le (pwR K P (n * n)) (d4 K P) := by
    have g := WindowLin.gauss_tail K O h1 h10 P hP P1 16 n 1 (LevelPick.one_pw 2 (by decide) 16) hK
    rw [WindowLin.pw4, SU2CharExp.cN_one, K.one_mul] at g
    refine O.le_trans _ _ _ ?_ g
    have o := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 1 (256 * ((n + 1) * (n + 1) * ((n + 1) * (n + 1))))
      (Nat.mul_le_mul (show 1 ≤ 256 by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (Nat.succ_le_succ (Nat.zero_le n)))
        (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (Nat.succ_le_succ (Nat.zero_le n)))))) p
    rw [SU2CharExp.cN_one, K.one_mul] at o
    exact o
  have b : O.le (pwR K P (n * n)) (pwR K h (11 * n + 6)) := by
    have t := TuranAll.pw_mono K O h1 _ _ (ThetaDup5.pw_nn K O P hP h1 n) (pw_half K O h1 h hh eh P hP P1 n hK) n
    rw [WindowLin.pw_pw, WindowLin.pw_pw] at t
    refine O.le_trans _ _ _ t (ConeBound.pw_anti K O h1 h hh hle _ _ ?_)
    rw [show (16 + 16) * n = 11 * n + (6 * n + 15 * n) by lib_nat]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left 6 n1) (Nat.le_add_right _ _)) _
  have m := MKDecFlow.mul_mono K O _ _ _ _ p (O.le_trans _ _ _ p b) a b
  refine O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 2) m) (R2aAbs.leq K O _ _ ?_)
  rw [show 11 * n + 6 = 11 * n + 4 + 1 + 1 by rfl]
  show K.mul (cN K 2) (K.mul (d4 K P) (K.mul (K.mul (pwR K h (11 * n + 4)) h) h)) = _
  rw [GKS.pwR_add, show ∀ t a b c : R, K.mul t (K.mul a (K.mul (K.mul b c) c)) = K.mul (K.mul t c) (K.mul a (K.mul b c)) from fun t a b c => by lib_ring,
    two_h K h eh]
  lib_ring

include h1 h10 hh eh in
/-- **the rows m ≤ n1 for 19/20 ≤ P ≤ pS** -/
theorem low_lin (F : OField.OF K O) (pS : R) (hd : YMChain.Pos K O (K.add K.one (K.neg pS))) (n n1 : Nat)
    (hK : O.le (cN K (2 ^ (16 + 16))) (K.mul (cN K n) (K.add K.one (K.neg pS)))) (h01 : 1 ≤ n) :
    ∀ bb P L m N, O.le bb K.one → O.le P bb → O.le (cN K 19) (K.mul (cN K 20) P) → O.le P pS → 2 * n1 + 5 * n + 13 ≤ L → L ≤ N → m ≤ n1 →
      O.le (K.mul (K.mul (K.add K.one (K.mul h (pwR K h (11 * n)))) (cN K (m + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (m + 1)))
        (K.mul (K.mul (cN K (m + 2)) (rT K (K.mul bb bb) L P m)) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) m)) := by
  intro bb P L m N hb1 hPB h19 hPP hL hN hm
  have c := fun k => B2Box.cN_nn K O h1 k
  have p20 := B2Box.pos_succ K O h1 h10 19
  have hP : O.le K.zero P := B2Box.nn_cancel K O _ _ p20 (O.le_trans _ _ _ (c 19) h19)
  have P1 := O.le_trans _ _ _ hPB hb1
  have hdP := VThUni.sub_pos K O P pS hPP hd
  have hKP : O.le (cN K (2 ^ (16 + 16))) (K.mul (cN K n) (K.add K.one (K.neg P))) :=
    O.le_trans _ _ _ hK (N0CellC.mul_le_l K O _ _ _ (c n) (UVRec.of_cert K O _ _ _ (UVRec.to_sub K O _ _ hPP) (by lib_ring)))
  obtain ⟨t, ht⟩ := VQChunk.le_ex hL
  obtain ⟨s, hs⟩ := VQChunk.le_ex hm
  have hL' : L = 2 * m + (n + (4 * n + 12 + 2 * s + t)) + 1 := by rw [ht, hs]; lib_nat
  have w30 : 4 * n + 12 ≤ 4 * n + 12 + 2 * s + t := by
    rw [show 4 * n + 12 + 2 * s + t = 4 * n + 12 + (2 * s + t) by lib_nat]
    exact Nat.le_add_right _ _
  generalize 4 * n + 12 + 2 * s + t = z0 at hL' w30
  generalize hN0 : 2 * m + (n + z0) = N0 at hL'
  subst hL'
  obtain ⟨d, hdN⟩ := VQChunk.le_ex hN
  have eN : N + 3 = N0 + 3 + (d + 1) := by rw [hdN]; lib_nat
  have JS : 5 * n + 15 ≤ N0 + 3 := by
    rw [← hN0, show 2 * m + (n + z0) + 3 = n + z0 + 3 + 2 * m by lib_nat]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    rw [show 5 * n + 15 = n + (4 * n + 12) + 3 by lib_nat]
    exact Nat.add_le_add_right (Nat.add_le_add_left w30 n) 3
  have mN : m ≤ N0 := by
    rw [← hN0, show 2 * m + (n + z0) = m + (m + (n + z0)) by lib_nat]
    exact Nat.le_add_right _ _
  have yn : ∀ j, O.le K.zero (yy K (uu K bb P (N0 + 1)) j) := fun j => O.mul_nonneg _ _ (c _) (uu_nn K O h1 bb P (N0 + 1) hP hPB hb1 j)
  have yb : ∀ j, O.le (yy K (uu K bb P (N0 + 1)) j) (K.mul (cN K (j + 1)) (pwR K P (2 * j))) := fun j =>
    N0CellC.mul_le_l K O _ _ _ (c _) (uu_bdP K O h1 bb P (N0 + 1) hP hPB hb1 j)
  have yc : ∀ i, O.le (yy K (uu K bb P (N0 + 1)) (N0 + 3 + i))
      (K.mul (pwR K P (2 * ((N0 + 2) * (N0 + 3)))) (K.mul (cN K (N0 + 3 + i + 1)) (pwR K P (2 * (N0 + 3 + i))))) := fun i => by
    have g := uu_gauss K O h1 bb P (N0 + 1) hP hPB hb1 (i + 1)
    rw [show N0 + 1 + 1 + (i + 1) = N0 + 3 + i by lib_nat] at g
    refine O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (c _) g) (R2aAbs.leq K O _ _ ?_)
    show K.mul _ (K.mul (pwR K P (2 * ((N0 + 2) * (N0 + 3)))) _) = _
    lib_ring
  have C0n := ThetaDup5.pw_nn K O P hP h1 (2 * ((N0 + 2) * (N0 + 3)))
  have hr := HeatExp.row_exp K O h1 h10 F h hh eh P h19 hdP n hKP (N0 + 3) JS m
  have tl := tail_gauss K O h1 _ yn P hP P1 yb (m + 1) (N0 + 3) _ C0n yc (d + 1)
  have mn := dbl_mono K O h1 _ yn m (N0 + 3) (d + 1)
  have A0n := dbl_nn K O h1 _ yn m (N0 + 3 + (d + 1))
  have Hn := dbl_nn K O h1 _ yn m (N0 + 3)
  rw [head] at tl mn Hn
  rw [co_dbl, co_dbl, eN, rT_low K (K.mul bb bb) P (N0 + 1) m (Nat.le_trans mN (Nat.le_succ _))]
  unfold HeatUni.RowE at hr
  have hle : O.le h K.one := UVRec.of_cert K O _ _ _ hh (by rw [← eh]; lib_ring)
  have eμ : K.mul (cN K 2) (K.mul h (pwR K h (11 * n))) = pwR K h (11 * n) := by
    rw [show K.mul (cN K 2) (K.mul h (pwR K h (11 * n))) = K.mul (K.mul (cN K 2) h) (pwR K h (11 * n)) by lib_ring, two_h K h eh, K.one_mul]
  have ε1 := Tail.pw_le_one K O h1 h hh hle (11 * n)
  rw [← eμ] at hr ε1
  have hμ := O.mul_nonneg _ _ hh (ThetaDup5.pw_nn K O h hh h1 (11 * n))
  have pw := ThetaDup5.pw_nn K O P hP h1 (2 * m + 3)
  have pw' := ThetaDup5.pw_nn K O P hP h1 ((m + 2) * (m + 2) + 1)
  have h4 := ThetaDup5.pw_nn K O h hh h1 4
  have dd := B2Box.pos_mul K O _ _ hdP hdP
  have hd4 : YMChain.Pos K O (d4 K P) := B2Box.pos_mul K O _ _ dd dd
  have e16 : K.mul (cN K 16) (pwR K h 4) = K.one := by
    rw [show cN K 16 = cN K (2 ^ 4) from rfl, UpperRat.pw_c, ← GKS2.pwR_mul, two_h K h eh]
    exact LinkIntegral.pw_one' K _
  refine row_cert K O h1 (K.mul h (pwR K h (11 * n))) (K.mul (pwR K P (2 * m + 3)) (K.mul (pwR K P ((m + 2) * (m + 2) + 1)) (pwR K h 4))) _ _ _ _ _ m hμ pw
    (UVRec.to_sub K O _ _ ε1) ?_ hr mn ?_ A0n
  · -- 2 C P^S ≤ d4(P) μ e
    have hr0 := ThetaDup5.pw_nn K O P hP h1 (rest m n z0)
    have hr1 := Tail.pw_le_one K O h1 P hP P1 (rest m n z0)
    have q2 := ThetaDup5.pw_nn K O P hP h1 (n * n)
    have py := pay K O h1 h10 h hh eh P hP P1 n h01 hKP
    have pp := O.mul_nonneg _ _ pw pw'
    have a1 := O.mul_nonneg _ _ pp (UVRec.to_sub K O _ _ py)
    have a2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pp (O.mul_nonneg _ _ (c 2) (O.mul_nonneg _ _ q2 q2))) (UVRec.to_sub K O _ _ hr1)
    have key : O.le (K.mul (cN K 2) (K.mul (pwR K P (2 * ((N0 + 2) * (N0 + 3)))) (pwR K P (N0 + 3))))
        (K.mul (d4 K P) (K.mul (K.mul h (pwR K h (11 * n))) (K.mul (pwR K P (2 * m + 3)) (K.mul (pwR K P ((m + 2) * (m + 2) + 1)) (pwR K h 4))))) := by
      rw [← GKS.pwR_add K P (2 * ((N0 + 2) * (N0 + 3))) (N0 + 3), ← hN0, expo m n z0, GKS.pwR_add K P (2 * m + 3), GKS.pwR_add K P ((m + 2) * (m + 2) + 1),
        GKS.pwR_add K P (n * n + n * n), GKS.pwR_add K P (n * n)]
      refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a1 a2) ?_
      generalize pwR K P (rest m n z0) = x1
      generalize pwR K P (n * n) = x2
      generalize pwR K P ((m + 2) * (m + 2) + 1) = x3
      generalize pwR K P (2 * m + 3) = x4
      generalize pwR K h (11 * n) = x5
      generalize pwR K h 4 = x6
      generalize d4 K P = x7
      generalize cN K 2 = x8
      lib_ring
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (d4 K P) _ hd4
    have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) C0n) (ThetaDup5.pw_nn K O P hP h1 (N0 + 3 + (d + 1)))
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ tl) (UVRec.to_sub K O _ _ key)) w) (R2aAbs.leq K O _ _ ?_)
    generalize K.mul (pwR K P (2 * m + 3)) (K.mul (pwR K P ((m + 2) * (m + 2) + 1)) (pwR K h 4)) = e
    generalize K.mul h (pwR K h (11 * n)) = μ
    generalize pwR K P (N0 + 3 + (d + 1)) = p1
    generalize pwR K P (N0 + 3) = p0
    generalize pwR K P (2 * ((N0 + 2) * (N0 + 3))) = cc
    generalize dbl K (yy K (uu K bb P (N0 + 1))) (N0 + 3 + (d + 1)) (m + 1) = x
    generalize hc K P (N0 + 3) (m + 1) = z
    generalize d4 K P = δ
    generalize cN K 2 = t2
    lib_ring
  · -- h⁴ P^((m+2)²+1) ≤ h⁴ cc = h⁴ kp hc ≤ hc
    have cl := HeatExp.cc_low K O h1 P hP P1 m (N0 + 3) (Nat.succ_le_succ (Nat.le_trans mN (Nat.le_add_right N0 2)))
    rw [cc_hc] at cl
    have kp1 : O.le (kp K P) (cN K 16) := by
      have pp := mul_le_one K O h1 _ _ hP P1 P1
      have p2 := Tail.pw_le_one K O h1 (K.mul P P) (O.mul_nonneg _ _ hP hP) pp 2
      have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 4) (c 4)) (UVRec.to_sub K O _ _ p2)
      refine UVRec.of_cert K O _ _ _ a ?_
      rw [show cN K 16 = K.mul (cN K 4) (cN K 4) from SU2CharExp.cN_mul K 4 4]
      unfold kp
      generalize cN K 4 = f
      lib_ring
    have m1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pw h4) (UVRec.to_sub K O _ _ cl)
    have m2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ pw h4) Hn) (UVRec.to_sub K O _ _ kp1)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ m1 m2) ?_
    generalize pwR K P (2 * m + 3) = u
    generalize pwR K P ((m + 2) * (m + 2) + 1) = v
    generalize hc K P (N0 + 3) m = z
    generalize kp K P = κ
    generalize pwR K h 4 = q at e16 ⊢
    generalize cN K 16 = f at e16 ⊢
    have y : K.mul (K.mul u z) (K.add K.one (K.neg (K.mul f q))) = K.zero := by rw [e16]; lib_ring
    refine Eq.trans (b := K.add (K.add (K.mul (K.mul u q) (K.add (K.mul κ z) (K.neg v))) (K.mul (K.mul (K.mul u q) z) (K.add f (K.neg κ))))
      (K.mul (K.mul u z) (K.add K.one (K.neg (K.mul f q))))) (by lib_ring) (by rw [y]; lib_ring)

end half

include h1 h10 in
/-- the large rows, with M (1−pS) ≥ 8 and B μ ≥ 1, 2μ = 1 − pS -/
theorem tail_lin (F : OField.OF K O) (pS μ : R) (hP0 : O.le K.zero pS) (hd : YMChain.Pos K O (K.add K.one (K.neg pS))) (hμ : YMChain.Pos K O μ)
    (eμ : K.mul (cN K 2) μ = K.add K.one (K.neg pS)) (B M : Nat) (hB : O.le K.one (K.mul (cN K B) μ))
    (hM : O.le (cN K 8) (K.mul (cN K M) (K.add K.one (K.neg pS)))) :
    ∀ bb P L n N, O.le bb K.one → YMChain.Pos K O P → O.le P bb → O.le P pS → M + B ≤ L → M + B + B ≤ n →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul bb bb) L P n)) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) n)) := by
  have hP1 : O.le pS K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have e2 : K.add μ μ = K.add K.one (K.neg pS) := by
    rw [← eμ]
    unfold cN
    ring_z
  have eP : pS = K.add K.one (K.neg (K.add μ μ)) := by
    rw [e2]
    lib_ring
  have m1 : O.le μ K.one := by
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ hP0 hμ.1) ?_
    rw [eP]
    lib_ring
  intro bb P L n N hb1 hP hPB hPP hL hn
  refine tail_list K O F h1 h10 bb pS P μ B M L n hP hPB hPP hb1 hμ.1 ?_ ?_ hL hn N
  · have a := UVRec.to_sub K O _ _ hB
    have b := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (B + 1)) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (O.mul_nonneg _ _ hμ.1 hμ.1))
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ a b) hμ.1) ?_
    rw [eP, show cN K (B + 1) = K.add K.one (cN K B) from rfl]
    generalize cN K B = q
    unfold cN
    ring_z
  · have i := N0Box.pw_inv K O h1 pS hP0 hP1 (2 * M + 3)
    have w := ThetaDup5.pw_nn K O pS hP0 h1 (2 * M + 3)
    have c := O.mul_nonneg _ _ w (UVRec.to_sub K O _ _ hM)
    have d := O.mul_nonneg _ _ w (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (M + 3)) hd.1)
    have e := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) w) (UVRec.to_sub K O _ _ m1)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ i) c) (UVRec.nn_add K O _ _ d e)) w) ?_
    rw [show 2 * M + 3 = M + (M + 3) by lib_nat, SU2Char.cN_add K M (M + 3)]
    generalize pwR K pS (M + (M + 3)) = v
    generalize cN K M = a
    generalize cN K (M + 3) = b
    unfold cN
    ring_z



include h1 h10 in
/-- **every row, from a length linear in 1/(1 − pS)** -/
theorem all_lin (F : OField.OF K O) (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) :
    ∃ C0 : Nat, ∀ (pS : R) (n : Nat), O.le K.zero pS → YMChain.Pos K O (K.add K.one (K.neg pS)) →
      O.le (cN K (2 ^ (16 + 16))) (K.mul (cN K n) (K.add K.one (K.neg pS))) → ∃ μ, YMChain.Pos K O μ ∧
      ∀ bb P L m N, O.le bb K.one → YMChain.Pos K O P → O.le P bb → O.le P pS → 16 * n + C0 ≤ L → L ≤ N →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (m + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (m + 1)))
        (K.mul (K.mul (cN K (m + 2)) (rT K (K.mul bb bb) L P m)) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) m)) := by
  obtain ⟨μ2, C0, hμ2, H2⟩ := small_lin K O F h1 h10 harch
  refine ⟨C0, fun pS n hS0 hd hK => ?_⟩
  have p1 : YMChain.Pos K O K.one := ⟨h1, h10⟩
  have p2 := B2Box.pos_succ K O h1 h10 1
  obtain ⟨h, hh, e2⟩ := pdiv K O h10 F K.one (cN K 2) p1 p2
  have eh : K.add h h = K.one := by
    rw [← e2]
    show _ = K.mul (K.add K.one (K.add K.one K.zero)) h
    lib_ring
  obtain ⟨μ1, hμ1, e1⟩ := pdiv K O h10 F _ (cN K 2) hd p2
  have nbig : 2 ^ (16 + 16) ≤ n := by
    refine UpperRat.reflect K O h1 h10 _ _ (O.le_trans _ _ _ hK ?_)
    exact UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 n) hS0) (by lib_ring)
  have n13 : 13 ≤ n := Nat.le_trans (by decide) nbig
  have n1 : 1 ≤ n := Nat.le_trans (by decide) n13
  have H1 := tail_lin K O h1 h10 F pS μ1 hS0 hd hμ1 e1 (2 * n) n (by
      rw [show 2 * n = n * 2 by lib_nat, SU2CharExp.cN_mul, show K.mul (K.mul (cN K n) (cN K 2)) μ1 = K.mul (cN K n) (K.mul (cN K 2) μ1) by lib_ring, e1]
      have z := GaussMom.cN_mono K O h1 1 (2 ^ (16 + 16)) (by decide)
      rw [SU2CharExp.cN_one] at z
      exact O.le_trans _ _ _ z hK)
    (O.le_trans _ _ _ (GaussMom.cN_mono K O h1 8 (2 ^ (16 + 16)) (by decide)) hK)
  have H3 := low_lin K O h1 h10 h hh.1 eh F pS hd n (5 * n) hK n1
  have hμ3 := B2Box.pos_mul K O _ _ hh (VLrSeq.pos_pwR K O h1 h10 h hh (11 * n))
  obtain ⟨μ4, hμ4, a4, b4⟩ := pmin K O _ _ hμ1 hμ2
  obtain ⟨μ, hμ, a, b⟩ := pmin K O _ _ hμ4 hμ3
  refine ⟨μ, hμ, fun bb P L m N hb1 hP hPB hPP hL hN => ?_⟩
  have An := co_nn K O h1 bb hb1 P L N (m + 1) hP.1 hPB
  have wk : ∀ ν, O.le μ ν → O.le (K.mul (K.mul (K.add K.one μ) (cN K (m + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (m + 1)))
      (K.mul (K.mul (K.add K.one ν) (cN K (m + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (m + 1))) := fun ν h =>
    UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (UVRec.to_sub K O _ _ h) (B2Box.cN_nn K O h1 (m + 1))) An) (by lib_ring)
  have l1 : 3 * n ≤ L := Nat.le_trans (Nat.le_trans (Nat.mul_le_mul (show 3 ≤ 16 by decide) (Nat.le_refl n)) (Nat.le_add_right _ _)) hL
  have l2 : 2 * (5 * n) + C0 ≤ L := by
    refine Nat.le_trans (Nat.add_le_add_right ?_ C0) hL
    rw [show 16 * n = 2 * (5 * n) + 6 * n by lib_nat]
    exact Nat.le_add_right _ _
  have l3 : 2 * (5 * n) + 5 * n + 13 ≤ L := by
    refine Nat.le_trans (Nat.add_le_add_left n13 _) (Nat.le_trans ?_ hL)
    rw [show 2 * (5 * n) + 5 * n + n = 16 * n by lib_nat]
    exact Nat.le_add_right _ _
  cases Nat.lt_or_ge m (5 * n) with
  | inr g => exact O.le_trans _ _ _ (wk μ1 (O.le_trans _ _ _ a a4)) (H1 bb P L m N hb1 hP hPB hPP (by rw [show n + 2 * n = 3 * n by lib_nat]; exact l1)
      (by rw [show n + 2 * n + 2 * n = 5 * n by lib_nat]; exact g))
  | inl g =>
    cases O.le_total (cN K 19) (K.mul (cN K 20) P) with
    | inl h19 => exact O.le_trans _ _ _ (wk _ b) (H3 bb P L m N hb1 hPB h19 hPP l3 hN (Nat.le_of_lt g))
    | inr h19 => exact O.le_trans _ _ _ (wk μ2 (O.le_trans _ _ _ a b4)) (H2 (5 * n) bb P L m N hb1 hP h19 hPB l2 hN (Nat.le_of_lt g))

end LenLin

#print axioms LenLin.pw_half
#print axioms LenLin.pay
#print axioms LenLin.low_lin
#print axioms LenLin.tail_lin
#print axioms LenLin.all_lin
