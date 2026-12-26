/-
  ym/HeatHalfMu — T45, MK-dec step M7 (large n): the heat-lr inequality with a fixed gain, at every truncation length.
  If 0 ≤ μ ≤ 1 − Q and (n+1)(1 − Q − μ) ≥ 1, then
      (1 + μ)(n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L)      for every L.
  The groups of ym/HeatHalf and ym/HeatHalfBox keep a factor 1 + μ on the negative terms: the term n1(1 − v) − 1 ≥ 0 of the
  original proof absorbs μ n1 v because v ≤ Q ≤ 1.
    absorb              1 ≤ n1(1 − x − μ), v ≤ x ≤ 1 ⇒ 1 ≤ n1(1 − v − μ v)
    gInt, gEnd, g0      one group with the factor 1 + μ
    grpE … endO         the groups summed over the outer index at length L
    lr_halfE, lr_halfO  the inequality for even and odd n (4q² form)
  Lean 4 core only, no axioms.
-/
import ym.HeatHalfBox

namespace HeatHalfMu

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone
  HeatLRPair HeatLRPairG HeatHalfBox

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- (1 + μ)·n -/
def bm (μ : R) (n : Nat) : R := K.mul (K.add K.one μ) (cN K n)

theorem weaken (h1 : O.le K.zero K.one) (n : Nat) (u μ : R) (hμ : O.le K.zero μ)
    (hk : O.le K.one (K.mul (cN K n) (K.add u (K.neg μ)))) : O.le K.one (K.mul (cN K n) u) := by
  refine O.le_trans _ _ _ hk ?_
  apply ThetaLow.le_of_sub K O
  exact O.le_trans _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 n) hμ) (N0Close.le_eq K O _ _ (by lib_ring))

theorem absorb (n1 x v μ : R) (hn : O.le K.zero n1) (hv : O.le v x) (hx : O.le x K.one) (hμ : O.le K.zero μ)
    (hk : O.le K.one (K.mul n1 (K.add (K.add K.one (K.neg x)) (K.neg μ)))) :
    O.le K.one (K.mul n1 (K.add (K.add K.one (K.neg v)) (K.neg (K.mul μ v)))) := by
  refine O.le_trans _ _ _ hk ?_
  apply ThetaLow.le_of_sub K O
  have a := O.mul_nonneg _ _ hn (AltSum.le_sub K O _ _ hv)
  have b := O.mul_nonneg _ _ hn (O.mul_nonneg _ _ hμ (AltSum.le_sub K O _ _ (O.le_trans _ _ _ hv hx)))
  have s := O.add_le_add _ _ _ _ a b
  rw [K.zero_add] at s
  exact O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring))

theorem gInt (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x μ : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (n M e : Nat) (hn : e + 2 ≤ n) (hM : n + 2 ≤ M)
    (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg x)))
    (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg x)) (K.neg μ)))) :
    O.le K.zero (K.add (K.mul (cN K (n + 2)) (K.mul (pwR K x (2 * n + 3)) (K.add (wgt K x M e) (wgt K x M (e + 2)))))
      (K.neg (K.mul (bm K μ (n + 1)) (K.mul (cN K 2) (wgt K x (M + 1) (e + 1)))))) := by
  have hk0 : O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg x))) := weaken K O h1 _ _ _ hμ hk
  obtain ⟨i, hi⟩ := LibNatSub.le_ex hn
  obtain ⟨j, hj⟩ := LibNatSub.le_ex hM
  rw [PairNW.wgt_eq K x M e ((i + j + 4) * (2 * e + i + j + 4)) (by subst hj; subst hi; lib_nat),
    PairNW.wgt_eq K x M (e + 2) ((i + j + 2) * (2 * e + i + j + 6)) (by subst hj; subst hi; lib_nat),
    PairNW.wgt_eq K x (M + 1) (e + 1) ((i + j + 4) * (2 * e + i + j + 6)) (by subst hj; subst hi; lib_nat)]
  have p2 : pwR K x (M * M + (e + 2) * (e + 2))
      = K.mul (pwR K x (M * M + e * e)) (K.mul (pwR K x (2 * (e + 1))) (pwR K x (2 * (e + 1)))) := by
    rw [show M * M + (e + 2) * (e + 2) = M * M + e * e + (2 * (e + 1) + 2 * (e + 1)) by lib_nat,
      GKS.pwR_add K x (M * M + e * e), GKS.pwR_add K x (2 * (e + 1))]
  have p3 : pwR K x ((M + 1) * (M + 1) + (e + 1) * (e + 1))
      = K.mul (pwR K x (2 * n + 3)) (K.mul (pwR K x (M * M + e * e)) (K.mul (pwR K x (2 * j + 1)) (pwR K x (2 * (e + 1))))) := by
    rw [show (M + 1) * (M + 1) + (e + 1) * (e + 1) = 2 * n + 3 + (M * M + e * e + (2 * j + 1 + 2 * (e + 1))) by
        subst hj; lib_nat,
      GKS.pwR_add K x (2 * n + 3), GKS.pwR_add K x (M * M + e * e), GKS.pwR_add K x (2 * j + 1)]
  rw [p2, p3]
  -- nonnegative pieces
  have hu : O.le K.zero (K.add K.one (K.neg x)) := AltSum.le_sub K O _ _ hx1
  have hw0 := ThetaDup5.pw_nn K O x hx0 h1 (2 * (e + 1))
  have hP1 := ThetaDup5.pw_nn K O x hx0 h1 (2 * n + 3)
  have hP2 := ThetaDup5.pw_nn K O x hx0 h1 (M * M + e * e)
  have hwi := N0Box.pw_inv K O h1 x hx0 hx1 (2 * (e + 1))
  have hv := HeatHalf.v_le K O h1 x hx0 hx1 j
  have core : 2 * (n + 1) * ((i + j + 4) * (2 * e + i + j + 6))
      ≤ (n + 2) * ((i + j + 4) * (2 * e + i + j + 4) + (i + j + 2) * (2 * e + i + j + 6))
        + 8 * ((e + 1) * (e + 1)) + 2 * ((i + j + 4) * (2 * e + i + j + 6)) := by
    subst hi; lib_nat_le
  obtain ⟨Δ, hΔ⟩ := LibNatSub.le_ex core
  have hD : cN K Δ = K.add (cN K ((n + 2) * ((i + j + 4) * (2 * e + i + j + 4) + (i + j + 2) * (2 * e + i + j + 6))
        + 8 * ((e + 1) * (e + 1)) + 2 * ((i + j + 4) * (2 * e + i + j + 6))))
      (K.neg (cN K (2 * (n + 1) * ((i + j + 4) * (2 * e + i + j + 6))))) := by
    rw [hΔ, SU2Char.cN_add K]
    generalize cN K (2 * (n + 1) * ((i + j + 4) * (2 * e + i + j + 6))) = y; generalize cN K Δ = z; lib_ring
  have cn1 := SU2CharExp.cN_nn K O h1 (n + 1)
  have cn2 := SU2CharExp.cN_nn K O h1 (n + 2)
  have T1 : O.le K.zero (K.mul (K.mul (cN K (n + 2)) (cN K ((i + j + 2) * (2 * e + i + j + 6))))
      (K.mul (K.add K.one (K.neg (pwR K x (2 * (e + 1))))) (K.add K.one (K.neg (pwR K x (2 * (e + 1))))))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ cn2 (SU2CharExp.cN_nn K O h1 _)) (SecondRingStep.sq_nn K O _)
  have T2 : O.le K.zero (K.mul (K.mul (cN K 4) (K.mul (cN K (n + 2)) (cN K (e + 1))))
      (K.add K.one (K.neg (K.mul (pwR K x (2 * (e + 1))) (K.add K.one (K.mul (cN K (2 * (e + 1))) (K.add K.one (K.neg x)))))))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (O.mul_nonneg _ _ cn2 (SU2CharExp.cN_nn K O h1 _)))
      (AltSum.le_sub K O _ _ hwi)
  have hv0 := ThetaDup5.pw_nn K O x hx0 h1 (2 * j + 1)
  have hn1v := absorb K O (cN K (n + 1)) x (pwR K x (2 * j + 1)) μ cn1 hv hx1 hμ hk
  have T3 : O.le K.zero (K.mul (pwR K x (2 * (e + 1))) (K.mul (K.mul (cN K 2) (cN K ((i + j + 4) * (2 * e + i + j + 6))))
      (K.add (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg (pwR K x (2 * j + 1)))) (K.neg (K.mul μ (pwR K x (2 * j + 1)))))) (K.neg K.one)))) :=
    O.mul_nonneg _ _ hw0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (SU2CharExp.cN_nn K O h1 _))
      (AltSum.le_sub K O _ _ hn1v))
  have hn2u : O.le K.one (K.mul (cN K (n + 2)) (K.add K.one (K.neg x))) :=
    O.le_trans _ _ _ hk0 (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ (Nat.le_succ _)) hu)
  have T4 : O.le K.zero (K.mul (pwR K x (2 * (e + 1))) (K.mul (K.mul (cN K 8) (K.mul (cN K (e + 1)) (cN K (e + 1))))
      (K.add (K.mul (cN K (n + 2)) (K.add K.one (K.neg x))) (K.neg K.one)))) :=
    O.mul_nonneg _ _ hw0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8)
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))) (AltSum.le_sub K O _ _ hn2u))
  have T5 : O.le K.zero (K.mul (pwR K x (2 * (e + 1))) (cN K Δ)) :=
    O.mul_nonneg _ _ hw0 (SU2CharExp.cN_nn K O h1 _)
  have S := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ T1 T2) T3) T4) T5
  rw [K.zero_add, K.zero_add, K.zero_add, K.zero_add] at S
  have all := O.mul_nonneg _ _ (O.mul_nonneg _ _ hP1 hP2) S
  refine O.le_trans _ _ _ all (N0Close.le_eq K O _ _ ?_)
  rw [hD]
  unfold bm
  generalize pwR K x (2 * n + 3) = P1; generalize pwR K x (M * M + e * e) = P2
  generalize pwR K x (2 * (e + 1)) = w; generalize pwR K x (2 * j + 1) = v
  repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
  unfold SU2Char.cN
  ring_z

theorem gEnd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x μ : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (n M : Nat) (hM : n + 2 ≤ M)
    (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg x)))
    (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg x)) (K.neg μ)))) :
    O.le K.zero (K.add (K.mul (cN K (n + 2)) (K.mul (pwR K x (2 * n + 3)) (wgt K x M n)))
      (K.neg (K.mul (bm K μ (n + 1)) (K.mul (cN K 2) (wgt K x (M + 1) (n + 1)))))) := by
  obtain ⟨j, hj⟩ := LibNatSub.le_ex hM
  rw [PairNW.wgt_eq K x M n ((j + 2) * (2 * n + j + 2)) (by subst hj; lib_nat),
    PairNW.wgt_eq K x (M + 1) (n + 1) ((j + 2) * (2 * n + j + 4)) (by subst hj; lib_nat)]
  have p3 : pwR K x ((M + 1) * (M + 1) + (n + 1) * (n + 1))
      = K.mul (pwR K x (2 * n + 3)) (K.mul (pwR K x (M * M + n * n)) (pwR K x (2 * (n + 1) + (2 * j + 1)))) := by
    rw [show (M + 1) * (M + 1) + (n + 1) * (n + 1) = 2 * n + 3 + (M * M + n * n + (2 * (n + 1) + (2 * j + 1))) by
        subst hj; lib_nat,
      GKS.pwR_add K x (2 * n + 3), GKS.pwR_add K x (M * M + n * n)]
  rw [p3]
  have hu : O.le K.zero (K.add K.one (K.neg x)) := AltSum.le_sub K O _ _ hx1
  have hP1 := ThetaDup5.pw_nn K O x hx0 h1 (2 * n + 3)
  have hP2 := ThetaDup5.pw_nn K O x hx0 h1 (M * M + n * n)
  have hy0 := ThetaDup5.pw_nn K O x hx0 h1 (2 * (n + 1) + (2 * j + 1))
  have hyi := N0Box.pw_inv K O h1 x hx0 hx1 (2 * (n + 1) + (2 * j + 1))
  -- K'·u ≥ 2 + 3μ, so 3(1 + μ) y ≤ 1
  have hKu : O.le (K.add (cN K 2) (K.mul (cN K 3) μ)) (K.mul (cN K (2 * (n + 1) + (2 * j + 1))) (K.add K.one (K.neg x))) := by
    have a := AltSum.le_sub K O _ _ hk
    have b := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 n) hμ
    have c := AltSum.le_sub K O _ _ hμu
    have d := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (2 * j)) hu
    have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ a a) b) b) c) d
    rw [K.zero_add, K.zero_add, K.zero_add, K.zero_add, K.zero_add] at s
    apply ThetaLow.le_of_sub K O
    refine O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_)
    rw [SU2Char.cN_add K (2 * (n + 1)) (2 * j + 1), SU2CharExp.cN_mul K 2 (n + 1), show cN K (n + 1) = K.add K.one (cN K n) from rfl,
      show cN K (2 * j + 1) = K.add K.one (cN K (2 * j)) from rfl]
    generalize cN K n = p
    generalize cN K (2 * j) = q
    unfold SU2Char.cN
    ring_z
  have h3y : O.le (K.mul (cN K 3) (K.mul (K.add K.one μ) (pwR K x (2 * (n + 1) + (2 * j + 1))))) K.one := by
    refine O.le_trans _ _ _ ?_ hyi
    have := N0CellC.mul_le_l K O _ _ _ hy0 (O.add_le_add _ _ _ _ (O.le_refl K.one) hKu)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) this
    generalize pwR K x (2 * (n + 1) + (2 * j + 1)) = y
    unfold SU2Char.cN
    ring_z
  have core : 2 * (n + 1) * ((j + 2) * (2 * n + j + 4)) ≤ 3 * ((n + 2) * ((j + 2) * (2 * n + j + 2))) := by lib_nat_le
  have hc := SU2CharExp.cN_mono K O h1 _ _ core
  -- 3·[n2 a − 2 n1 b y] = 3 n2 a − 2 n1 b (3y) ≥ 3 n2 a − 2 n1 b ≥ 0
  have c5 := N0CellD.one_le_cN K O h1 3 (by decide)
  have inner : O.le K.zero (K.add (K.mul (cN K (n + 2)) (cN K ((j + 2) * (2 * n + j + 2))))
      (K.neg (K.mul (K.mul (bm K μ (n + 1)) (K.mul (cN K 2) (cN K ((j + 2) * (2 * n + j + 4)))))
        (pwR K x (2 * (n + 1) + (2 * j + 1)))))) := by
    apply O.pos_cancel _ _ (cN K 3) (O.le_trans _ _ _ h1 c5) (N0CellD.ne_of_one_le K O h1 h10 _ c5)
    have bnn : O.le K.zero (K.mul (cN K (n + 1)) (K.mul (cN K 2) (cN K ((j + 2) * (2 * n + j + 4))))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
    have s := N0CellC.mul_le_l K O _ _ _ bnn h3y
    have t := AltSum.le_sub K O _ _ hc
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (O.add_le_add _ _ _ _ t (AltSum.le_sub K O _ _ s))
      (N0Close.le_eq K O _ _ ?_))
    · generalize cN K 3 = c; lib_ring
    · unfold bm
      generalize pwR K x (2 * (n + 1) + (2 * j + 1)) = y
      repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
      unfold SU2Char.cN
      ring_z
  have all := O.mul_nonneg _ _ (O.mul_nonneg _ _ hP1 hP2) inner
  refine O.le_trans _ _ _ all (N0Close.le_eq K O _ _ ?_)
  generalize pwR K x (2 * n + 3) = P1; generalize pwR K x (M * M + n * n) = P2
  generalize pwR K x (2 * (n + 1) + (2 * j + 1)) = y
  generalize cN K (n + 2) = a; generalize bm K μ (n + 1) = b; generalize cN K 2 = c
  generalize cN K ((j + 2) * (2 * n + j + 2)) = A; generalize cN K ((j + 2) * (2 * n + j + 4)) = B
  lib_ring

theorem g0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x μ : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (n M : Nat) (hM : n + 2 ≤ M)
    (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg x)))
    (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg x)) (K.neg μ)))) :
    O.le K.zero (K.add (K.mul (cN K (n + 2)) (K.mul (pwR K x (2 * n + 3)) (wgt K x M 1)))
      (K.neg (K.mul (bm K μ (n + 1)) (wgt K x (M + 1) 0)))) := by
  obtain ⟨j, hj⟩ := LibNatSub.le_ex hM
  rw [PairNW.wgt_eq K x M 1 ((n + 1 + j) * (n + 3 + j)) (by subst hj; lib_nat),
    PairNW.wgt_eq K x (M + 1) 0 ((n + 3 + j) * (n + 3 + j)) (by subst hj; lib_nat)]
  have p3 : pwR K x ((M + 1) * (M + 1) + 0 * 0)
      = K.mul (pwR K x (2 * n + 3)) (K.mul (pwR K x (M * M + 1 * 1)) (pwR K x (2 * j + 1))) := by
    rw [show (M + 1) * (M + 1) + 0 * 0 = 2 * n + 3 + (M * M + 1 * 1 + (2 * j + 1)) by subst hj; lib_nat,
      GKS.pwR_add K x (2 * n + 3), GKS.pwR_add K x (M * M + 1 * 1)]
  rw [p3]
  have hu : O.le K.zero (K.add K.one (K.neg x)) := AltSum.le_sub K O _ _ hx1
  have hP1 := ThetaDup5.pw_nn K O x hx0 h1 (2 * n + 3)
  have hP2 := ThetaDup5.pw_nn K O x hx0 h1 (M * M + 1 * 1)
  have hv := HeatHalf.v_le K O h1 x hx0 hx1 j
  have core : (n + 1) * ((n + 3 + j) * (n + 3 + j)) ≤ (n + 2) * ((n + 1 + j) * (n + 3 + j)) + (n + 3 + j) * (n + 3 + j) := by
    lib_nat_le
  obtain ⟨Δ, hΔ⟩ := LibNatSub.le_ex core
  have hD : cN K Δ = K.add (cN K ((n + 2) * ((n + 1 + j) * (n + 3 + j)) + (n + 3 + j) * (n + 3 + j)))
      (K.neg (cN K ((n + 1) * ((n + 3 + j) * (n + 3 + j))))) := by
    rw [hΔ, SU2Char.cN_add K]
    generalize cN K ((n + 1) * ((n + 3 + j) * (n + 3 + j))) = y; generalize cN K Δ = z; lib_ring
  have hb := SU2CharExp.cN_nn K O h1 ((n + 3 + j) * (n + 3 + j))
  have T1 : O.le K.zero (cN K Δ) := SU2CharExp.cN_nn K O h1 _
  have T2 : O.le K.zero (K.mul (cN K ((n + 3 + j) * (n + 3 + j)))
      (K.add (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg x)) (K.neg μ))) (K.neg K.one))) :=
    O.mul_nonneg _ _ hb (AltSum.le_sub K O _ _ hk)
  have T3 : O.le K.zero (K.mul (K.mul (cN K (n + 1)) (cN K ((n + 3 + j) * (n + 3 + j))))
      (K.add x (K.neg (pwR K x (2 * j + 1))))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hb) (AltSum.le_sub K O _ _ hv)
  have T4 : O.le K.zero (K.mul (K.mul (cN K (n + 1)) (cN K ((n + 3 + j) * (n + 3 + j))))
      (K.mul μ (K.add K.one (K.neg (pwR K x (2 * j + 1)))))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hb) (O.mul_nonneg _ _ hμ (AltSum.le_sub K O _ _ (O.le_trans _ _ _ hv hx1)))
  have S := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ T1 T2) T3) T4
  rw [K.zero_add, K.zero_add, K.zero_add] at S
  have all := O.mul_nonneg _ _ (O.mul_nonneg _ _ hP1 hP2) S
  refine O.le_trans _ _ _ all (N0Close.le_eq K O _ _ ?_)
  rw [hD]
  unfold bm
  generalize pwR K x (2 * n + 3) = P1; generalize pwR K x (M * M + 1 * 1) = P2; generalize pwR K x (2 * j + 1) = v
  repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
  unfold SU2Char.cN
  ring_z

/-- even n = 2p: an inner group c < p at length L -/
theorem grpE (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q μ : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L c : Nat) (hc : c + 1 ≤ p) (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg Q)))
    (hk : O.le K.one (K.mul (cN K (2 * p + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg μ)))) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * (c + 1))) (L - (p + (c + 1)))))))
      (K.neg (K.mul (bm K μ (2 * p + 1)) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))
        (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1))))))) := by
  rw [show p + (c + 1) = p + c + 1 from rfl, sub_succ L (p + c)]
  cases L - (p + c) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (K.add K.zero K.zero)))
      (K.neg (K.mul (bm K μ (2 * p + 1)) (K.add K.zero K.zero))))
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1, lin5 K]
    have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (K.add (wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (wgt K Q (2 * p + 2 + 2 * t) (2 * (c + 1))))))
        (K.neg (K.mul (bm K μ (2 * p + 1)) (K.add (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1))
          (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)))))) N) := by
      apply sumN_nn_lt K O _ N
      intro t _
      have g := gInt K O h1 h10 Q μ hQ0 hQ1 (2 * p) (2 * p + 2 + 2 * t) (2 * c)
        (by rw [show 2 * c + 2 = 2 * (c + 1) by lib_nat]; exact Nat.mul_le_mul_left 2 hc) (by lib_nat_le) hμ hμu hk
      rw [show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat, show 2 * p + 2 + 2 * t + 1 = 2 * p + 3 + 2 * t by lib_nat,
        show 2 * c + 2 = 2 * (c + 1) by lib_nat] at g
      refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
      generalize wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1) = w; generalize bm K μ (2 * p + 1) = b
      rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]; lib_ring
    have hx : O.le K.zero (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (wgt K Q (2 * p + 2 + 2 * N) (2 * c)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
        (wgt_nn K O h1 Q hQ0 _ _ (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_succ_le hc)) (by lib_nat_le))))
    have := O.add_le_add _ _ _ _ hg hx
    rw [K.zero_add] at this
    exact this

/-- even n = 2p: the endpoint group at length L -/
theorem endE (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q μ : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg Q)))
    (hk : O.le K.one (K.mul (cN K (2 * p + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg μ)))) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * p)) (L - (p + p)))))
      (K.neg (K.mul (bm K μ (2 * p + 1)) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1)) (L - (p + p + 1)))
        (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1)) (L - (p + p + 1))))))) := by
  rw [sub_succ L (p + p)]
  cases L - (p + p) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) K.zero))
      (K.neg (K.mul (bm K μ (2 * p + 1)) (K.add K.zero K.zero))))
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1, lin6 K]
    have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (wgt K Q (2 * p + 2 + 2 * t) (2 * p))))
        (K.neg (K.mul (bm K μ (2 * p + 1)) (K.add (wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1))
          (wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1)))))) N) := by
      apply sumN_nn_lt K O _ N
      intro t _
      have g := gEnd K O h1 h10 Q μ hQ0 hQ1 (2 * p) (2 * p + 2 + 2 * t) (by lib_nat_le) hμ hμu hk
      rw [show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat, show 2 * p + 2 + 2 * t + 1 = 2 * p + 3 + 2 * t by lib_nat] at g
      refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
      generalize wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1) = w; generalize bm K μ (2 * p + 1) = b
      rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]; lib_ring
    have hx : O.le K.zero (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (wgt K Q (2 * p + 2 + 2 * N) (2 * p)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
        (wgt_nn K O h1 Q hQ0 _ _ (by lib_nat_le)))
    have := O.add_le_add _ _ _ _ hg hx
    rw [K.zero_add] at this
    exact this

/-- odd n = 2p+1: an inner group (positive diagonals c, c+1, negative diagonal c+1) at length L -/
theorem grpO (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q μ : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L c : Nat) (hc : c + 1 ≤ p) (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg Q)))
    (hk : O.le K.one (K.mul (cN K (2 * p + 2)) (K.add (K.add K.one (K.neg Q)) (K.neg μ)))) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)) (L - (p + (c + 1) + 1))))))
      (K.neg (K.mul (bm K μ (2 * p + 2))
        (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1))) (L - (p + 1 + (c + 1))))
          (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1))) (L - (p + 1 + (c + 1)))))))) := by
  rw [show p + (c + 1) + 1 = p + c + 1 + 1 from rfl, show p + 1 + (c + 1) = p + c + 1 + 1 by lib_nat,
    sub_succ L (p + c + 1)]
  cases L - (p + c + 1) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (K.add K.zero K.zero)))
      (K.neg (K.mul (bm K μ (2 * p + 2)) (K.add K.zero K.zero))))
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1, lin5 K]
    have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (K.add (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)))))
        (K.neg (K.mul (bm K μ (2 * p + 2)) (K.add (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1)))
          (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1))))))) N) := by
      apply sumN_nn_lt K O _ N
      intro t _
      have g := gInt K O h1 h10 Q μ hQ0 hQ1 (2 * p + 1) (2 * p + 3 + 2 * t) (2 * c + 1)
        (by rw [show 2 * c + 1 + 2 = 2 * (c + 1) + 1 by lib_nat]; exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 hc))
        (by lib_nat_le) hμ hμu hk
      rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat, show 2 * p + 3 + 2 * t + 1 = 2 * (p + 1) + 2 + 2 * t by lib_nat,
        show 2 * c + 1 + 2 = 2 * (c + 1) + 1 by lib_nat, show 2 * c + 1 + 1 = 2 * (c + 1) by lib_nat,
        show 2 * p + 1 + 2 = 2 * p + 3 by lib_nat, show 2 * p + 1 + 1 = 2 * p + 2 by lib_nat] at g
      refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
      generalize wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1)) = w; generalize bm K μ (2 * p + 2) = b
      rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]; lib_ring
    have hx : O.le K.zero (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (wgt K Q (2 * p + 3 + 2 * N) (2 * c + 1)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
        (wgt_nn K O h1 Q hQ0 _ _ (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_of_succ_le hc))) (by lib_nat_le))))
    have := O.add_le_add _ _ _ _ hg hx
    rw [K.zero_add] at this
    exact this

/-- odd n = 2p+1: the δ′ = 0 group at length L -/
theorem g0O (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q μ : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg Q)))
    (hk : O.le K.one (K.mul (cN K (2 * p + 2)) (K.add (K.add K.one (K.neg Q)) (K.neg μ)))) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))))
      (K.neg (K.mul (bm K μ (2 * p + 2))
        (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)) (L - (p + 1 + 0)))))) := by
  rw [show p + 1 + 0 = p + 0 + 1 by lib_nat, ← lin3 K]
  apply sumN_nn_lt K O _ _
  intro t _
  have g := g0 K O h1 h10 Q μ hQ0 hQ1 (2 * p + 1) (2 * p + 3 + 2 * t) (by lib_nat_le) hμ hμu hk
  rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat, show 2 * p + 3 + 2 * t + 1 = 2 * (p + 1) + 2 + 2 * t by lib_nat,
    show 2 * p + 1 + 2 = 2 * p + 3 by lib_nat] at g
  exact g

/-- odd n = 2p+1: the endpoint group at length L -/
theorem endO (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q μ : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg Q)))
    (hk : O.le K.one (K.mul (cN K (2 * p + 2)) (K.add (K.add K.one (K.neg Q)) (K.neg μ)))) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1)) (L - (p + p + 1)))))
      (K.neg (K.mul (bm K μ (2 * p + 2))
        (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1))) (L - (p + 1 + (p + 1))))
          (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1))) (L - (p + 1 + (p + 1)))))))) := by
  rw [show p + 1 + (p + 1) = p + p + 1 + 1 by lib_nat, sub_succ L (p + p + 1)]
  cases L - (p + p + 1) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) K.zero))
      (K.neg (K.mul (bm K μ (2 * p + 2)) (K.add K.zero K.zero))))
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1, lin6 K]
    have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1))))
        (K.neg (K.mul (bm K μ (2 * p + 2)) (K.add (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1)))
          (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1))))))) N) := by
      apply sumN_nn_lt K O _ N
      intro t _
      have g := gEnd K O h1 h10 Q μ hQ0 hQ1 (2 * p + 1) (2 * p + 3 + 2 * t) (by lib_nat_le) hμ hμu hk
      rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat, show 2 * p + 3 + 2 * t + 1 = 2 * (p + 1) + 2 + 2 * t by lib_nat,
        show 2 * p + 1 + 1 = 2 * (p + 1) by lib_nat, show 2 * p + 1 + 2 = 2 * p + 3 by lib_nat] at g
      refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
      rw [show 2 * p + 2 = 2 * (p + 1) by lib_nat]
      generalize wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1)) = w; generalize bm K μ (2 * (p + 1)) = b
      rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]; lib_ring
    have hx : O.le K.zero (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (wgt K Q (2 * p + 3 + 2 * N) (2 * p + 1)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
        (wgt_nn K O h1 Q hQ0 _ _ (by lib_nat_le)))
    have := O.add_le_add _ _ _ _ hg hx
    rw [K.zero_add] at this
    exact this

/-- **even n = 2p**: (2p+1)(1 − Q − μ) ≥ 1 ⇒ heat-lr with the factor 1 + μ at every L (4q² form) -/
theorem lr_halfE (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q μ : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg Q)))
    (hk : O.le K.one (K.mul (cN K (2 * p + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg μ)))) :
    O.le (K.mul (bm K μ (2 * p + 1)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p)) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q p L, HeatAsmG.cgc_oddG K Q p L]
  apply ThetaLow.le_of_sub K O
  rw [regroupE K (cN K (2 * p + 2)) (pwR K Q (4 * p + 3)) (bm K μ (2 * p + 1))]
  have hs := sumN_nn_lt K O _ p (fun c hc => grpE K O h1 h10 Q μ hQ0 hQ1 p L c hc hμ hμu hk)
  have := O.add_le_add _ _ _ _ hs (endE K O h1 h10 Q μ hQ0 hQ1 p L hμ hμu hk)
  rw [K.zero_add] at this
  exact this

/-- **odd n = 2p+1**: (2p+2)(1 − Q − μ) ≥ 1 ⇒ heat-lr with the factor 1 + μ at every L (4q² form) -/
theorem lr_halfO (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q μ : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg Q)))
    (hk : O.le K.one (K.mul (cN K (2 * p + 2)) (K.add (K.add K.one (K.neg Q)) (K.neg μ)))) :
    O.le (K.mul (bm K μ (2 * p + 2)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (p + 1))) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q (p + 1) L, HeatAsmG.cgc_oddG K Q p L]
  apply ThetaLow.le_of_sub K O
  rw [regroupO K (cN K (2 * p + 3)) (pwR K Q (4 * p + 5)) (bm K μ (2 * p + 2))]
  have hs := sumN_nn_lt K O _ p (fun c hc => grpO K O h1 h10 Q μ hQ0 hQ1 p L c hc hμ hμu hk)
  have := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (g0O K O h1 h10 Q μ hQ0 hQ1 p L hμ hμu hk) hs) (endO K O h1 h10 Q μ hQ0 hQ1 p L hμ hμu hk)
  rw [K.zero_add, K.zero_add] at this
  exact this

end HeatHalfMu

#print axioms HeatHalfMu.weaken
#print axioms HeatHalfMu.absorb
#print axioms HeatHalfMu.gInt
#print axioms HeatHalfMu.gEnd
#print axioms HeatHalfMu.g0
#print axioms HeatHalfMu.grpE
#print axioms HeatHalfMu.endE
#print axioms HeatHalfMu.grpO
#print axioms HeatHalfMu.g0O
#print axioms HeatHalfMu.endO
#print axioms HeatHalfMu.lr_halfE
#print axioms HeatHalfMu.lr_halfO
