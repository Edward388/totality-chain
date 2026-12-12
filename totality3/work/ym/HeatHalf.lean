/-
  ym/HeatHalf — T45, G78m 6f-A′-2e (large n): the half-split groups of the heat-product LR inequality are ≥ 0 as
  soon as (n+1)(1 − x) ≥ 1, uniformly in the outer index M ≥ n + 2 and the window index.
  Each negative term N(M+1, δ′) takes half of each neighbouring positive term P(M, δ′ ∓ 1) (in diagonal form one
  copy of each):
    gInt   e + 2 ≤ n:  (n+2) x^{2n+3} [wgt(M, e) + wgt(M, e+2)] ≥ 2(n+1) wgt(M+1, e+1)
    gEnd   endpoint:   (n+2) x^{2n+3} wgt(M, n) ≥ 2(n+1) wgt(M+1, n+1)
    g0     δ′ = 0:     (n+2) x^{2n+3} wgt(M, 1) ≥ (n+1) wgt(M+1, 0)
  Proof of gInt (w = x^{2(e+1)}, v = x^{2j+1}, u = 1 − x, M = n + 2 + j):
    n2(a1 + a2 w²) − 2n1 b v w = n2 a2 (1−w)² + 4 n2 d (1 − w(1 + 2d u)) + 2 b w (n1(1−v) − 1)
                                 + 8 d² w (n2 u − 1) + w Δ,
  Δ = n2(a1+a2) + 8d² + 2b − 2n1 b ≥ 0 (a Nat polynomial inequality); every term is ≥ 0 by N0Box.pw_inv,
  v ≤ x and (n+1)u ≥ 1.
  Lean 4 core only, no axioms.
-/
import ym.HeatLR7G
import ym.ConeGap
import ym.RingZ

namespace HeatHalf

open YMChain LinkIntegral SU2Char HeatR

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem v_le (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (j : Nat) :
    O.le (pwR K x (2 * j + 1)) x := by
  have := SmallQ.pw_anti K O h1 x hx0 hx1 1 (2 * j)
  rw [show 1 + 2 * j = 2 * j + 1 by lib_nat, show pwR K x 1 = x from K.one_mul x] at this
  exact this

theorem gInt (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (n M e : Nat) (hn : e + 2 ≤ n) (hM : n + 2 ≤ M)
    (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg x)))) :
    O.le K.zero (K.add (K.mul (cN K (n + 2)) (K.mul (pwR K x (2 * n + 3)) (K.add (wgt K x M e) (wgt K x M (e + 2)))))
      (K.neg (K.mul (cN K (n + 1)) (K.mul (cN K 2) (wgt K x (M + 1) (e + 1)))))) := by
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
  have hv := v_le K O h1 x hx0 hx1 j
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
  have hn1v : O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg (pwR K x (2 * j + 1))))) :=
    O.le_trans _ _ _ hk (N0CellC.mul_le_l K O _ _ _ cn1
      (O.add_le_add _ _ _ _ (O.le_refl K.one) (ConeGap.neg_le K O _ _ hv)))
  have T3 : O.le K.zero (K.mul (pwR K x (2 * (e + 1))) (K.mul (K.mul (cN K 2) (cN K ((i + j + 4) * (2 * e + i + j + 6))))
      (K.add (K.mul (cN K (n + 1)) (K.add K.one (K.neg (pwR K x (2 * j + 1))))) (K.neg K.one)))) :=
    O.mul_nonneg _ _ hw0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (SU2CharExp.cN_nn K O h1 _))
      (AltSum.le_sub K O _ _ hn1v))
  have hn2u : O.le K.one (K.mul (cN K (n + 2)) (K.add K.one (K.neg x))) :=
    O.le_trans _ _ _ hk (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ (Nat.le_succ _)) hu)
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
  generalize pwR K x (2 * n + 3) = P1; generalize pwR K x (M * M + e * e) = P2
  generalize pwR K x (2 * (e + 1)) = w; generalize pwR K x (2 * j + 1) = v
  repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
  unfold SU2Char.cN
  ring_z

theorem gEnd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (n M : Nat) (hM : n + 2 ≤ M)
    (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg x)))) :
    O.le K.zero (K.add (K.mul (cN K (n + 2)) (K.mul (pwR K x (2 * n + 3)) (wgt K x M n)))
      (K.neg (K.mul (cN K (n + 1)) (K.mul (cN K 2) (wgt K x (M + 1) (n + 1)))))) := by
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
  -- K'·u ≥ 2, so 3y ≤ 1
  have hKu : O.le (cN K 2) (K.mul (cN K (2 * (n + 1) + (2 * j + 1))) (K.add K.one (K.neg x))) := by
    have a := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 2) hk
    have b := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 (2 * (n + 1)) (2 * (n + 1) + (2 * j + 1))
      (Nat.le_add_right _ _)) hu
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) b))
    · generalize cN K 2 = c; lib_ring
    · rw [SU2CharExp.cN_mul K 2 (n + 1)]
      generalize cN K 2 = c; generalize cN K (n + 1) = d; lib_ring
  have h3y : O.le (K.mul (cN K 3) (pwR K x (2 * (n + 1) + (2 * j + 1)))) K.one := by
    refine O.le_trans _ _ _ ?_ hyi
    have := N0CellC.mul_le_l K O _ _ _ hy0 (O.add_le_add _ _ _ _ (O.le_refl K.one) hKu)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) this
    rw [show cN K 3 = K.add K.one (cN K 2) from rfl]
    generalize pwR K x (2 * (n + 1) + (2 * j + 1)) = y; generalize cN K 2 = c; lib_ring
  have core : 2 * (n + 1) * ((j + 2) * (2 * n + j + 4)) ≤ 3 * ((n + 2) * ((j + 2) * (2 * n + j + 2))) := by lib_nat_le
  have hc := SU2CharExp.cN_mono K O h1 _ _ core
  -- 3·[n2 a − 2 n1 b y] = 3 n2 a − 2 n1 b (3y) ≥ 3 n2 a − 2 n1 b ≥ 0
  have c5 := N0CellD.one_le_cN K O h1 3 (by decide)
  have inner : O.le K.zero (K.add (K.mul (cN K (n + 2)) (cN K ((j + 2) * (2 * n + j + 2))))
      (K.neg (K.mul (K.mul (cN K (n + 1)) (K.mul (cN K 2) (cN K ((j + 2) * (2 * n + j + 4)))))
        (pwR K x (2 * (n + 1) + (2 * j + 1)))))) := by
    apply O.pos_cancel _ _ (cN K 3) (O.le_trans _ _ _ h1 c5) (N0CellD.ne_of_one_le K O h1 h10 _ c5)
    have bnn : O.le K.zero (K.mul (cN K (n + 1)) (K.mul (cN K 2) (cN K ((j + 2) * (2 * n + j + 4))))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
    have s := N0CellC.mul_le_l K O _ _ _ bnn h3y
    have t := AltSum.le_sub K O _ _ hc
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (O.add_le_add _ _ _ _ t (AltSum.le_sub K O _ _ s))
      (N0Close.le_eq K O _ _ ?_))
    · generalize cN K 3 = c; lib_ring
    · generalize pwR K x (2 * (n + 1) + (2 * j + 1)) = y
      repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
      unfold SU2Char.cN
      ring_z
  have all := O.mul_nonneg _ _ (O.mul_nonneg _ _ hP1 hP2) inner
  refine O.le_trans _ _ _ all (N0Close.le_eq K O _ _ ?_)
  generalize pwR K x (2 * n + 3) = P1; generalize pwR K x (M * M + n * n) = P2
  generalize pwR K x (2 * (n + 1) + (2 * j + 1)) = y
  generalize cN K (n + 2) = a; generalize cN K (n + 1) = b; generalize cN K 2 = c
  generalize cN K ((j + 2) * (2 * n + j + 2)) = A; generalize cN K ((j + 2) * (2 * n + j + 4)) = B
  lib_ring

theorem g0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (n M : Nat) (hM : n + 2 ≤ M)
    (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg x)))) :
    O.le K.zero (K.add (K.mul (cN K (n + 2)) (K.mul (pwR K x (2 * n + 3)) (wgt K x M 1)))
      (K.neg (K.mul (cN K (n + 1)) (wgt K x (M + 1) 0)))) := by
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
  have hv := v_le K O h1 x hx0 hx1 j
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
      (K.add (K.mul (cN K (n + 1)) (K.add K.one (K.neg x))) (K.neg K.one))) :=
    O.mul_nonneg _ _ hb (AltSum.le_sub K O _ _ hk)
  have T3 : O.le K.zero (K.mul (K.mul (cN K (n + 1)) (cN K ((n + 3 + j) * (n + 3 + j))))
      (K.add x (K.neg (pwR K x (2 * j + 1))))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hb) (AltSum.le_sub K O _ _ hv)
  have S := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ T1 T2) T3
  rw [K.zero_add, K.zero_add] at S
  have all := O.mul_nonneg _ _ (O.mul_nonneg _ _ hP1 hP2) S
  refine O.le_trans _ _ _ all (N0Close.le_eq K O _ _ ?_)
  rw [hD]
  generalize pwR K x (2 * n + 3) = P1; generalize pwR K x (M * M + 1 * 1) = P2; generalize pwR K x (2 * j + 1) = v
  repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
  unfold SU2Char.cN
  ring_z

end HeatHalf

#print axioms HeatHalf.v_le
#print axioms HeatHalf.gInt
#print axioms HeatHalf.gEnd
#print axioms HeatHalf.g0
