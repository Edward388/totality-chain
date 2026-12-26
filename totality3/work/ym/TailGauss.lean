/-
  ym/TailGauss — T45, MK-start: a Gaussian bound for the terms beyond L of a two-slope list, and the rows for small P from L ≥ 2 n1 + C on.
  The bound y_j ≤ (j+1) P^(2j) used in ym/TwoSlopeLow forgets that the list is a heat list up to L, and it asks for L of the order of the
  square of the row.  The coefficient at L + 1 is P^(2(L+1)(L+3)), and all later ratios are at most P²:
    tail_gauss   the pairs beyond S add at most 2 C h^S / (1−h)^4 when y_j ≤ C (j+1) h^(2j) from S on
    uu_gauss     u_(L+1+i) ≤ P^(2(L+1)(L+2)) P^(2(L+1+i)), whatever the second slope b ≤ 1 is
    small_lin    **∃ μ > 0, C0, for all n1, b ≤ 1, 0 < P ≤ min(b, 19/20), L ≥ 2 n1 + C0, N ≥ L and all rows n ≤ n1:
                 (1 + μ)(n+1) A_{n+1} ≤ (n+2) t_n A_n**, so L is linear in the row and μ is one constant
  Hypothesis on the ordered field: Archimedean (only for the constant C0).  Lean 4 core only, no axioms.
-/
import ym.TwoSlopeGen

namespace TailGauss

open YMChain LinkIntegral SU2Char HeatR HeatPair MKDecFlow MKHalf MKSplit HeatHalfJoin HeatLowPf TwoParent
open TwoSlopeTail (rT_low pw_sq)
open TwoSlopeLow (dbl_step y_tele y_sum dbl_mono dbl_nn d4 us_low head uu uu_nn rT_bd row_cert small co_dbl)
open TwoSlopeSmall (uu_bdP rT_bdP hc_low pos_ge)

def rest (n S0 w : Nat) : Nat := 6 * (n * n) + 8 * (n * (S0 + w)) + 16 * n + 2 * ((S0 + w) * (S0 + w)) + 10 * (S0 + w) + w + 12

theorem expo (n S0 w : Nat) : 2 * ((2 * n + (S0 + w) + 2) * (2 * n + (S0 + w) + 3)) + (2 * n + (S0 + w) + 3)
    = (2 * n + 3 + 2 * (n * (n + 2))) + (S0 + rest n S0 w) := by
  unfold rest
  lib_nat

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section cut
variable (h1 : O.le K.zero K.one) (y : Nat → R) (hy : ∀ j, O.le K.zero (y j)) (h : R) (hh : O.le K.zero h) (hh1 : O.le h K.one)
  (hyb : ∀ j, O.le (y j) (K.mul (cN K (j + 1)) (pwR K h (2 * j))))

include h1 hy hh hh1 hyb in
/-- **the pairs beyond S, with a small factor C** -/
theorem tail_gauss (m S : Nat) (C : R) (hC : O.le K.zero C)
    (hyc : ∀ i, O.le (y (S + i)) (K.mul C (K.mul (cN K (S + i + 1)) (pwR K h (2 * (S + i)))))) : ∀ d,
    O.le (K.mul (d4 K h) (dbl K y (S + d) m))
      (K.add (K.mul (d4 K h) (dbl K y S m)) (K.mul C (K.mul (cN K 2) (K.add (pwR K h S) (K.neg (pwR K h (S + d)))))))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.mul (d4 K h) (dbl K y S m) = K.add (K.mul (d4 K h) (dbl K y S m)) (K.mul C (K.mul (cN K 2) (K.add (pwR K h S) (K.neg (pwR K h S)))))
      generalize K.mul (d4 K h) (dbl K y S m) = x
      lib_ring)
  | d + 1 => by
    have ih := tail_gauss m S C hC hyc d
    have dn := UVRec.to_sub K O _ _ hh1
    have d2 := O.mul_nonneg _ _ dn dn
    have st := O.mul_nonneg _ _ (O.mul_nonneg _ _ d2 d2) (UVRec.to_sub K O _ _ (dbl_step K O h1 y hy m (S + d)))
    have c2 := B2Box.cN_nn K O h1 2
    have t0 : O.le (K.mul (K.mul (K.add K.one (K.neg h)) (K.add K.one (K.neg h))) (K.mul (cN K (S + d + 1)) (pwR K h (2 * (S + d)))))
        (K.add (pwR K h (S + d)) (K.neg (pwR K h (S + d + 1)))) :=
      y_tele K O h1 (fun j => K.mul (cN K (j + 1)) (pwR K h (2 * j))) h hh hh1 (fun j => O.le_refl _) (S + d)
    have t := UVRec.to_sub K O _ _ t0
    have v := UVRec.to_sub K O _ _ (hyc d)
    have s := UVRec.to_sub K O _ _ (O.le_trans _ _ _ (y_sum K O h1 y h hh hh1 hyb (S + d + 1))
      (UVRec.of_cert K O _ K.one _ (ThetaDup5.pw_nn K O h hh h1 (S + d + 1)) (by lib_ring)))
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ c2 hC) t
    have a' := O.mul_nonneg _ _ (O.mul_nonneg _ _ c2 d2) v
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ c2 (O.mul_nonneg _ _ d2 (hy (S + d)))) s
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ih) st)
      (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ a a') b)) ?_
    show K.add (K.add (K.mul (d4 K h) (dbl K y S m)) (K.mul C (K.mul (cN K 2) (K.add (pwR K h S) (K.neg (pwR K h (S + d + 1)))))))
      (K.neg (K.mul (d4 K h) (dbl K y (S + d + 1) m))) = _
    unfold d4
    generalize dbl K y (S + d + 1) m = x1
    generalize dbl K y (S + d) m = x0
    generalize dbl K y S m = xs
    generalize K.mul (cN K (S + d + 1)) (pwR K h (2 * (S + d))) = g
    generalize pwR K h (S + d + 1) = p1
    generalize pwR K h (S + d) = p0
    generalize pwR K h S = ps
    generalize QBinom.sumN K y (S + d + 1) = z
    generalize y (S + d) = v
    generalize cN K 2 = c
    lib_ring

end cut

section bd
variable (h1 : O.le K.zero K.one) (bb P : R) (L : Nat) (hP : O.le K.zero P) (hPP : O.le P bb) (hP1 : O.le bb K.one)

include h1 hP hPP hP1 in
/-- **the coefficients beyond L keep the Gaussian size of the coefficient at L + 1** -/
theorem uu_gauss : ∀ i, O.le (uu K bb P L (L + 1 + i)) (K.mul (pwR K P (2 * ((L + 1) * (L + 2)))) (pwR K P (2 * (L + 1 + i))))
  | 0 => by
    refine R2aAbs.leq K O _ _ ?_
    show uu K bb P L (L + 1) = _
    rw [us_low K bb P L (L + 1) (Nat.le_refl _), ← GKS.pwR_add,
      show 2 * ((L + 1) * (L + 2)) + 2 * (L + 1 + 0) = 2 * ((L + 1) * (L + 1 + 2)) by lib_nat, ← pw_sq K P ((L + 1) * (L + 1 + 2))]
    exact us_heat K (K.mul P P) (f4 K P) rfl L (L + 1)
  | i + 1 => by
    have ih := uu_gauss i
    have b0 := (rT_bd K O h1 bb P L hP hPP hP1 (L + 1 + i)).1
    have b := rT_bdP K O h1 bb P L hP hPP hP1 (L + 1 + i)
    have pn := ThetaDup5.pw_nn K O P hP h1
    have m := mul_mono K O _ _ _ _ b0 (O.mul_nonneg _ _ (pn (2 * ((L + 1) * (L + 2)))) (pn (2 * (L + 1 + i)))) b ih
    refine O.le_trans _ _ _ m (R2aAbs.leq K O _ _ ?_)
    rw [show 2 * (L + 1 + (i + 1)) = 2 * (L + 1 + i) + 2 by lib_nat]
    show _ = K.mul (pwR K P (2 * ((L + 1) * (L + 2)))) (K.mul (K.mul (pwR K P (2 * (L + 1 + i))) P) P)
    generalize pwR K P (2 * ((L + 1) * (L + 2))) = x
    generalize pwR K P (2 * (L + 1 + i)) = z
    lib_ring

end bd

section main
variable (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
  (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)

include F h1 h10 harch in
/-- **the rows n ≤ n1 for 0 < P ≤ 19/20** -/
theorem small_lin : ∃ μ C0, YMChain.Pos K O μ ∧ ∀ (n1 : Nat) bb P L n N, O.le bb K.one → YMChain.Pos K O P → O.le (K.mul (cN K 20) P) (cN K 19) → O.le P bb →
      2 * n1 + C0 ≤ L → L ≤ N → n ≤ n1 →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul bb bb) L P n)) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) n)) := by
  have c := fun k => B2Box.cN_nn K O h1 k
  have p1 : YMChain.Pos K O K.one := ⟨h1, h10⟩
  have p20 := B2Box.pos_succ K O h1 h10 19
  obtain ⟨ε, hε, eε⟩ := pdiv K O h10 F K.one (cN K 2000) p1 (B2Box.pos_succ K O h1 h10 1999)
  obtain ⟨μ, hμ, eμ⟩ := pdiv K O h10 F ε (cN K 2) hε (B2Box.pos_succ K O h1 h10 1)
  obtain ⟨q0, hq0, eq0⟩ := pdiv K O h10 F (cN K 19) (cN K 20) (B2Box.pos_succ K O h1 h10 18) p20
  have ε1 : O.le ε K.one := by
    refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (c 1999) hε.1) ?_
    rw [← eε, show cN K 2000 = K.add K.one (cN K 1999) from rfl]
    generalize cN K 1999 = t
    lib_ring
  have e20 : K.mul (cN K 20) (K.add K.one (K.neg q0)) = K.one := by
    rw [show K.mul (cN K 20) (K.add K.one (K.neg q0)) = K.add (cN K 20) (K.neg (K.mul (cN K 20) q0)) by lib_ring, eq0,
      show cN K 20 = K.add K.one (cN K 19) from rfl]
    generalize cN K 19 = t
    lib_ring
  have hq : YMChain.Pos K O (K.add K.one (K.neg q0)) := by
    refine ⟨B2Box.nn_cancel K O _ _ p20 (by rw [e20]; exact h1), fun z => h10 ?_⟩
    rw [← e20, z]
    generalize cN K 20 = t
    lib_ring
  have hq1 : O.le q0 K.one := VThetaLo.le_of_sub_nn K O _ _ hq.1
  have dq := B2Box.pos_mul K O _ _ hq hq
  have hd4 : YMChain.Pos K O (d4 K q0) := B2Box.pos_mul K O _ _ dq dq
  obtain ⟨S0, HS⟩ := small K O h1 q0 hq0.1 harch hq _ (B2Box.pos_mul K O _ _ hd4 hμ)
  refine ⟨μ, 30 + S0 + 1, hμ, fun n1 bb P L n N hP1 hPp h19 hPP hL hN hn => ?_⟩
  obtain ⟨t, ht⟩ := VQChunk.le_ex hL
  obtain ⟨s, hs⟩ := VQChunk.le_ex hn
  have hL' : L = 2 * n + (S0 + (2 * s + 30 + t)) + 1 := by rw [ht, hs]; lib_nat
  have w30 : 30 ≤ 2 * s + 30 + t := by
    rw [show 2 * s + 30 + t = 30 + (2 * s + t) by lib_nat]
    exact Nat.le_add_right _ _
  generalize 2 * s + 30 + t = w0 at hL' w30
  generalize hN0 : 2 * n + (S0 + w0) = N0 at hL'
  subst hL'
  obtain ⟨d, hdN⟩ := VQChunk.le_ex hN
  have eN : N + 3 = N0 + 3 + (d + 1) := by rw [hdN]; lib_nat
  have J30 : 30 ≤ N0 + 3 := by
    rw [← hN0, show 2 * n + (S0 + w0) + 3 = w0 + (2 * n + S0 + 3) by lib_nat]
    exact Nat.le_trans w30 (Nat.le_add_right _ _)
  have eS : 2 * ((N0 + 2) * (N0 + 3)) + (N0 + 3) = (2 * n + 3 + 2 * (n * (n + 2))) + (S0 + rest n S0 w0) := by
    rw [← hN0]
    exact expo n S0 w0
  have nN : n ≤ N0 := by
    rw [← hN0, show 2 * n + (S0 + w0) = n + (n + (S0 + w0)) by lib_nat]
    exact Nat.le_add_right _ _
  have hP := hPp.1
  have P1 := O.le_trans _ _ _ hPP hP1
  have hPq : O.le P q0 := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 20) _ p20
    refine O.le_trans _ _ _ (UVRec.to_sub K O _ _ h19) (R2aAbs.leq K O _ _ ?_)
    rw [← eq0]
    lib_ring
  have yn : ∀ j, O.le K.zero (yy K (uu K bb P (N0 + 1)) j) := fun j => O.mul_nonneg _ _ (c _) (uu_nn K O h1 bb P (N0 + 1) hP hPP hP1 j)
  have yb : ∀ j, O.le (yy K (uu K bb P (N0 + 1)) j) (K.mul (cN K (j + 1)) (pwR K P (2 * j))) := fun j =>
    N0CellC.mul_le_l K O _ _ _ (c _) (uu_bdP K O h1 bb P (N0 + 1) hP hPP hP1 j)
  have yc : ∀ i, O.le (yy K (uu K bb P (N0 + 1)) (N0 + 3 + i))
      (K.mul (pwR K P (2 * ((N0 + 2) * (N0 + 3)))) (K.mul (cN K (N0 + 3 + i + 1)) (pwR K P (2 * (N0 + 3 + i))))) := fun i => by
    have g := uu_gauss K O h1 bb P (N0 + 1) hP hPP hP1 (i + 1)
    rw [show N0 + 1 + 1 + (i + 1) = N0 + 3 + i by lib_nat] at g
    refine O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (c _) g) (R2aAbs.leq K O _ _ ?_)
    show K.mul _ (K.mul (pwR K P (2 * ((N0 + 2) * (N0 + 3)))) _) = _
    lib_ring
  have C0n := ThetaDup5.pw_nn K O P hP h1 (2 * ((N0 + 2) * (N0 + 3)))
  have hr := HeatStrict.heat_strict K O h1 h10 P hPp P1 h19 ε eε (N0 + 3) J30 n
  have tl := tail_gauss K O h1 _ yn P hP P1 yb (n + 1) (N0 + 3) _ C0n yc (d + 1)
  have mn := dbl_mono K O h1 _ yn n (N0 + 3) (d + 1)
  have A0n := dbl_nn K O h1 _ yn n (N0 + 3 + (d + 1))
  rw [head] at tl mn
  rw [co_dbl, co_dbl, eN, rT_low K (K.mul bb bb) P (N0 + 1) n (Nat.le_trans nN (Nat.le_succ _))]
  unfold HeatUni.RowE at hr
  rw [← eμ] at hr ε1
  have pw := ThetaDup5.pw_nn K O P hP h1 (2 * n + 3)
  have dle : O.le (K.add K.one (K.neg q0)) (K.add K.one (K.neg P)) :=
    UVRec.of_cert K O _ _ _ (UVRec.to_sub K O _ _ hPq) (by lib_ring)
  have dP := pos_ge K O _ _ hq dle
  have dP2 := B2Box.pos_mul K O _ _ dP dP
  have hd4P : YMChain.Pos K O (d4 K P) := B2Box.pos_mul K O _ _ dP2 dP2
  have d2le := mul_mono K O _ _ _ _ hq.1 dP.1 dle dle
  have d4le : O.le (d4 K q0) (d4 K P) := mul_mono K O _ _ _ _ dq.1 dP2.1 d2le d2le
  refine row_cert K O h1 μ (K.mul (pwR K P (2 * n + 3)) (pwR K P (2 * (n * (n + 2))))) _ _ _ _ _ n hμ.1 pw
    (UVRec.to_sub K O _ _ ε1) ?_ hr mn (N0CellC.mul_le_l K O _ _ _ pw (hc_low K O h1 bb P hP hPP hP1 N0 n nN)) A0n
  -- 2 C P^S ≤ d4(P) μ P^v
  have s1 := HS (S0 + rest n S0 w0) (Nat.le_add_right _ _)
  have s2 := VTh3Lo.mono K O h1 P q0 hP hPq (S0 + rest n S0 w0)
  have s4 := O.mul_le_mul_right _ _ _ d4le hμ.1
  have wv := ThetaDup5.pw_nn K O P hP h1 (2 * n + 3 + 2 * (n * (n + 2)))
  have a2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) wv) (UVRec.to_sub K O _ _ s2)
  have a3 := O.mul_nonneg _ _ wv (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ s1) (UVRec.to_sub K O _ _ s4))
  have key : O.le (K.mul (cN K 2) (K.mul (pwR K P (2 * ((N0 + 2) * (N0 + 3)))) (pwR K P (N0 + 3))))
      (K.mul (K.mul (d4 K P) μ) (pwR K P (2 * n + 3 + 2 * (n * (n + 2))))) := by
    rw [← GKS.pwR_add K P (2 * ((N0 + 2) * (N0 + 3))) (N0 + 3), eS, GKS.pwR_add K P (2 * n + 3 + 2 * (n * (n + 2))) (S0 + rest n S0 w0)]
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a2 a3) ?_
    generalize pwR K P (S0 + rest n S0 w0) = x2
    generalize pwR K q0 (S0 + rest n S0 w0) = x3
    generalize pwR K P (2 * n + 3 + 2 * (n * (n + 2))) = x4
    generalize d4 K P = x5
    generalize d4 K q0 = x6
    generalize cN K 2 = x7
    lib_ring
  rw [GKS.pwR_add K P (2 * n + 3)] at key
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (d4 K P) _ hd4P
  have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) C0n) (ThetaDup5.pw_nn K O P hP h1 (N0 + 3 + (d + 1)))
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ tl) (UVRec.to_sub K O _ _ key)) w) (R2aAbs.leq K O _ _ ?_)
  generalize pwR K P (N0 + 3 + (d + 1)) = p1
  generalize pwR K P (N0 + 3) = p0
  generalize pwR K P (2 * ((N0 + 2) * (N0 + 3))) = cc
  generalize K.mul (pwR K P (2 * n + 3)) (pwR K P (2 * (n * (n + 2)))) = e
  generalize dbl K (yy K (uu K bb P (N0 + 1))) (N0 + 3 + (d + 1)) (n + 1) = x
  generalize hc K P (N0 + 3) (n + 1) = z
  generalize d4 K P = δ
  generalize cN K 2 = t2
  lib_ring



end main

end TailGauss

#print axioms TailGauss.tail_gauss
#print axioms TailGauss.uu_gauss
#print axioms TailGauss.small_lin
