/-
  ym/TwoSlopeSmall — T45, MK-dec step M8 (c): all rows of the product of a two-slope list, with a fixed gain, down to P → 0.
    uu_bdP      the u-coefficients of T(P0⁴; L; P²) are at most P^{2k}, whatever P0 is
    hc_low      the heat product coefficient n is at least P^{2n(n+2)}
    small_ex    the rows n ≤ n1 for 0 < P ≤ 19/20: ym/HeatStrict.heat_strict and a tail that is small relative to the row
    all_ex      **∃ μ > 0, L1, for all 0 < P ≤ P0, L ≥ L1, N ≥ L and all n:
                (1 + μ)(n+1) A_{n+1} ≤ (n+2) t_n A_n**   (with TwoSlopeLow.mid_ex and TwoSlopeTail.tail_ex)
  Hypothesis on the ordered field: Archimedean.  Lean 4 core only, no axioms.
-/
import ym.HeatStrict
import ym.TwoSlopeLow

namespace TwoSlopeSmall

open YMChain LinkIntegral SU2Char HeatR HeatPair MKDecFlow MKHalf MKSplit HeatHalfJoin HeatLowPf TwoParent TwoSlopeTail TwoSlopeLow

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem dl_same : ∀ n, SU2Haar.dl n n = 1
  | 0 => rfl
  | n + 1 => dl_same n

theorem le_sum (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) : ∀ L j, j < L → O.le (f j) (QBinom.sumN K f L)
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | L + 1, j, h => by
    cases Nat.lt_or_ge j L with
    | inl h' =>
      refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ (le_sum f hf L j h')) (hf L)) ?_
      show K.add (K.add (QBinom.sumN K f L) (f L)) (K.neg (f j)) = _
      lib_ring
    | inr h' =>
      have e : j = L := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
      rw [e]
      refine UVRec.of_cert K O _ _ _ (HeatLRPair.sumN_nn_lt K O f L (fun j _ => hf j)) ?_
      show K.add (K.add (QBinom.sumN K f L) (f L)) (K.neg (f L)) = _
      lib_ring

theorem pos_ge (a b : R) (ha : YMChain.Pos K O a) (h : O.le a b) : YMChain.Pos K O b :=
  ⟨O.le_trans _ _ _ ha.1 h, fun z => ha.2 (O.le_antisymm _ _ (by rw [← z]; exact h) ha.1)⟩

section bd
variable (h1 : O.le K.zero K.one) (P0 P : R) (L : Nat) (hP : O.le K.zero P) (hPP : O.le P P0) (hP1 : O.le P0 K.one)

include h1 hP hPP hP1 in
theorem rT_bdP (k : Nat) : O.le (rT K (f4 K P0) L (K.mul P P) k) (K.mul P P) := by
  have hP0 := O.le_trans _ _ _ hP hPP
  have P1 := O.le_trans _ _ _ hPP hP1
  have a0 := O.mul_nonneg _ _ hP hP
  have b0 := O.mul_nonneg _ _ hP0 hP0
  have a1 := mul_le_one K O h1 _ _ hP P1 P1
  have b1 := mul_le_one K O h1 _ _ hP0 hP1 hP1
  have r00 : O.le K.zero (K.mul (K.mul P P) P) := O.mul_nonneg _ _ a0 hP
  have s0 : ∀ k, O.le K.zero (MonoRef.step (K.mul P P) (K.mul P0 P0) L k) := fun k => by
    cases MonoRef.step_or (K.mul P P) (K.mul P0 P0) L k with
    | inl e => rw [e]; exact a0
    | inr e => rw [e]; exact b0
  have s1 : ∀ k, O.le (MonoRef.step (K.mul P P) (K.mul P0 P0) L k) K.one := fun k => by
    cases MonoRef.step_or (K.mul P P) (K.mul P0 P0) L k with
    | inl e => rw [e]; exact a1
    | inr e => rw [e]; exact b1
  have an := anti K O _ _ r00 s0 s1 0 k
  rw [Nat.zero_add] at an
  have t0 : O.le K.zero (rT K (K.mul P0 P0) L P k) := MonoRef.rs_nn K O _ _ r00 s0 k
  have c : O.le (rT K (K.mul P0 P0) L P k) P := by
    refine O.le_trans _ _ _ an ?_
    refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hP (UVRec.to_sub K O _ _ a1)) ?_
    show K.add P (K.neg (K.mul (K.mul P P) P)) = _
    lib_ring
  rw [rT_sq]
  exact mul_mono K O _ _ _ _ t0 hP c c

include h1 hP hPP hP1 in
theorem uu_bdP : ∀ k, O.le (uu K P0 P L k) (pwR K P (2 * k))
  | 0 => O.le_refl _
  | k + 1 => by
    have ih := uu_bdP k
    have b0 := (rT_bd K O h1 P0 P L hP hPP hP1 k).1
    have b := rT_bdP K O h1 P0 P L hP hPP hP1 k
    have m := mul_mono K O _ _ _ _ b0 (ThetaDup5.pw_nn K O P hP h1 (2 * k)) b ih
    refine O.le_trans _ _ _ m (R2aAbs.leq K O _ _ ?_)
    rw [show 2 * (k + 1) = 2 * k + 2 by lib_nat]
    show _ = K.mul (K.mul (pwR K P (2 * k)) P) P
    lib_ring

include h1 hP hPP hP1 in
/-- **a lower bound that keeps the order in P** -/
theorem hc_low (N0 n : Nat) (hn : n ≤ N0) : O.le (pwR K P (2 * (n * (n + 2)))) (hc K P (N0 + 3) n) := by
  have yn : ∀ j, O.le K.zero (yy K (uu K P0 P (N0 + 1)) j) := fun j =>
    O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (uu_nn K O h1 P0 P (N0 + 1) hP hPP hP1 j)
  have tn := tm_nn' K O h1 _ yn n
  have l0 : 0 < N0 + 3 := Nat.succ_pos _
  have ln : n < N0 + 3 := Nat.lt_of_le_of_lt hn (Nat.lt_of_lt_of_le (Nat.lt_succ_self N0) (Nat.le_add_right (N0 + 1) 2))
  have a := le_sum K O (tm K (yy K (uu K P0 P (N0 + 1))) n 0) (tn 0) (N0 + 3) n ln
  have b := le_sum K O (fun j => QBinom.sumN K (tm K (yy K (uu K P0 P (N0 + 1))) n j) (N0 + 3))
    (fun j => HeatLRPair.sumN_nn_lt K O _ _ (fun k _ => tn j k)) (N0 + 3) 0 l0
  have ab := O.le_trans _ _ _ a b
  have hd := head K P0 P N0 n
  have ab' : O.le (tm K (yy K (uu K P0 P (N0 + 1))) n 0 n) (hc K P (N0 + 3) n) := by
    rw [← hd]
    exact ab
  refine O.le_trans _ _ _ ?_ ab'
  have eu : uu K P0 P (N0 + 1) n = pwR K P (2 * (n * (n + 2))) := by
    rw [us_low K P0 P (N0 + 1) n (Nat.le_trans hn (Nat.le_add_right N0 2)), ← TwoSlopeTail.pw_sq K P (n * (n + 2))]
    exact us_heat K (K.mul P P) (f4 K P) rfl (N0 + 1) n
  have e : tm K (yy K (uu K P0 P (N0 + 1))) n 0 n = K.mul (cN K (n + 1)) (pwR K P (2 * (n * (n + 2)))) := by
    show K.mul (cN K (SU2Haar.dl n n)) (K.mul (K.mul (cN K 1) K.one) (K.mul (cN K (n + 1)) (uu K P0 P (N0 + 1) n))) = _
    rw [dl_same, eu, SU2CharExp.cN_one]
    lib_ring
  rw [e]
  have w := ThetaDup5.pw_nn K O P hP h1 (2 * (n * (n + 2)))
  refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 n) w) ?_
  rw [show cN K (n + 1) = K.add K.one (cN K n) from rfl]
  lib_ring

end bd

section main
variable (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
  (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (P0 : R) (hP0 : O.le K.zero P0)
  (hd : YMChain.Pos K O (K.add K.one (K.neg P0)))

include F h1 h10 harch hP0 hd in
/-- **the rows n ≤ n1 for 0 < P ≤ 19/20** -/
theorem small_ex (n1 : Nat) : ∃ μ L2, YMChain.Pos K O μ ∧ ∀ P L n N, YMChain.Pos K O P → O.le (K.mul (cN K 20) P) (cN K 19) → O.le P P0 →
      L2 ≤ L → L ≤ N → n ≤ n1 →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul P0 P0) L P n)) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) n)) := by
  have c := fun k => B2Box.cN_nn K O h1 k
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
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
  refine ⟨μ, 30 + S0 + (2 * n1 + 3 + 2 * (n1 * (n1 + 2))) + 1, hμ, fun P L n N hPp h19 hPP hL hN hn => ?_⟩
  obtain ⟨t, ht⟩ := VQChunk.le_ex hL
  generalize hV : 2 * n1 + 3 + 2 * (n1 * (n1 + 2)) = V at ht
  have hL' : L = 30 + S0 + V + t + 1 := by rw [ht]; lib_nat
  generalize hN0 : 30 + S0 + V + t = N0 at hL'
  subst hL'
  obtain ⟨d, hdN⟩ := VQChunk.le_ex hN
  have eN : N + 3 = N0 + 3 + (d + 1) := by rw [hdN]; lib_nat
  have J30 : 30 ≤ N0 + 3 := by
    rw [← hN0, show 30 + S0 + V + t + 3 = 30 + (S0 + V + t + 3) by lib_nat]; exact Nat.le_add_right _ _
  have eS : N0 + 3 = V + (S0 + (30 + t + 3)) := by rw [← hN0]; lib_nat
  have n1V : n1 ≤ V := by
    rw [← hV, show 2 * n1 + 3 + 2 * (n1 * (n1 + 2)) = n1 + (n1 + 3 + 2 * (n1 * (n1 + 2))) by lib_nat]; exact Nat.le_add_right _ _
  have VN : V ≤ N0 := by
    rw [← hN0, show 30 + S0 + V + t = V + (30 + S0 + t) by lib_nat]; exact Nat.le_add_right _ _
  have nN : n ≤ N0 := Nat.le_trans hn (Nat.le_trans n1V VN)
  have vV : 2 * n + 3 + 2 * (n * (n + 2)) ≤ V := by
    rw [← hV]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 3)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn (Nat.add_le_add_right hn 2)))
  have hP := hPp.1
  have P1 := O.le_trans _ _ _ hPP hP1
  have hPq : O.le P q0 := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 20) _ p20
    refine O.le_trans _ _ _ (UVRec.to_sub K O _ _ h19) (R2aAbs.leq K O _ _ ?_)
    rw [← eq0]
    lib_ring
  have yn : ∀ j, O.le K.zero (yy K (uu K P0 P (N0 + 1)) j) := fun j => O.mul_nonneg _ _ (c _) (uu_nn K O h1 P0 P (N0 + 1) hP hPP hP1 j)
  have yb : ∀ j, O.le (yy K (uu K P0 P (N0 + 1)) j) (K.mul (cN K (j + 1)) (pwR K P (2 * j))) := fun j =>
    N0CellC.mul_le_l K O _ _ _ (c _) (uu_bdP K O h1 P0 P (N0 + 1) hP hPP hP1 j)
  have hr := HeatStrict.heat_strict K O h1 h10 P hPp P1 h19 ε eε (N0 + 3) J30 n
  have tl := dbl_tail K O h1 _ yn P hP P1 yb (n + 1) (N0 + 3) (d + 1)
  have mn := dbl_mono K O h1 _ yn n (N0 + 3) (d + 1)
  have A0n := dbl_nn K O h1 _ yn n (N0 + 3 + (d + 1))
  rw [head] at tl mn
  rw [co_dbl, co_dbl, eN, rT_low K (K.mul P0 P0) P (N0 + 1) n (Nat.le_trans nN (Nat.le_succ _))]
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
    (UVRec.to_sub K O _ _ ε1) ?_ hr mn (N0CellC.mul_le_l K O _ _ _ pw (hc_low K O h1 P0 P hP hPP hP1 N0 n nN)) A0n
  -- 2 P^S ≤ d4(P) μ P^v
  have s1 := HS (S0 + (30 + t + 3)) (Nat.le_add_right _ _)
  have s2 := VTh3Lo.mono K O h1 P q0 hP hPq (S0 + (30 + t + 3))
  have s3 := ConeBound.pw_anti K O h1 P hP P1 _ _ vV
  have s4 := O.mul_le_mul_right _ _ _ d4le hμ.1
  have w1 := ThetaDup5.pw_nn K O P hP h1 (S0 + (30 + t + 3))
  have wv := ThetaDup5.pw_nn K O P hP h1 (2 * n + 3 + 2 * (n * (n + 2)))
  have a1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) w1) (UVRec.to_sub K O _ _ s3)
  have a2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) wv) (UVRec.to_sub K O _ _ s2)
  have a3 := O.mul_nonneg _ _ wv (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ s1) (UVRec.to_sub K O _ _ s4))
  have key : O.le (K.mul (cN K 2) (pwR K P (N0 + 3))) (K.mul (K.mul (d4 K P) μ) (pwR K P (2 * n + 3 + 2 * (n * (n + 2))))) := by
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ a1 a2) a3) ?_
    rw [eS, GKS.pwR_add K P V]
    generalize pwR K P V = x1
    generalize pwR K P (S0 + (30 + t + 3)) = x2
    generalize pwR K q0 (S0 + (30 + t + 3)) = x3
    generalize pwR K P (2 * n + 3 + 2 * (n * (n + 2))) = x4
    generalize d4 K P = x5
    generalize d4 K q0 = x6
    generalize cN K 2 = x7
    lib_ring
  rw [GKS.pwR_add K P (2 * n + 3)] at key
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (d4 K P) _ hd4P
  have w := O.mul_nonneg _ _ (c 2) (ThetaDup5.pw_nn K O P hP h1 (N0 + 3 + (d + 1)))
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ tl) (UVRec.to_sub K O _ _ key)) w) (R2aAbs.leq K O _ _ ?_)
  generalize pwR K P (N0 + 3 + (d + 1)) = p1
  generalize pwR K P (N0 + 3) = p0
  generalize K.mul (pwR K P (2 * n + 3)) (pwR K P (2 * (n * (n + 2)))) = e
  generalize dbl K (yy K (uu K P0 P (N0 + 1))) (N0 + 3 + (d + 1)) (n + 1) = x
  generalize hc K P (N0 + 3) (n + 1) = z
  generalize d4 K P = δ
  generalize cN K 2 = t2
  lib_ring

include h1 hP0 hd in
theorem co_nn (P : R) (L N m : Nat) (hP : O.le K.zero P) (hPP : O.le P P0) :
    O.le K.zero (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) m) := by
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  rw [co_dbl]
  exact dbl_nn K O h1 _ (fun j => O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (uu_nn K O h1 P0 P L hP hPP hP1 j)) _ _

include F h1 h10 harch hP0 hd in
/-- **every row, for every 0 < P ≤ P0** -/
theorem all_ex : ∃ μ L1, YMChain.Pos K O μ ∧ ∀ P L n N, YMChain.Pos K O P → O.le P P0 → L1 ≤ L → L ≤ N →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul P0 P0) L P n)) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) n)) := by
  obtain ⟨μ1, L1, n1, hμ1, H1⟩ := tail_ex K O F h1 h10 harch P0 hP0 hd
  obtain ⟨μ2, L2, hμ2, H2⟩ := small_ex K O F h1 h10 harch P0 hP0 hd n1
  obtain ⟨μ3, L3, hμ3, H3⟩ := mid_ex K O F h1 h10 harch P0 hP0 hd
  obtain ⟨μ4, hμ4, a4, b4⟩ := pmin K O _ _ hμ1 hμ2
  obtain ⟨μ, hμ, a, b⟩ := pmin K O _ _ hμ4 hμ3
  refine ⟨μ, L1 + L2 + L3, hμ, fun P L n N hP hPP hL hN => ?_⟩
  have An := co_nn K O h1 P0 hP0 hd P L N (n + 1) hP.1 hPP
  have wk : ∀ ν, O.le μ ν → O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1)))
      (K.mul (K.mul (K.add K.one ν) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1))) := fun ν h =>
    UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (UVRec.to_sub K O _ _ h) (B2Box.cN_nn K O h1 (n + 1))) An) (by lib_ring)
  have l12 := Nat.le_trans (Nat.le_add_right (L1 + L2) L3) hL
  cases O.le_total (cN K 19) (K.mul (cN K 20) P) with
  | inl h19 => exact O.le_trans _ _ _ (wk μ3 b) (H3 P L n N h19 hPP (Nat.le_trans (Nat.le_add_left _ _) hL) hN)
  | inr h19 =>
    cases Nat.lt_or_ge n n1 with
    | inl h => exact O.le_trans _ _ _ (wk μ2 (O.le_trans _ _ _ a b4)) (H2 P L n N hP h19 hPP (Nat.le_trans (Nat.le_add_left _ _) l12) hN (Nat.le_of_lt h))
    | inr h => exact O.le_trans _ _ _ (wk μ1 (O.le_trans _ _ _ a a4)) (H1 P L n N hP hPP (Nat.le_trans (Nat.le_add_right _ _) l12) h)

end main

end TwoSlopeSmall

#print axioms TwoSlopeSmall.le_sum
#print axioms TwoSlopeSmall.pos_ge
#print axioms TwoSlopeSmall.rT_bdP
#print axioms TwoSlopeSmall.uu_bdP
#print axioms TwoSlopeSmall.hc_low
#print axioms TwoSlopeSmall.small_ex
#print axioms TwoSlopeSmall.co_nn
#print axioms TwoSlopeSmall.all_ex
