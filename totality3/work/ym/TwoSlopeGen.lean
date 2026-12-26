/-
  ym/TwoSlopeGen — T45, MK-start: the gain of one product of a two-slope list, with constants that do not depend on the second slope.
  The Wilson list has ratios about t/n, which lie above every heat list far out, but below a list that is a heat list up to L and has a
  second slope b close to 1 beyond L.  How close depends on the length of the list, so the gain μ and the smallest L must be found
  before b.  In ym/TwoSlopeTail, TwoSlopeLow and TwoSlopeSmall one number P0 was both the bound of the start and the second slope.
  Here they are separate: P ≤ pS < 1 for the start, P ≤ b ≤ 1 for the second slope.
    tail_row, tail_list, tail_ex   the large rows
    low_ex      the rows n ≤ n1 for 19/20 ≤ P ≤ pS
    small_ex    the rows n ≤ n1 for 0 < P ≤ 19/20
    all_gen     **∃ μ > 0, L1 from pS alone, for all b ≤ 1, 0 < P ≤ min(b, pS), L ≥ L1, N ≥ L and all n:
                (1 + μ)(n+1) A_{n+1} ≤ (n+2) t_n A_n**
  Hypothesis on the ordered field: Archimedean.  Lean 4 core only, no axioms.
-/
import ym.TwoSlopeSmall

namespace TwoSlopeGen

open YMChain LinkIntegral SU2Char HeatR HeatPair MKDecFlow MKHalf MKSplit HeatHalfJoin HeatLowPf TwoParent
open TwoSlopeTail (rho_mono anti super lower le_canc step_sq step_lo rT_sq rT_low pw_sq)
open TwoSlopeLow (tm_nn' dbl_mono dbl_nn dbl_tail d4 us_low head uu uu_nn row_cert small co_dbl)
open TwoSlopeSmall (uu_bdP hc_low pos_ge)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section tail
variable (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (bb pS P μ : R) (B M L n : Nat)
  (hP : YMChain.Pos K O P) (hPP : O.le P bb) (hPS : O.le P pS) (hP1 : O.le bb K.one) (hμ : O.le K.zero μ)
  (hB : O.le (K.mul (cN K (B + 1)) (K.mul (K.add K.one μ) pS)) (cN K B))
  (hM : O.le (K.mul (K.mul (cN K 4) (K.add K.one μ)) (pwR K pS (2 * M + 3))) K.one) (hL : M + B ≤ L) (hn : M + B + B ≤ n)

include F h1 h10 hP hPP hPS hP1 hμ hB hM hL hn in
/-- **the row n for the sequences cut at any length** -/
theorem tail_row (N : Nat) :
    O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (TwoParent.dbl K (TwoParent.yy K (MonoRef.us K (rT K (f4 K bb) L (K.mul P P)))) N (n + 1)))
      (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul bb bb) L P n)) (TwoParent.dbl K (TwoParent.yy K (MonoRef.us K (rT K (f4 K bb) L (K.mul P P)))) N n)) := by
  have hP0 := O.le_trans _ _ _ hP.1 hPP
  have P1 := O.le_trans _ _ _ hPP hP1
  have a0 := O.mul_nonneg _ _ hP.1 hP.1
  have b0 := O.mul_nonneg _ _ hP0 hP0
  have ab := mul_mono K O P bb P bb hP.1 hP0 hPP hPP
  have b1 := mul_le_one K O h1 _ _ hP0 hP1 hP1
  have a1 := O.le_trans _ _ _ ab b1
  have r00 : O.le K.zero (K.mul (K.mul P P) P) := O.mul_nonneg _ _ a0 hP.1
  have s0 : ∀ k, O.le K.zero (MonoRef.step (K.mul P P) (K.mul bb bb) L k) := fun k => by
    cases MonoRef.step_or (K.mul P P) (K.mul bb bb) L k with
    | inl e => rw [e]; exact a0
    | inr e => rw [e]; exact b0
  have s1 : ∀ k, O.le (MonoRef.step (K.mul P P) (K.mul bb bb) L k) K.one := fun k => by
    cases MonoRef.step_or (K.mul P P) (K.mul bb bb) L k with
    | inl e => rw [e]; exact a1
    | inr e => rw [e]; exact b1
  have sa : ∀ k, O.le (K.mul P P) (MonoRef.step (K.mul P P) (K.mul bb bb) L k) := fun k => by
    cases MonoRef.step_or (K.mul P P) (K.mul bb bb) L k with
    | inl e => rw [e]; exact O.le_refl _
    | inr e => rw [e]; exact ab
  have sm := MonoRef.step_mono K O (K.mul P P) (K.mul bb bb) ab L
  have an : ∀ i d, O.le (rT K (K.mul bb bb) L P (i + d)) (rT K (K.mul bb bb) L P i) := anti K O _ _ r00 s0 s1
  have sp : ∀ i A, O.le (K.mul (rT K (K.mul bb bb) L P i) (rT K (K.mul bb bb) L P A)) (K.mul (K.mul (K.mul P P) P) (rT K (K.mul bb bb) L P (i + A))) :=
    fun i A => super K O _ _ r00 s0 sm A i
  have lo : ∀ A D, O.le (K.mul (pwR K (K.mul P P) D) (rT K (K.mul bb bb) L P A)) (rT K (K.mul bb bb) L P (A + D)) :=
    lower K O h1 _ _ r00 s0 (K.mul P P) a0 sa
  have t0 : ∀ k, O.le K.zero (rT K (K.mul bb bb) L P k) := MonoRef.rs_nn K O _ _ r00 s0
  have sne : ∀ k, MonoRef.step (K.mul P P) (K.mul bb bb) L k ≠ K.zero := fun k e => by
    have t := sa k
    rw [e] at t
    exact FlowStep.mul_ne K O F h10 _ _ hP.2 hP.2 (O.le_antisymm _ _ t a0)
  have tne : ∀ k, rT K (K.mul bb bb) L P k ≠ K.zero :=
    MonoRef.rs_ne K O F h10 _ _ (FlowStep.mul_ne K O F h10 _ _ (FlowStep.mul_ne K O F h10 _ _ hP.2 hP.2) hP.2) sne
  have q0 : ∀ k, O.le K.zero (rT K (f4 K bb) L (K.mul P P) k) := fun k => by
    rw [rT_sq]
    exact O.mul_nonneg _ _ (t0 k) (t0 k)
  have mu1 := UVRec.nn_add K O _ _ h1 hμ
  -- (1 + μ) pS ≤ 1
  have c1 : O.le (K.mul (K.add K.one μ) pS) K.one := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K (B + 1)) _ (B2Box.pos_succ K O h1 h10 B)
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ hB) h1) (R2aAbs.leq K O _ _ ?_)
    rw [show cN K (B + 1) = K.add K.one (cN K B) from rfl]
    lib_ring
  refine TwoParent.row_gain K O h1 (MonoRef.us K (rT K (f4 K bb) L (K.mul P P))) (rT K (f4 K bb) L (K.mul P P))
    (MonoRef.us_nn K O h1 _ q0) q0 (fun k => rfl) n B μ (rT K (K.mul bb bb) L P n) P hμ ⟨t0 n, tne n⟩ hP ?_ ?_ ?_ h10 N
  · -- (i)
    intro i A hiA
    have key : O.le (K.mul (rT K (K.mul bb bb) L P i) (rT K (K.mul bb bb) L P A)) (K.mul (rT K (K.mul bb bb) L P n) P) := by
      refine O.le_trans _ _ _ (sp i A) ?_
      cases n with
      | zero =>
        have e := an 0 (i + A)
        rw [Nat.zero_add] at e
        have p2 := O.mul_nonneg _ _ hP.1 (UVRec.to_sub K O _ _ a1)
        have x := O.mul_nonneg _ _ r00 (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ e) p2)
        refine UVRec.of_cert K O _ _ _ x ?_
        rw [show rT K (K.mul bb bb) L P 0 = K.mul (K.mul P P) P from rfl]
        lib_ring
      | succ m =>
        obtain ⟨d, hd⟩ := VQChunk.le_ex (Nat.le_of_succ_le_succ hiA)
        have e := an m d
        rw [← hd] at e
        have x := O.mul_nonneg _ _ r00 (UVRec.to_sub K O _ _ e)
        have y := O.mul_nonneg _ _ (O.mul_nonneg _ _ (UVRec.to_sub K O _ _ (sa m)) (t0 m)) hP.1
        refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ x y) ?_
        rw [show rT K (K.mul bb bb) L P (m + 1) = K.mul (MonoRef.step (K.mul P P) (K.mul bb bb) L m) (rT K (K.mul bb bb) L P m) from rfl]
        lib_ring
    rw [rT_sq, rT_sq]
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (mul_mono K O _ _ _ _ (O.mul_nonneg _ _ (t0 i) (t0 A))
      (O.mul_nonneg _ _ (t0 n) hP.1) key key)
    lib_ring
  · -- (ii)
    intro A hA
    have hA2 : M + B ≤ A := le_canc _ _ B (Nat.le_trans hn hA)
    obtain ⟨d, hd⟩ := VQChunk.le_ex hA2
    obtain ⟨e, he⟩ := VQChunk.le_ex hA
    have z1 : O.le (rT K (K.mul bb bb) L P A) (K.mul (pwR K P (2 * M + 3)) (pwR K (K.mul P P) B)) := by
      have x := an (M + B) d
      rw [← hd, rT_low K (K.mul bb bb) P L (M + B) hL, show 2 * (M + B) + 3 = 2 * M + 3 + 2 * B by lib_nat, GKS.pwR_add, ← pw_sq K P B] at x
      exact x
    have z2 := lo A B
    have z3 := an n e
    rw [← he] at z3
    have z4 := O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) mu1)
      (TuranAll.pw_mono K O h1 P pS hP.1 hPS (2 * M + 3))) hM
    have w0 := ThetaDup5.pw_nn K O (K.mul P P) a0 h1 B
    have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) mu1) (O.mul_nonneg _ _ (t0 A) (UVRec.to_sub K O _ _ z1))
    have d2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (t0 A) w0) (UVRec.to_sub K O _ _ z4)
    have s := UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ c d2) (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ z2) (UVRec.to_sub K O _ _ z3))
    rw [rT_sq]
    refine UVRec.of_cert K O _ _ _ s ?_
    generalize rT K (K.mul bb bb) L P A = x
    generalize rT K (K.mul bb bb) L P (A + B) = y
    generalize rT K (K.mul bb bb) L P n = z
    generalize pwR K (K.mul P P) B = v
    generalize pwR K P (2 * M + 3) = u
    generalize cN K 4 = q
    lib_ring
  · -- (iii)
    intro i hi
    obtain ⟨d, hd⟩ := VQChunk.le_ex hi
    have x := UVRec.to_sub K O _ _ hB
    have y := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 d) (UVRec.to_sub K O _ _ c1)
    have z := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (i + 2)) mu1) (UVRec.to_sub K O _ _ hPS)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ x y) z) ?_
    rw [show cN K (i + 2) = K.add K.one (cN K (i + 1)) from rfl, hd, SU2Char.cN_add K B d, show cN K (B + 1) = K.add K.one (cN K B) from rfl]
    lib_ring

include F h1 h10 hP hPP hPS hP1 hμ hB hM hL hn in
/-- **the row n for the product of the two-slope list** -/
theorem tail_list (N : Nat) :
    O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (n + 1)))
      (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul bb bb) L P n)) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) n)) := by
  have len : (T K (f4 K bb) L (K.mul P P) N).length = N + 1 + 2 := len_T K _ _ _ _
  have e : ∀ m, co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) m
      = TwoParent.dbl K (TwoParent.yy K (MonoRef.us K (rT K (f4 K bb) L (K.mul P P)))) (N + 2 + 1) m := fun m => by
    rw [L1Full.co_prodL K _ (N + 1) len, TwoParent.cgc_dbl K _ (N + 2) m len]
    exact TwoParent.dbl_ext K _ _ (N + 2 + 1) m (fun j hj => co_in K _ L _ N j hj)
  rw [e, e]
  exact tail_row K O F h1 h10 bb pS P μ B M L n hP hPP hPS hP1 hμ hB hM hL hn (N + 2 + 1)

end tail


/-- **constants from pS alone** -/
theorem tail_ex (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (pS : R) (hP0 : O.le K.zero pS)
    (hd : YMChain.Pos K O (K.add K.one (K.neg pS))) :
    ∃ μ L1 n1, YMChain.Pos K O μ ∧ ∀ bb P L n N, O.le bb K.one → YMChain.Pos K O P → O.le P bb → O.le P pS → L1 ≤ L → n1 ≤ n →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul bb bb) L P n)) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) n)) := by
  have hP1 : O.le pS K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  obtain ⟨μ, hμ, eμ⟩ := HeatLowPf.pdiv K O h10 F _ (cN K 2) hd (B2Box.pos_succ K O h1 h10 1)
  have big : ∀ (x C : R), YMChain.Pos K O x → ∃ m : Nat, O.le C (K.mul (cN K m) x) := fun x C hx => by
    obtain ⟨m, hm⟩ := harch x C hx.1 hx.2
    refine ⟨m, ?_⟩
    cases O.le_total C (K.mul (cN K m) x) with
    | inl a => exact a
    | inr a => exact absurd a hm
  obtain ⟨B, hB⟩ := big μ K.one hμ
  obtain ⟨M, hM⟩ := big _ (cN K 8) hd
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
  refine ⟨μ, M + B, M + B + B, hμ, fun bb P L n N hb1 hP hPB hPP hL hn => ?_⟩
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


section main
variable (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
  (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)

include F h1 h10 harch in
/-- **the rows n ≤ n1 for 0 < P ≤ 19/20** -/
theorem small_ex (n1 : Nat) : ∃ μ L2, YMChain.Pos K O μ ∧ ∀ bb P L n N, O.le bb K.one → YMChain.Pos K O P → O.le (K.mul (cN K 20) P) (cN K 19) → O.le P bb →
      L2 ≤ L → L ≤ N → n ≤ n1 →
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
  refine ⟨μ, 30 + S0 + (2 * n1 + 3 + 2 * (n1 * (n1 + 2))) + 1, hμ, fun bb P L n N hP1 hPp h19 hPP hL hN hn => ?_⟩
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
  have yn : ∀ j, O.le K.zero (yy K (uu K bb P (N0 + 1)) j) := fun j => O.mul_nonneg _ _ (c _) (uu_nn K O h1 bb P (N0 + 1) hP hPP hP1 j)
  have yb : ∀ j, O.le (yy K (uu K bb P (N0 + 1)) j) (K.mul (cN K (j + 1)) (pwR K P (2 * j))) := fun j =>
    N0CellC.mul_le_l K O _ _ _ (c _) (uu_bdP K O h1 bb P (N0 + 1) hP hPP hP1 j)
  have hr := HeatStrict.heat_strict K O h1 h10 P hPp P1 h19 ε eε (N0 + 3) J30 n
  have tl := dbl_tail K O h1 _ yn P hP P1 yb (n + 1) (N0 + 3) (d + 1)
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
  generalize dbl K (yy K (uu K bb P (N0 + 1))) (N0 + 3 + (d + 1)) (n + 1) = x
  generalize hc K P (N0 + 3) (n + 1) = z
  generalize d4 K P = δ
  generalize cN K 2 = t2
  lib_ring


include h1 in
theorem co_nn (bb : R) (hP1 : O.le bb K.one) (P : R) (L N m : Nat) (hP : O.le K.zero P) (hPP : O.le P bb) :
    O.le K.zero (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) m) := by
  rw [co_dbl]
  exact dbl_nn K O h1 _ (fun j => O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (uu_nn K O h1 bb P L hP hPP hP1 j)) _ _


variable (pS : R) (hS0 : O.le K.zero pS) (hd : YMChain.Pos K O (K.add K.one (K.neg pS)))

include F h1 h10 harch hS0 hd in
/-- **the rows n ≤ n1** -/
theorem low_ex (n1 : Nat) : ∃ μ L2, YMChain.Pos K O μ ∧ ∀ bb P L n N, O.le bb K.one → O.le P bb → O.le (cN K 19) (K.mul (cN K 20) P) → O.le P pS → L2 ≤ L → L ≤ N → n ≤ n1 →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul bb bb) L P n)) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) n)) := by
  have c := fun k => B2Box.cN_nn K O h1 k
  have hP1 : O.le pS K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  obtain ⟨ε, J, hε, ε2, HU⟩ := HeatUni.row_uni K O h1 h10 F harch pS hS0 hd
  obtain ⟨μ, hμ, eμ⟩ := pdiv K O h10 F ε (cN K 2) hε (B2Box.pos_succ K O h1 h10 1)
  obtain ⟨q0, hq0, eq0⟩ := pdiv K O h10 F (cN K 19) (cN K 20) (B2Box.pos_succ K O h1 h10 18) (B2Box.pos_succ K O h1 h10 19)
  obtain ⟨e, he, E⟩ := HeatUni.low_all K O h1 h10 q0 hq0 n1
  have pq := VLrSeq.pos_pwR K O h1 h10 q0 hq0 (2 * n1 + 3)
  have p16 := B2Box.pos_succ K O h1 h10 15
  obtain ⟨e1, he1, ee1⟩ := pdiv K O h10 F _ (cN K 16) (B2Box.pos_mul K O _ _ pq he) p16
  have hd4 : YMChain.Pos K O (d4 K pS) := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hd hd) (B2Box.pos_mul K O _ _ hd hd)
  obtain ⟨S0, HS⟩ := small K O h1 pS hS0 harch hd _ (B2Box.pos_mul K O _ _ hd4 (B2Box.pos_mul K O _ _ hμ he1))
  refine ⟨μ, J + S0 + n1 + 1, hμ, fun bb P L n N hb1 hPB h19 hPP hL hN hn => ?_⟩
  obtain ⟨t, ht⟩ := VQChunk.le_ex hL
  have hL' : L = J + S0 + n1 + t + 1 := by rw [ht]; lib_nat
  generalize hN0 : J + S0 + n1 + t = N0 at hL'
  subst hL'
  obtain ⟨d, hdN⟩ := VQChunk.le_ex hN
  have eN : N + 3 = N0 + 3 + (d + 1) := by rw [hdN]; lib_nat
  have JS : J ≤ N0 + 3 := by
    rw [← hN0, show J + S0 + n1 + t + 3 = J + (S0 + n1 + t + 3) by lib_nat]; exact Nat.le_add_right _ _
  have SS0 : S0 ≤ N0 + 3 := by
    rw [← hN0, show J + S0 + n1 + t + 3 = S0 + (J + n1 + t + 3) by lib_nat]; exact Nat.le_add_right _ _
  have n1S : n1 ≤ N0 := by
    rw [← hN0, show J + S0 + n1 + t = n1 + (J + S0 + t) by lib_nat]; exact Nat.le_add_right _ _
  have hqP : O.le q0 P := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 20) _ (B2Box.pos_succ K O h1 h10 19)
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ h19) (R2aAbs.leq K O _ _ ?_)
    rw [← eq0]
    lib_ring
  have hP := O.le_trans _ _ _ hq0.1 hqP
  have P1 := O.le_trans _ _ _ hPP hP1
  have yn : ∀ j, O.le K.zero (yy K (uu K bb P (N0 + 1)) j) := fun j => O.mul_nonneg _ _ (c _) (uu_nn K O h1 bb P (N0 + 1) hP hPB hb1 j)
  have yb : ∀ j, O.le (yy K (uu K bb P (N0 + 1)) j) (K.mul (cN K (j + 1)) (pwR K pS (2 * j))) := fun j =>
    N0CellC.mul_le_l K O _ _ _ (c _) (O.le_trans _ _ _ (uu_bdP K O h1 bb P (N0 + 1) hP hPB hb1 j) (TuranAll.pw_mono K O h1 P pS hP hPP (2 * j)))
  have hr := HU P h19 hPP (N0 + 3) JS n
  have tl := dbl_tail K O h1 _ yn pS hS0 hP1 yb (n + 1) (N0 + 3) (d + 1)
  have mn := dbl_mono K O h1 _ yn n (N0 + 3) (d + 1)
  have A0n := dbl_nn K O h1 _ yn n (N0 + 3 + (d + 1))
  have Hn := dbl_nn K O h1 _ yn n (N0 + 3)
  rw [head] at tl mn Hn
  rw [co_dbl, co_dbl, eN, rT_low K (K.mul bb bb) P (N0 + 1) n (Nat.le_trans hn (Nat.le_trans n1S (Nat.le_succ _)))]
  unfold HeatUni.RowE at hr
  rw [← eμ] at hr ε2
  have pw := ThetaDup5.pw_nn K O P hP h1 (2 * n + 3)
  refine row_cert K O h1 μ e1 _ _ _ _ _ n hμ.1 pw ?_ ?_ hr mn ?_ A0n
  · refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ε2) (O.mul_nonneg _ _ (c 2) hμ.1)) (R2aAbs.leq K O _ _ ?_)
    unfold cN
    ring_z
  · apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (d4 K pS) _ hd4
    have hs := HS (N0 + 3) SS0
    have w := O.mul_nonneg _ _ (c 2) (ThetaDup5.pw_nn K O pS hS0 h1 (N0 + 3 + (d + 1)))
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ tl) (UVRec.to_sub K O _ _ hs)) w) (R2aAbs.leq K O _ _ ?_)
    generalize pwR K pS (N0 + 3 + (d + 1)) = p1
    generalize pwR K pS (N0 + 3) = p0
    generalize dbl K (yy K (uu K bb P (N0 + 1))) (N0 + 3 + (d + 1)) (n + 1) = x
    generalize hc K P (N0 + 3) (n + 1) = z
    generalize d4 K pS = δ
    generalize cN K 2 = t2
    lib_ring
  · -- 16 e1 = q0^(2 n1 + 3) e ≤ P^(2n+3) cc ≤ 16 P^(2n+3) hc
    have cl := E n hn P hqP (N0 + 3) (Nat.succ_le_succ (Nat.le_trans hn (Nat.le_trans n1S (Nat.le_add_right N0 2))))
    rw [cc_hc] at cl
    have qp : O.le (pwR K q0 (2 * n1 + 3)) (pwR K P (2 * n + 3)) :=
      O.le_trans _ _ _ (VTh3Lo.mono K O h1 q0 P hq0.1 hqP _) (ConeBound.pw_anti K O h1 P hP P1 _ _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 3))
    have kp1 : O.le (kp K P) (cN K 16) := by
      have pp := mul_le_one K O h1 _ _ hP P1 P1
      have p2 := Tail.pw_le_one K O h1 (K.mul P P) (O.mul_nonneg _ _ hP hP) pp 2
      have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 4) (c 4)) (UVRec.to_sub K O _ _ p2)
      refine UVRec.of_cert K O _ _ _ a ?_
      rw [show cN K 16 = K.mul (cN K 4) (cN K 4) from SU2CharExp.cN_mul K 4 4]
      unfold kp
      generalize cN K 4 = f
      lib_ring
    have m1 := mul_mono K O _ _ _ _ pq.1 (O.mul_nonneg _ _ (kp_pos K O h1 h10 P ⟨hP, fun z => hq0.2 (O.le_antisymm _ _ (by rw [← z]; exact hqP) hq0.1)⟩).1 Hn) qp cl
    have m2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pw Hn) (UVRec.to_sub K O _ _ kp1)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 16) _ p16
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ m1) m2) (R2aAbs.leq K O _ _ ?_)
    rw [← ee1]
    generalize pwR K P (2 * n + 3) = u
    generalize hc K P (N0 + 3) n = z
    generalize kp K P = κ
    generalize cN K 16 = f
    lib_ring


include F h1 h10 harch hS0 hd in
/-- **every row, with constants from the start bound alone** -/
theorem all_gen : ∃ μ L1, YMChain.Pos K O μ ∧ ∀ bb P L n N, O.le bb K.one → YMChain.Pos K O P → O.le P bb → O.le P pS → L1 ≤ L → L ≤ N →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul bb bb) L P n)) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) n)) := by
  obtain ⟨μ1, L1, n1, hμ1, H1⟩ := tail_ex K O F h1 h10 harch pS hS0 hd
  obtain ⟨μ2, L2, hμ2, H2⟩ := small_ex K O F h1 h10 harch n1
  obtain ⟨μ3, L3, hμ3, H3⟩ := low_ex K O F h1 h10 harch pS hS0 hd n1
  obtain ⟨μ4, hμ4, a4, b4⟩ := pmin K O _ _ hμ1 hμ2
  obtain ⟨μ, hμ, a, b⟩ := pmin K O _ _ hμ4 hμ3
  refine ⟨μ, L1 + L2 + L3, hμ, fun bb P L n N hb1 hP hPB hPP hL hN => ?_⟩
  have An := co_nn K O h1 bb hb1 P L N (n + 1) hP.1 hPB
  have wk : ∀ ν, O.le μ ν → O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (n + 1)))
      (K.mul (K.mul (K.add K.one ν) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (n + 1))) := fun ν h =>
    UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (UVRec.to_sub K O _ _ h) (B2Box.cN_nn K O h1 (n + 1))) An) (by lib_ring)
  have l12 := Nat.le_trans (Nat.le_add_right (L1 + L2) L3) hL
  cases Nat.lt_or_ge n n1 with
  | inr h => exact O.le_trans _ _ _ (wk μ1 (O.le_trans _ _ _ a a4)) (H1 bb P L n N hb1 hP hPB hPP (Nat.le_trans (Nat.le_add_right _ _) l12) h)
  | inl h =>
    cases O.le_total (cN K 19) (K.mul (cN K 20) P) with
    | inl h19 => exact O.le_trans _ _ _ (wk μ3 b) (H3 bb P L n N hb1 hPB h19 hPP (Nat.le_trans (Nat.le_add_left _ _) hL) hN (Nat.le_of_lt h))
    | inr h19 => exact O.le_trans _ _ _ (wk μ2 (O.le_trans _ _ _ a b4)) (H2 bb P L n N hb1 hP h19 hPB (Nat.le_trans (Nat.le_add_left _ _) l12) hN (Nat.le_of_lt h))

end main

end TwoSlopeGen

#print axioms TwoSlopeGen.tail_row
#print axioms TwoSlopeGen.tail_ex
#print axioms TwoSlopeGen.small_ex
#print axioms TwoSlopeGen.low_ex
#print axioms TwoSlopeGen.all_gen
