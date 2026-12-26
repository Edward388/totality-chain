/-
  ym/SlopeFlow — T45, MK-start: the Migdal–Kadanoff flow below a two-slope reference whose second slope β is separate from the start pS.
  In ym/MKHalf and ym/MKDecPf one number P0 was the start bound and the second slope.  Here pS ≤ β ≤ 1, and β may be as close to 1 as
  the compared list needs:
    half_gen    the gain of one product as a comparison of lists, for every β, from the rows of ym/LenLin.all_lin
    gains2      the factors ζ, η of the two products, from pS and L alone; ηζ < 1
    two_step    one full step of the flow keeps the reference form, P ↦ ηζP
    flow2       all steps
    enter2      **there is one number C0 such that, whenever n (1−pS) ≥ 2³² and L = 16n + C0, every v-good list of length N0 below
                T((β²)⁴) L (pS⁴), pS ≤ β ≤ 1, with the end condition (β²)^(4(N0+1−L)) ≤ e, 2e² ≤ 1 − β², reaches x_1 ≤ 2 ε x_0 after
                finitely many steps, for every ε > 0**
  The end condition is on the start list only.  Status: a statement about the list recursion, not about the lattice measure.
  Hypothesis on the ordered field: Archimedean.  Lean 4 core only, no axioms.
-/
import ym.EndGood
import ym.MKDecPf

namespace SlopeFlow

open YMChain LinkIntegral SU2Char HeatPair MKDecFlow MKHalf MKSplit HeatHalfJoin HeatLowPf TwoSlopeSmall
open MKDecPf (rT_scale)
open UVRec (to_sub of_cert)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the gain of one product; the target is assumed v-good -/
def HG (F : OField.OF K O) (β pS : R) (L : Nat) (η : R) : Prop :=
  ∀ (P : R) (N : Nat), O.le K.zero P → P ≠ K.zero → O.le P pS → L ≤ N → L1Full.Good K O (T K (K.mul β β) L (K.mul η P) (2 * N + 2)) →
    FlowCmp.Below K O (L1Full.prodL K (T K (f4 K β) L (K.mul P P) N) (N + 1)) (T K (K.mul β β) L (K.mul η P) (2 * N + 2))

/-- the rows of ym/LenLin.all_lin at a fixed L -/
def Rows (μ pS : R) (L : Nat) : Prop :=
  ∀ bb P m N, O.le bb K.one → YMChain.Pos K O P → O.le P bb → O.le P pS → L ≤ N →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (m + 1))) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) (m + 1)))
        (K.mul (K.mul (cN K (m + 2)) (rT K (K.mul bb bb) L P m)) (co K (L1Full.prodL K (T K (f4 K bb) L (K.mul P P) N) (N + 1)) m))

section main
variable (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include F h1 h10 in
theorem half_gen (pS μ : R) (L : Nat) (hμ : YMChain.Pos K O μ) (H : Rows K O μ pS L) : ∃ ε, YMChain.Pos K O ε ∧ O.le (K.mul (cN K 2) ε) K.one ∧
    ∀ β η, O.le pS β → O.le β K.one → O.le K.zero η → η ≠ K.zero → O.le η K.one →
    O.le (K.add K.one (K.neg ε)) (pwR K η (2 * L + 3)) → HG K O F β pS L η := by
  obtain ⟨ν, hν, νμ, ν1⟩ := pmin K O _ _ hμ (⟨h1, h10⟩ : YMChain.Pos K O K.one)
  obtain ⟨ε, hε, eε⟩ := pdiv K O h10 F ν (cN K 2) hν (B2Box.pos_succ K O h1 h10 1)
  rw [← eε] at νμ ν1
  refine ⟨ε, hε, ν1, fun β η hSβ hβ1 hη hηn hη1 hηε P N hP hPn hPP hLN gU => ?_⟩
  have hPB := O.le_trans _ _ _ hPP hSβ
  have c := fun k => B2Box.cN_nn K O h1 k
  refine FlowCmp.ratio_formB K O F _ _ (2 * N + 2 + 1 + 2) (HeatSecondStep.len_prodL K _ (N + 1)) (len_T K _ _ _ _) gU
    (fun k => TwoSlopeGen.co_nn K O h1 β hβ1 P L N k hP hPB) (fun n => ?_)
  have A0 := TwoSlopeGen.co_nn K O h1 β hβ1 P L N n hP hPB
  have A1 := TwoSlopeGen.co_nn K O h1 β hβ1 P L N (n + 1) hP hPB
  cases Nat.lt_or_ge (n + 1) (2 * N + 2 + 3) with
  | inr h =>
    have z : co K (L1Full.prodL K (T K (f4 K β) L (K.mul P P) N) (N + 1)) (n + 1) = K.zero :=
      HeatLR.co_out K _ _ (by rw [HeatSecondStep.len_prodL K _ (N + 1)]; exact h)
    rw [z]
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.mul_nonneg _ _ A0 (gU.1 (n + 1)))
  | inl h =>
    have r := H β P n N hβ1 ⟨hP, hPn⟩ hPB hPP hLN
    have w0 := ThetaDup5.pw_nn K O η hη h1 (wt L n)
    have w1 := O.le_trans _ _ _ hηε (ConeBound.pw_anti K O h1 η hη hη1 _ _ (wt_le L n))
    -- 1 ≤ (1 + μ) η^wt
    have m1 := UVRec.nn_add K O _ _ h1 hμ.1
    have g : O.le K.one (K.mul (K.add K.one μ) (pwR K η (wt L n))) := by
      have s1 := O.mul_nonneg _ _ m1 (UVRec.to_sub K O _ _ w1)
      have e1 : O.le K.zero (K.add K.one (K.neg ε)) := by
        refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ν1) hε.1) (R2aAbs.leq K O _ _ ?_)
        unfold cN
        ring_z
      have s2 := O.mul_nonneg _ _ (UVRec.to_sub K O _ _ νμ) e1
      have s3 := O.mul_nonneg _ _ hε.1 (UVRec.to_sub K O _ _ ν1)
      refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ s1 s2) s3) ?_
      generalize pwR K η (wt L n) = w
      unfold cN
      ring_z
    have us0 : O.le K.zero (MonoRef.us K (rT K (K.mul β β) L (K.mul η P)) n) := by
      have a := gU.1 n
      rw [co_in K _ L _ (2 * N + 2) n (Nat.lt_of_succ_lt h)] at a
      exact B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 n) a
    rw [co_in K _ L _ (2 * N + 2) n (Nat.lt_of_succ_lt h), co_in K _ L _ (2 * N + 2) (n + 1) h,
      show MonoRef.us K (rT K (K.mul β β) L (K.mul η P)) (n + 1)
        = K.mul (rT K (K.mul β β) L (K.mul η P) n) (MonoRef.us K (rT K (K.mul β β) L (K.mul η P)) n) from rfl, rT_scale K _ L η P n]
    have s := O.mul_nonneg _ _ us0 (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ w0 (UVRec.to_sub K O _ _ r))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c (n + 1)) A1) (UVRec.to_sub K O _ _ g)))
    refine UVRec.of_cert K O _ _ _ s ?_
    show K.add (K.mul _ (K.mul (cN K (n + 2)) _)) _ = _
    generalize MonoRef.us K (rT K (K.mul β β) L (K.mul η P)) n = u
    generalize co K (L1Full.prodL K (T K (f4 K β) L (K.mul P P) N) (N + 1)) (n + 1) = x1
    generalize co K (L1Full.prodL K (T K (f4 K β) L (K.mul P P) N) (N + 1)) n = x0
    generalize pwR K η (wt L n) = w
    generalize rT K (K.mul β β) L P n = v
    generalize cN K (n + 1) = a
    generalize cN K (n + 2) = b
    lib_ring


include F h1 h10 in
/-- **the factors of the two products, from pS and L alone** -/
theorem gains2 (pS μ1 μ2 : R) (L : Nat) (hμ1 : YMChain.Pos K O μ1) (hμ2 : YMChain.Pos K O μ2) (H1 : Rows K O μ1 (K.mul pS pS) L)
    (H2 : Rows K O μ2 pS L) (hS0 : O.le K.zero pS) :
    ∃ ζ η, O.le K.zero ζ ∧ ζ ≠ K.zero ∧ O.le ζ K.one ∧ O.le K.zero η ∧ η ≠ K.zero ∧ O.le η K.one ∧
    YMChain.Pos K O (K.add K.one (K.neg (K.mul η ζ))) ∧
    ∀ β, O.le pS β → O.le β K.one → HG K O F (K.mul β β) (K.mul pS pS) L (K.mul ζ ζ) ∧ HG K O F β pS L η := by
  obtain ⟨ε1, hε1, e12, G1⟩ := half_gen K O F h1 h10 _ μ1 L hμ1 H1
  obtain ⟨ε2, hε2, e22, G2⟩ := half_gen K O F h1 h10 _ μ2 L hμ2 H2
  obtain ⟨ζ, z0, zn, zd, hz⟩ := eta_ex K O h1 h10 F ε1 hε1 e12 (4 * L + 5)
  obtain ⟨η, e0, en, ed, he⟩ := eta_ex K O h1 h10 F ε2 hε2 e22 (2 * L + 2)
  have z1 : O.le ζ K.one := VThetaLo.le_of_sub_nn K O _ _ zd.1
  have η1 : O.le η K.one := VThetaLo.le_of_sub_nn K O _ _ ed.1
  rw [show 4 * L + 5 + 1 = 2 * (2 * L + 3) by lib_nat, ← TwoSlopeTail.pw_sq K ζ] at hz
  have hθ : YMChain.Pos K O (K.add K.one (K.neg (K.mul η ζ))) :=
    pos_ge K O _ _ ed (UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ e0 zd.1) (by lib_ring))
  refine ⟨ζ, η, z0, zn, z1, e0, en, η1, hθ, fun β hSβ hβ1 => ⟨?_, G2 β η hSβ hβ1 e0 en η1 he⟩⟩
  have hβ := O.le_trans _ _ _ hS0 hSβ
  exact G1 (K.mul β β) (K.mul ζ ζ) (mul_mono K O _ _ _ _ hS0 hβ hSβ hSβ) (mul_le_one K O h1 _ _ hβ hβ1 hβ1) (O.mul_nonneg _ _ z0 z0)
    (FlowStep.mul_ne K O F h10 _ _ zn zn) (mul_le_one K O h1 _ _ z0 z1 z1) hz

section flow
variable (β e pS ζ η : R) (M L : Nat) (hβ : YMChain.Pos K O β) (hβ1 : O.le β K.one) (hSβ : O.le pS β) (hS : YMChain.Pos K O pS)
  (hE : O.le (pwR K (K.mul β β) (4 * M)) e) (hE2 : O.le (K.add (K.mul e e) (K.mul e e)) (K.add K.one (K.neg (K.mul β β))))
  (hM : 1 ≤ M) (hL : 1 ≤ L)
  (hζ : O.le K.zero ζ) (hζn : ζ ≠ K.zero) (hζ1 : O.le ζ K.one) (hη : O.le K.zero η) (hηn : η ≠ K.zero) (hη1 : O.le η K.one)
  (H1 : HG K O F (K.mul β β) (K.mul pS pS) L (K.mul ζ ζ)) (H2 : HG K O F β pS L η)

theorem p8 (β : R) : K.mul (f4 K β) (f4 K β) = pwR K (K.mul β β) 4 := by
  rw [WindowLin.pw4]
  unfold f4
  lib_ring

theorem p4 (β : R) : f4 K β = pwR K (K.mul β β) 2 := by
  show _ = K.mul (K.mul K.one (K.mul β β)) (K.mul β β)
  unfold f4
  lib_ring

theorem p2 (β : R) : K.mul β β = pwR K (K.mul β β) 1 := by
  show _ = K.mul K.one (K.mul β β)
  lib_ring

theorem one_N (L N M' : Nat) (hL : 1 ≤ L) (hM : 1 ≤ M') (hN : N + 1 = L + M') : 1 ≤ N :=
  Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add hL hM) (Nat.le_of_eq hN.symm))

theorem L_N (L N M' : Nat) (hM : 1 ≤ M') (hN : N + 1 = L + M') : L ≤ N :=
  Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hM L) (Nat.le_of_eq hN.symm))

include F h1 h10 hβ hβ1 hE hE2 hM hL in
/-- the reference lists of a full step are v-good -/
theorem ref_good (P : R) (hP : YMChain.Pos K O P) (hPβ : O.le P β) (N M' : Nat) (hN : N + 1 = L + M') (hMM : M ≤ M') :
    L1Full.Good K O (T K (K.mul (f4 K β) (f4 K β)) L (f4 K P) N) ∧ FlowStep.ANoninc K O (T K (K.mul (f4 K β) (f4 K β)) L (f4 K P) N) := by
  have M1 := Nat.le_trans hM hMM
  have f := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hP hP) (B2Box.pos_mul K O _ _ hP hP)
  have g := f4_mono K O _ _ hP.1 hPβ
  exact EndGood.t_end K O F h1 h10 β e M hβ hβ1 hE hE2 4 (by decide) _ (p8 K β) _ f
    (mul_mono K O _ _ _ _ f.1 (O.le_trans _ _ _ f.1 g) g g) L N M' hN M1 (one_N L N M' hL M1 hN) (Nat.mul_le_mul_left 4 hMM)

include F h1 h10 hβ hβ1 hSβ hE hE2 hM hL hζ hζn hζ1 hη hηn hη1 H1 H2 in
/-- **one full step** -/
theorem two_step (P : R) (N M' : Nat) (hP : YMChain.Pos K O P) (hPP : O.le P pS) (hN : N + 1 = L + M') (hMM : M ≤ M') :
    FlowCmp.Below K O (FlowStep.mk K O F (T K (K.mul (f4 K β) (f4 K β)) L (f4 K P) N) (N + 1))
      (T K (K.mul (f4 K β) (f4 K β)) L (f4 K (K.mul η (K.mul ζ P))) (4 * N + 6)) := by
  have M1 := Nat.le_trans hM hMM
  have hLN := L_N L N M' M1 hN
  have hPβ := O.le_trans _ _ _ hPP hSβ
  have PP := B2Box.pos_mul K O _ _ hP hP
  have zp : YMChain.Pos K O (K.mul ζ P) := B2Box.pos_mul K O _ _ ⟨hζ, hζn⟩ hP
  have sh : ∀ x y z : R, O.le K.zero x → O.le x K.one → O.le K.zero y → O.le y z → O.le (K.mul x y) z := fun x y z x0 x1 y0 yz =>
    O.le_trans _ _ _ (mul_mono K O x K.one y y x0 y0 x1 (O.le_refl _)) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) yz)
  have zS := sh ζ P pS hζ hζ1 hP.1 hPP
  have zβ := O.le_trans _ _ _ zS hSβ
  have ep : YMChain.Pos K O (K.mul η (K.mul ζ P)) := B2Box.pos_mul K O _ _ ⟨hη, hηn⟩ zp
  have eβ := sh η _ β hη hη1 zp.1 zβ
  have zz := mul_mono K O _ β _ β zp.1 hβ.1 zβ zβ
  have up' : N ≤ 2 * N + 2 := Nat.le_trans (Nat.le_add_right N (N + 2)) (Nat.le_of_eq (by lib_nat))
  have n2 : 2 * N + 2 + 1 = L + (L + 2 * M' + 1) := by
    rw [show 2 * N + 2 + 1 = 2 * (N + 1) + 1 by lib_nat, hN]
    lib_nat
  have n4 : 2 * (2 * N + 2) + 2 + 1 = L + (3 * L + 4 * M' + 3) := by
    rw [show 2 * (2 * N + 2) + 2 + 1 = 4 * (N + 1) + 3 by lib_nat, hN]
    lib_nat
  have ⟨gX, _⟩ := ref_good K O F h1 h10 β e M L hβ hβ1 hE hE2 hM hL P hP hPβ N M' hN hMM
  have ⟨gY, _⟩ := EndGood.t_end K O F h1 h10 β e M hβ hβ1 hE hE2 2 (by decide) (f4 K β) (p4 K β) (K.mul (K.mul ζ P) (K.mul ζ P))
    (B2Box.pos_mul K O _ _ zp zp) (mul_mono K O _ _ _ _ (O.mul_nonneg _ _ zp.1 zp.1) (O.mul_nonneg _ _ hβ.1 hβ.1) zz zz) L (2 * N + 2) _ n2
    (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _)) (by
      refine Nat.le_trans (Nat.mul_le_mul_left 4 hMM) ?_
      rw [show 2 * (L + 2 * M' + 1) = 4 * M' + (2 * L + 2) by lib_nat]
      exact Nat.le_add_right _ _)
  have ⟨gU, _⟩ := EndGood.t_end K O F h1 h10 β e M hβ hβ1 hE hE2 1 (by decide) (K.mul β β) (p2 K β) (K.mul η (K.mul ζ P)) ep
    (mul_mono K O _ _ _ _ ep.1 hβ.1 eβ eβ) L (2 * (2 * N + 2) + 2) _ n4
    (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _)) (by
      refine Nat.le_trans (Nat.mul_le_mul_left 4 hMM) ?_
      rw [show 1 * (3 * L + 4 * M' + 3) = 4 * M' + (3 * L + 3) by lib_nat]
      exact Nat.le_add_right _ _)
  -- first product
  have c1 := H1 (K.mul P P) N PP.1 PP.2 (mul_mono K O _ _ _ _ hP.1 (O.le_trans _ _ _ hP.1 hPP) hPP hPP) hLN (by
    rw [show K.mul (K.mul ζ ζ) (K.mul P P) = K.mul (K.mul ζ P) (K.mul ζ P) by lib_ring]
    exact gY)
  rw [show K.mul (K.mul ζ ζ) (K.mul P P) = K.mul (K.mul ζ P) (K.mul ζ P) by lib_ring] at c1
  -- second product
  have c2 := H2 (K.mul ζ P) (2 * N + 2) zp.1 zp.2 zS (Nat.le_trans hLN up') gU
  have eb : f4 K (K.mul β β) = K.mul (f4 K β) (f4 K β) := f4_mul K β β
  rw [eb] at c1
  have gZ := L1Full.Good_prod K O _ gX (N + 1) (len_T K _ _ _ _) F
  have lZ : (L1Full.prodL K (T K (K.mul (f4 K β) (f4 K β)) L (f4 K P) N) (N + 1)).length = 2 * N + 2 + 1 + 2 :=
    HeatSecondStep.len_prodL K _ _
  have c3 := below_trans K O _ _ _ (prod_cmp K O F _ _ gZ gY (2 * N + 2 + 1) lZ (len_T K _ _ _ _) c1) c2
  have c4 := dec_below K O F h1 h10 _ L _ _ _ c3
  have en : 2 * (2 * N + 2) + 2 = 4 * N + 6 := by lib_nat
  rw [eb, en] at c4
  exact c4

include F h1 h10 hβ hβ1 hSβ hS hE hE2 hM hL hζ hζn hζ1 hη hηn hη1 H1 H2 in
/-- **all steps** -/
theorem flow2 (N0 : Nat) (hN : N0 + 1 = L + M) (X : List R) (hXg : L1Full.Good K O X)
    (hXa : FlowStep.ANoninc K O X) (hXl : X.length = N0 + 1 + 2)
    (hb : FlowCmp.Below K O X (T K (K.mul (f4 K β) (f4 K β)) L (f4 K pS) N0)) :
    ∀ k, L1Full.Good K O (FlowIter.itX K O F X (N0 + 1) k) ∧ FlowStep.ANoninc K O (FlowIter.itX K O F X (N0 + 1) k) ∧
      (FlowIter.itX K O F X (N0 + 1) k).length = lev N0 k + 1 + 2 ∧
      FlowCmp.Below K O (FlowIter.itX K O F X (N0 + 1) k)
        (T K (K.mul (f4 K β) (f4 K β)) L (f4 K (K.mul (pwR K (K.mul η ζ) k) pS)) (lev N0 k))
  | 0 => by
    refine ⟨hXg, hXa, hXl, ?_⟩
    have e : K.mul (pwR K (K.mul η ζ) 0) pS = pS := by
      show K.mul K.one pS = pS
      lib_ring
    rw [e]
    exact hb
  | k + 1 => by
    have ⟨xg, xa, xl, xb⟩ := flow2 N0 hN X hXg hXa hXl hb k
    have ⟨q0, qn, q1⟩ := pk_facts K O F h1 h10 pS (K.mul η ζ) hS.1 hS.2 (O.mul_nonneg _ _ hη hζ)
      (FlowStep.mul_ne K O F h10 _ _ hηn hζn) (mul_le_one K O h1 _ _ hη hη1 hζ1) k
    obtain ⟨d, hd⟩ := VQChunk.le_ex (lev_ge N0 k)
    have hk : lev N0 k + 1 = L + (M + d) := by
      rw [hd, show N0 + d + 1 = N0 + 1 + d by lib_nat, hN]
      lib_nat
    have ⟨tg, ta⟩ := ref_good K O F h1 h10 β e M L hβ hβ1 hE hE2 hM hL _ ⟨q0, qn⟩ (O.le_trans _ _ _ q1 hSβ) (lev N0 k) (M + d) hk (Nat.le_add_right _ _)
    have fx := FlowStep.flow_step K O F h1 h10 _ xg _ xl xa
    have c := FlowCmp.mk_cmp K O F h1 h10 _ _ xg tg _ xl (len_T K _ _ _ _) ta xb
    have g := two_step K O F h1 h10 β e pS ζ η M L hβ hβ1 hSβ hE hE2 hM hL hζ hζn hζ1 hη hηn hη1 H1 H2 _ (lev N0 k) (M + d) ⟨q0, qn⟩ q1 hk (Nat.le_add_right _ _)
    have e : K.mul (pwR K (K.mul η ζ) (k + 1)) pS = K.mul η (K.mul ζ (K.mul (pwR K (K.mul η ζ) k) pS)) := by
      show K.mul (K.mul (pwR K (K.mul η ζ) k) (K.mul η ζ)) pS = _
      lib_ring
    show L1Full.Good K O (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k)) ∧
      FlowStep.ANoninc K O (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k)) ∧
      (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k)).length = 4 * lev N0 k + 6 + 1 + 2 ∧
      FlowCmp.Below K O (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k))
        (T K (K.mul (f4 K β) (f4 K β)) L (f4 K (K.mul (pwR K (K.mul η ζ) (k + 1)) pS)) (4 * lev N0 k + 6))
    rw [itM_lev, e]
    exact ⟨fx.1, fx.2, FlowStep.len_mk K O F _ _, below_trans K O _ _ _ c g⟩

end flow

include h1 in
/-- strong coupling from the form of the flow -/
theorem enter_of (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (b pS ζ η : R) (L N0 : Nat) (lv : Nat → Nat)
    (hpS0 : O.le K.zero pS) (hpSn : pS ≠ K.zero) (hpS1 : O.le pS K.one) (h10 : K.one ≠ K.zero)
    (hζ : O.le K.zero ζ) (hζn : ζ ≠ K.zero) (hζ1 : O.le ζ K.one) (hη : O.le K.zero η) (hηn : η ≠ K.zero) (hη1 : O.le η K.one)
    (hθ : YMChain.Pos K O (K.add K.one (K.neg (K.mul η ζ)))) (X : List R)
    (flow : ∀ k, L1Full.Good K O (FlowIter.itX K O F X (N0 + 1) k) ∧ FlowStep.ANoninc K O (FlowIter.itX K O F X (N0 + 1) k) ∧
      (FlowIter.itX K O F X (N0 + 1) k).length = lv k + 1 + 2 ∧
      FlowCmp.Below K O (FlowIter.itX K O F X (N0 + 1) k) (T K b L (f4 K (K.mul (pwR K (K.mul η ζ) k) pS)) (lv k)))
    (ε : R) (hε : YMChain.Pos K O ε) :
    ∃ k, O.le (co K (FlowIter.itX K O F X (N0 + 1) k) 1)
      (K.mul (K.add K.one K.one) (K.mul ε (co K (FlowIter.itX K O F X (N0 + 1) k) 0))) := by
  have t0 := O.mul_nonneg _ _ hη hζ
  obtain ⟨k, hk⟩ := pw_small K O h1 harch (K.mul η ζ) ε t0 hθ hε
  refine ⟨k, ?_⟩
  have ⟨xg, _, _, xb⟩ := flow k
  have ⟨q0, _, q1⟩ := pk_facts K O F h1 h10 pS (K.mul η ζ) hpS0 hpSn t0 (FlowStep.mul_ne K O F h10 _ _ hηn hζn)
    (mul_le_one K O h1 _ _ hη hη1 hζ1) k
  have r := first_ratio K O h1 _ L _ _ (f4_nn K O _ q0) _ xb
  have w := AreaLower.pw_nn K O (K.mul η ζ) t0 h1 k
  have qk : O.le (K.mul (pwR K (K.mul η ζ) k) pS) ε :=
    O.le_trans _ _ _ (mul_mono K O _ _ _ _ w h1 (O.le_refl _) hpS1) (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) hk)
  have ql := O.le_trans _ _ _ q1 hpS1
  generalize K.mul (pwR K (K.mul η ζ) k) pS = q at q0 ql qk r
  -- x·q ≤ q for 0 ≤ x ≤ 1
  have sh : ∀ x y : R, O.le K.zero x → O.le x K.one → O.le y q → O.le K.zero y → O.le (K.mul x y) q := fun x y x0 x1 yq y0 =>
    O.le_trans _ _ _ (mul_mono K O x K.one y y x0 y0 x1 (O.le_refl _)) (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) yq)
  have qq0 := O.mul_nonneg _ _ q0 q0
  have qq1 := mul_le_one K O h1 _ _ q0 ql ql
  have a0 := f4_nn K O _ q0
  have a1 := mul_le_one K O h1 _ _ qq0 qq1 qq1
  have aq : O.le (f4 K q) q := sh _ _ qq0 qq1 (sh _ _ q0 ql (O.le_refl _) q0) qq0
  have cube := O.le_trans _ _ _ (sh (K.mul (f4 K q) (f4 K q)) (f4 K q) (O.mul_nonneg _ _ a0 a0) (mul_le_one K O h1 _ _ a0 a1 a1) aq a0) qk
  refine O.le_trans _ _ _ r ?_
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ h1 h1) (O.mul_nonneg _ _ (to_sub K O _ _ cube) (xg.1 0))) (by lib_ring)


include F h1 h10 in
/-- **strong coupling after finitely many steps, with a second slope of our choice** -/
theorem enter2 (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) :
    ∃ C0 : Nat, ∀ (pS : R) (n : Nat), YMChain.Pos K O pS → YMChain.Pos K O (K.add K.one (K.neg pS)) →
      O.le (cN K (2 ^ (16 + 16))) (K.mul (cN K n) (K.add K.one (K.neg pS))) → ∀ (L : Nat), 16 * n + C0 ≤ L → 1 ≤ L →
      ∀ (β e : R) (M N0 : Nat), O.le pS β → O.le β K.one → 1 ≤ M → N0 + 1 = L + M →
      O.le (pwR K (K.mul β β) (4 * M)) e → O.le (K.add (K.mul e e) (K.mul e e)) (K.add K.one (K.neg (K.mul β β))) →
      ∀ (X : List R), L1Full.Good K O X → FlowStep.ANoninc K O X → X.length = N0 + 1 + 2 →
      FlowCmp.Below K O X (T K (K.mul (f4 K β) (f4 K β)) L (f4 K pS) N0) → ∀ ε, YMChain.Pos K O ε →
        ∃ k, O.le (co K (FlowIter.itX K O F X (N0 + 1) k) 1)
          (K.mul (K.add K.one K.one) (K.mul ε (co K (FlowIter.itX K O F X (N0 + 1) k) 0))) := by
  obtain ⟨C0, HC⟩ := LenLin.all_lin K O h1 h10 F harch
  refine ⟨C0, fun pS n hS hd hK L hL hL1 β e M N0 hSβ hβ1 hM hN hE hE2 X hXg hXa hXl hb ε hε => ?_⟩
  have S1 : O.le pS K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have ss := MKDecPf.sq_pos K O h1 pS hS.1 hd
  obtain ⟨μ2, hμ2, H2⟩ := HC pS n hS.1 hd hK
  obtain ⟨μ1, hμ1, H1⟩ := HC (K.mul pS pS) n (O.mul_nonneg _ _ hS.1 hS.1) ss
    (O.le_trans _ _ _ hK (N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 n) (WindowLin.one_sq K O pS hS.1 S1)))
  obtain ⟨ζ, η, z0, zn, z1, e0, en, e1, hθ, G⟩ := gains2 K O F h1 h10 pS μ1 μ2 L hμ1 hμ2
    (fun bb P m N a b c d g => H1 bb P L m N a b c d hL g) (fun bb P m N a b c d g => H2 bb P L m N a b c d hL g) hS.1
  have ⟨G1, G2⟩ := G β hSβ hβ1
  have hβ : YMChain.Pos K O β := ⟨O.le_trans _ _ _ hS.1 hSβ, fun z => hS.2 (O.le_antisymm _ _ (by rw [← z]; exact hSβ) hS.1)⟩
  exact enter_of K O F h1 harch _ pS ζ η L N0 (lev N0) hS.1 hS.2 S1 h10 z0 zn z1 e0 en e1 hθ X
    (flow2 K O F h1 h10 β e pS ζ η M L hβ hβ1 hSβ hS hE hE2 hM hL1 z0 zn z1 e0 en e1 G1 G2 N0 hN X hXg hXa hXl hb) ε hε

end main

end SlopeFlow

#print axioms SlopeFlow.half_gen
#print axioms SlopeFlow.gains2
#print axioms SlopeFlow.two_step
#print axioms SlopeFlow.flow2
#print axioms SlopeFlow.enter_of
#print axioms SlopeFlow.enter2
