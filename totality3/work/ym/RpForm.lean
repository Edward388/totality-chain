/-
  ym/RpForm — T45C-g5' (time 1), first half: the connected reflection form in a periodic box for the truncation limit.
  For a local observable F₀ write c(a, b) = ⟨S^a F₀ · θ S^b F₀⟩ − ⟨S^a F₀⟩⟨θ S^b F₀⟩ in the box of half size K + 1.
    ev_small   for every t₀ > 0, at all large truncation orders: Z(1) > 0 and both truncation errors are ≤ t₀ Z(1)
    form_box   **x² c(a,a) + 2xy c(a,a+k) + y² c(a+k,a+k) ≥ 0** in the limit N → ∞, for every a, k below the plane and
               all rationals x, y (ym/ObsCen.obs_cenErr divided by Z(1)³)
    cc_shift   **c(a, b + k) = c(a + k, b)** at every order (translation invariance, ym/FamObs.key)
  Valid at every coupling with the smallness data Sm (used only for Z(1) > 0).  Lean 4 core only, no axioms.
-/
import ym.LocVac

namespace RpForm

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  Indep WilsonMatch BoxLim BoxComp BoxConv ThetaShiftP LinkShift LinkMask LocBox LocFam LocInf LocAlg LocLin GapInf LocVac

theorem leo (a b d : Q) (h : ratO.le ratR.zero d) (e : d = ratR.add b (ratR.neg a)) : ratO.le a b :=
  RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ e h)

theorem sbo {a b : Q} (h : ratO.le a b) : ratO.le ratR.zero (ratR.add b (ratR.neg a)) := TMZ.nn_sub_of_le ratR ratO _ _ h

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the partition function is positive and the truncation errors are relatively small at all large orders** -/
theorem ev_small (hN : 0 < G.N) (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y) (K : Nat)
    (t0 : Q) (ht0 : ratPos.nn t0) (ht00 : t0 ≠ ratR.zero) :
    ∃ N0, ∀ N, N0 ≤ N →
      ratO.le ratR.zero (ZNG G h (K + 1) β (mpC oneQ) N) ∧ ZNG G h (K + 1) β (mpC oneQ) N ≠ ratR.zero ∧
      ratO.le ratR.zero (ZNAbs.TT (K + 1) β N) ∧
      ratO.le (ZNAbs.TT (K + 1) β N) (ratR.mul t0 (ZNG G h (K + 1) β (mpC oneQ) N)) ∧
      ratO.le (LatLimU.TN (K + 1) β N) (ratR.mul t0 (ZNG G h (K + 1) β (mpC oneQ) N)) := by
  obtain ⟨P, hP⟩ := BoxGap.plaq_pos K
  obtain ⟨c, τc, hc, hc0, hτ, hτ0, hcτ⟩ := zpos ms sm.hms sm.hms0 (K + 1)
  have hβ' : ratO.le ratR.zero β := (sm.sc 0).hβ
  have hct : ratPos.nn (ratR.mul c t0) := ratPos.nn_mul _ _ (nn0 hc) ht0
  have hct0 : ratR.mul c t0 ≠ ratR.zero := LibCRealOrd.mul_ne_zero' ratR ratPos ratOF hc0 ht00
  have hbP : ratPos.nn (ratR.mul β (LatBd.bA (K + 1))) := nn0 (ratO.mul_nonneg _ _ hβ' (LatBd.bA_nn (K + 1)))
  obtain ⟨N2, hN2⟩ := TruncErr.T_small (ratR.mul β (LatBd.bA (K + 1))) (ratR.mul c t0) hbP hct hct0 1
  obtain ⟨N3, hN3⟩ := TruncErr.T_small β (ratR.mul c t0) (nn0 hβ') hct hct0 P
  obtain ⟨N4, hN4⟩ := ZLowN.z_eventually G h hh hN (K + 1) (BoxGap.links_pos K) P hP β (nn0 hβ') mf ms
    (fun N => (sm.sc N).hmε) sm.hms sm.hmsN c τc hτ hτ0 hcτ
  refine ⟨N2 + N3 + N4, fun N hNN => ?_⟩
  obtain ⟨j, ej⟩ := LibNatSub.le_ex hNN
  have hTN : ratO.le (LatLimU.TN (K + 1) β N) (ratR.mul c t0) := by
    have t := hN2 (N3 + N4 + j)
    rw [show N2 + (N3 + N4 + j) = N by rw [ej]; lib_nat] at t
    exact t
  have hTT : ratO.le (ZNAbs.TT (K + 1) β N) (ratR.mul c t0) := by
    have t := hN3 (N2 + N4 + j)
    rw [show N3 + (N2 + N4 + j) = N by rw [ej]; lib_nat, ← hP] at t
    exact t
  have hzc : ratO.le c (ZNG G h (K + 1) β (mpC oneQ) N) := by
    have t := hN4 (N2 + N3 + j)
    rw [show N4 + (N2 + N3 + j) = N by rw [ej]; lib_nat] at t
    exact t
  have hz : ratO.le ratR.zero (ZNG G h (K + 1) β (mpC oneQ) N) := ratO.le_trans _ _ _ hc hzc
  have hz0 : (ZNG G h (K + 1) β (mpC oneQ) N) ≠ ratR.zero := LibCRealInv.ne_ge ratR ratPos ratOF ⟨nn0 hc, hc0⟩ hzc
  have hctz : ratO.le (ratR.mul c t0) (ratR.mul t0 (ZNG G h (K + 1) β (mpC oneQ) N)) :=
    leo _ _ _ (ratO.mul_nonneg _ _ (le0 ht0) (sbo hzc)) (by lib_ring)
  exact ⟨hz, hz0, GapWilsonN.T_nn β hβ' N _, ratO.le_trans _ _ _ hTT hctz, ratO.le_trans _ _ _ hTN hctz⟩

/-- c(a, b) in the box of half size K + 1 -/
def cc (β : Q) (F0 : Nat → MP) (a b K N : Nat) : Q :=
  GapRnn.conn G h (K + 1) β (lo G F0 a (K + 1)) (mir G F0 b (K + 1)) N

theorem form_alg (x y s z3 i g1 g2 g3 c1 c2 c3 Ec E : Q) (hi : ratO.le ratR.zero i) (hs : ratO.le ratR.zero s)
    (e1 : ratR.mul i g1 = c1) (e2 : ratR.mul i g2 = c2) (e3 : ratR.mul i g3 = c3) (eE : ratR.mul i (ratR.mul z3 E) = E)
    (hEc : ratO.le Ec (ratR.mul z3 E))
    (f : ratO.le (ratR.neg (ratR.mul s Ec)) (ApproxCS.qf x y g1 g2 g3)) :
    ratO.le (ratR.neg (ratR.mul s E)) (ApproxCS.qf x y c1 c2 c3) := by
  have m1 := ratO.mul_nonneg _ _ hi (TMZ.nn_add ratR ratO _ _ (sbo f) (ratO.mul_nonneg _ _ hs (sbo hEc)))
  refine leo _ _ _ m1 ?_
  rw [← e1, ← e2, ← e3]
  have t : ratR.add (ApproxCS.qf x y (ratR.mul i g1) (ratR.mul i g2) (ratR.mul i g3)) (ratR.neg (ratR.neg (ratR.mul s E))) =
      ratR.add (ApproxCS.qf x y (ratR.mul i g1) (ratR.mul i g2) (ratR.mul i g3)) (ratR.mul s (ratR.mul i (ratR.mul z3 E))) := by
    rw [eE]
    generalize ApproxCS.qf x y (ratR.mul i g1) (ratR.mul i g2) (ratR.mul i g3) = q
    lib_ring
  rw [t]
  unfold ApproxCS.qf
  lib_ring

include hh in
/-- **the connected reflection form is nonnegative in the limit of the truncation order** -/
theorem form_box (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x0 y0 : Q) (sm : Sm β mf κf ms κs u x0 y0)
    (w m : Nat) (Lk : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m Lk F0) (a k K : Nat) (hw : w ≤ K + 1)
    (hak : a + k + (m + 1) < K + 1) (x y : Q) :
    RNonneg (fun N => ApproxCS.qf x y (cc G h β F0 a a K N) (cc G h β F0 a (a + k) K N) (cc G h β F0 (a + k) (a + k) K N)) := by
  intro e he
  have hβ' : ratO.le ratR.zero β := (sm.sc 0).hβ
  have hF := LinkMask.low_of_link G.N (K + 1) m Lk lc.lb.tm (F0 (K + 1)) (lc.vars K hw)
  have hK2 : K + 1 ≤ 2 * K + 2 := Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat)
  have ha' : a + k < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right (a + k) (m + 1)) hak
  have ha : a < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a k) ha'
  obtain ⟨b, eb'⟩ := LibNatSub.le_ex (Nat.le_trans ha hK2 : a + 1 ≤ 2 * K + 2)
  obtain ⟨b', eb''⟩ := LibNatSub.le_ex (Nat.le_trans ha' hK2 : a + k + 1 ≤ 2 * K + 2)
  have eb : a + b + 1 = 2 * K + 2 := (show a + b + 1 = a + 1 + b by lib_nat).trans eb'.symm
  have ebb : a + k + b' + 1 = 2 * K + 2 := (show a + k + b' + 1 = a + k + 1 + b' by lib_nat).trans eb''.symm
  obtain ⟨px, hpx, ex⟩ := CSErrQ.absQ x
  obtain ⟨py, hpy, ey⟩ := CSErrQ.absQ y
  have hs0 : ratO.le ratR.zero (ratR.add px py) := TMZ.nn_add ratR ratO _ _ (le0 hpx) (le0 hpy)
  have hs : ratO.le ratR.zero (ratR.mul (ratR.add px py) (ratR.add px py)) := ratO.mul_nonneg _ _ hs0 hs0
  obtain ⟨E, hE, hE0, hE1, hSE⟩ := GapPick.pick _ e hs he.1 he.2
  obtain ⟨t0, ht0, ht00, _, hEt⟩ := GapT0.t0_pick E hE hE0 hE1
  obtain ⟨N0, hev⟩ := ev_small G h hh hN β mf κf ms κs u x0 y0 sm K t0 ht0 ht00
  refine ⟨N0, fun N hNN => ?_⟩
  obtain ⟨hz, hz0, hT0, hTT, hTN⟩ := hev N hNN
  have ba := CertSubL.bd_O G h hh hgrp hOX hN K (F0 (K + 1)) (lc.bd K hw) a
  have ba' := CertSubL.bd_O G h hh hgrp hOX hN K (F0 (K + 1)) (lc.bd K hw) (a + k)
  have hm0 : ratO.le ratR.zero (mf N) := (sm.sc N).hm
  have za := ZNAbs.zn_abs G h hh hN (K + 1) (BoxGap.links_pos K) β hβ' N (mf N) (sm.sc N).hmε hm0 _ ba
  have za' := ZNAbs.zn_abs G h hh hN (K + 1) (BoxGap.links_pos K) β hβ' N (mf N) (sm.sc N).hmε hm0 _ ba'
  have f := ObsCen.obs_cenErr G h hh hgrp hOX hN hB K β (nn0 hβ') N (FamObs.O G.N K (F0 (K + 1))) (m + 1)
    (fun t ht => FamObs.fam_hV G.N K m (F0 (K + 1)) hF t ht)
    (fun a b ha e => FamObs.fam_hθ G.N K m (F0 (K + 1)) a b ha e)
    (fun t _ => CertSubL.bd_O G h hh hgrp hOX hN K (F0 (K + 1)) (lc.bd K hw) t)
    (fun a1 a2 b1 b2 k hk ha2 e1 e2 => FamObs.fam_hsym G h hh hgrp hOX K β N m (F0 (K + 1)) hF a1 a2 b1 b2 k hk ha2 e1 e2)
    a (a + k) b b' k hak rfl eb ebb _ _ hz (Or.inl rfl) za.1 za.2 za'.1 za'.2 x y px py hpx hpy ex ey
  have hEc := GapNormN.ecen_norm _ _ _ t0 E hz (le0 ht0) hT0 hTT hTN hEt
  have c1 := GapRnn.i3_gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) a) N)
    (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) b) N)
    (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K (F0 (K + 1)) a) (FamObs.O G.N K (F0 (K + 1)) b)) N) hz0
  have c2 := GapRnn.i3_gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) a) N)
    (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) b') N)
    (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K (F0 (K + 1)) a) (FamObs.O G.N K (F0 (K + 1)) b')) N) hz0
  have c3 := GapRnn.i3_gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) (a + k)) N)
    (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) b') N)
    (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K (F0 (K + 1)) (a + k)) (FamObs.O G.N K (F0 (K + 1)) b')) N) hz0
  have r := form_alg x y _ _ _ _ _ _ _ _ _ _ E (NormCen.i3_nn _ hz hz0) hs c1 c2 c3 (GapNormN.e_cube _ E hz0) hEc f
  have g1 : NormCen.gN (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) a) N)
      (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) b) N)
      (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K (F0 (K + 1)) a) (FamObs.O G.N K (F0 (K + 1)) b)) N) = cc G h β F0 a a K N := by
    rw [FamObs.O_lo G.N K (F0 (K + 1)) a ha, FamObs.O_hi G.N K (F0 (K + 1)) a b ha eb] <;> rfl
  have g2 : NormCen.gN (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) a) N)
      (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) b') N)
      (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K (F0 (K + 1)) a) (FamObs.O G.N K (F0 (K + 1)) b')) N) = cc G h β F0 a (a + k) K N := by
    rw [FamObs.O_lo G.N K (F0 (K + 1)) a ha, FamObs.O_hi G.N K (F0 (K + 1)) (a + k) b' ha' ebb] <;> rfl
  have g3 : NormCen.gN (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) (a + k)) N)
      (ZNG G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) b') N)
      (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K (F0 (K + 1)) (a + k)) (FamObs.O G.N K (F0 (K + 1)) b')) N) =
      cc G h β F0 (a + k) (a + k) K N := by
    rw [FamObs.O_lo G.N K (F0 (K + 1)) (a + k) ha', FamObs.O_hi G.N K (F0 (K + 1)) (a + k) b' ha' ebb] <;> rfl
  rw [g1, g2, g3] at r
  show ratO.le (ratR.neg e) _
  exact ratO.le_trans _ _ _ (leo _ _ _ (sbo hSE) (by lib_ring)) r

include hh in
/-- **translation invariance of the connected correlation**: c(a, b + k) = c(a + k, b) -/
theorem cc_shift (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hB : 0 < 2 * G.N * G.N) (β : Q)
    (w m : Nat) (Lk : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m Lk F0) (a b k K N : Nat) (hw : w ≤ K + 1)
    (hmk : m + b + k + 1 < K + 1) : cc G h β F0 a (b + k) K N = cc G h β F0 (a + k) b K N := by
  have hF := LinkMask.low_of_link G.N (K + 1) m Lk lc.lb.tm (F0 (K + 1)) (lc.vars K hw)
  have hK2 : K + 1 ≤ 2 * K + 2 := Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat)
  have l1 : m + b + k < K + 1 := Nat.lt_of_succ_lt hmk
  have l2 : m + b < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) l1
  have l3 : m + (b + k) < K + 1 := by rw [← Nat.add_assoc]; exact l1
  have key := FamObs.key G h hh hgrp hOX K β N (sPow G.N K a (F0 (K + 1))) (sPow G.N K b (F0 (K + 1))) (m + b) k hmk
    (vars_sPow G.N K b m (F0 (K + 1)) (Nat.lt_of_lt_of_le l2 hK2) hF)
  rw [← FamObs.sPow_add, ← FamObs.sPow_add] at key
  have q : latSeqG G h (K + 1) β (mpMul (lo G F0 a (K + 1)) (mir G F0 (b + k) (K + 1))) N =
      latSeqG G h (K + 1) β (mpMul (lo G F0 (a + k) (K + 1)) (mir G F0 b (K + 1))) N := by
    show qdiv (ZNG G h (K + 1) β (mpMul (sPow G.N K a (F0 (K + 1))) (subst (LatLim.sθL G.N (K + 1)) (sPow G.N K (b + k) (F0 (K + 1))))) N) _ =
      qdiv (ZNG G h (K + 1) β (mpMul (sPow G.N K (a + k) (F0 (K + 1))) (subst (LatLim.sθL G.N (K + 1)) (sPow G.N K b (F0 (K + 1))))) N) _
    rw [key]
  show ratR.add (latSeqG G h (K + 1) β (mpMul (lo G F0 a (K + 1)) (mir G F0 (b + k) (K + 1))) N)
      (ratR.neg (ratR.mul (latSeqG G h (K + 1) β (lo G F0 a (K + 1)) N) (latSeqG G h (K + 1) β (mir G F0 (b + k) (K + 1)) N))) =
    ratR.add (latSeqG G h (K + 1) β (mpMul (lo G F0 (a + k) (K + 1)) (mir G F0 b (K + 1))) N)
      (ratR.neg (ratR.mul (latSeqG G h (K + 1) β (lo G F0 (a + k) (K + 1)) N) (latSeqG G h (K + 1) β (mir G F0 b (K + 1)) N)))
  rw [q, lat_lo G h hh hgrp hOX β F0 a K N, lat_lo G h hh hgrp hOX β F0 (a + k) K N,
    lat_mir G h hh hgrp hOX hB β w m Lk F0 lc (b + k) K N hw l3, lat_mir G h hh hgrp hOX hB β w m Lk F0 lc b K N hw l2]

end

end RpForm

#print axioms RpForm.ev_small
#print axioms RpForm.form_alg
#print axioms RpForm.form_box
#print axioms RpForm.cc_shift
