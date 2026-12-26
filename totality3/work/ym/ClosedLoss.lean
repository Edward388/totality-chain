/-
  ym/ClosedLoss — T45, CL1-b3, step 4b, route 3, step 3-5b1g: a condition on the partition functions without flux only.
  Loss4 g r: for the box with the sides 4 (r_i + 1), at the coupling β = 2 g, Z(side / 2)² ≤ (1017/1000) Z for each of the four sides.
  The new observation: a flux through the time gives a ratio in [0, 1], and one doubling of the time with the loss c turns the ratio v into
  at least 1 − (g1/2) (1 − v)², where g1 ≥ 2/(2 − (c − 1)²).  So the two sides of one flux plane take the ratio from 0 to about 1/2 and then to
  about 7/8, with no information on the fluxes.
    step3z     the doubling of the side 3 with a bound of the ratio Zq / Z only
    loss_start **Loss4 for a box gives Start (ym/ClosedCyc) for the box with all sides doubled 5 times**
    loss_all   **ratS (k + 5 + j) β ≥ 99/100 for all j**, in the limit of the order of truncation, if Loss4 holds for the box of side 2^k, k ≥ 2
    LossCell   the open statement: at every coupling some box satisfies Loss4;  loss_use: what it gives
  The constants are printed by tools/closedloss.py.  Lean 4 core only, no axioms.
-/
import ym.ClosedWide

namespace ClosedLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim LossLim FluxSwap ClosedStep ClosedCyc ClosedWide
open TwistBox (St)

/-! ## one doubling with one ratio -/

/-- the conditions on the constants: v and v' bound the ratio Zq / Z before and after -/
structure CondZ (c c' : Q × Q × Q × Q) (v v' g1 : Q) : Prop where
  c0 : ratO.le ratR.zero c.1 ∧ ratO.le ratR.zero c.2.1 ∧ ratO.le ratR.zero c.2.2.1 ∧ ratO.le ratR.zero c.2.2.2
  g0 : ratO.le ratR.zero g1
  v1 : ratO.le v ratR.one
  h1 : ratO.le (ratR.add ratR.one ratR.one) (ratR.mul g1 (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul (ratR.add c.2.2.2 (ratR.neg ratR.one)) (ratR.add c.2.2.2 (ratR.neg ratR.one))))))
  e0 : ratO.le (ratR.mul (ratR.mul c.1 c.1) g1) c'.1
  e1 : ratO.le (ratR.mul (ratR.mul c.2.1 c.2.1) g1) c'.2.1
  e2 : ratO.le (ratR.mul (ratR.mul c.2.2.1 c.2.2.1) g1) c'.2.2.1
  e3 : ratO.le g1 c'.2.2.2
  f2 : ratO.le (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) v') (ratR.mul g1 (ratR.mul (ratR.add ratR.one (ratR.neg v)) (ratR.add ratR.one (ratR.neg v))))) (ratR.add ratR.one ratR.one)

/-- a ratio bounded by a constant ≤ 0 -/
theorem zero_le (x : Q) (hx : ratO.le x ratR.zero) (A B : Sq) (hA : Nb A) (hB : Nb B) : Le (cm x A) B := by
  refine le_of _ _ (fun m => ?_)
  have p := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hx) (hA.2 m)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ p (hB.2 m)) (R2aAbs.leq ratR ratO _ _ ?_)
  unfold cm
  lib_ring

variable (g : Q) (hg : ratO.le ratR.zero g)

include hg in
/-- **one doubling of the side 3, with the ratio Zq / Z only** -/
theorem step3z (r : St) (c c' u : Q × Q × Q × Q) (v' g1 e : Q) (he : ratO.le e ratR.zero) (h : Sta g r c u) (q : CondZ c c' u.2.1 v' g1) :
    Sta g (r.1, r.2.1, r.2.2.1, dd r.2.2.2) c' (e, v', e, e) := by
  obtain ⟨a, b, d, t⟩ := r
  obtain ⟨c0, c1, c2, c3⟩ := c
  obtain ⟨u1, u2, u3, u4⟩ := u
  obtain ⟨c0', c1', c2', c3'⟩ := c'
  have hβ := b2_nn g hg
  have B : ∀ (s : St) (_ : Big s) (F : List (Nat × Nat)), Nb (PF s F (b2 g)) := fun s hs F => pf_nb s hs F (b2 g) hβ
  have L1 : Big (bb (a, b, d, t)) := ⟨sd_big a, sd_big b, sd_big d, sd_big t⟩
  have L2 : Big (bb (a, b, d, dd t)) := ⟨sd_big a, sd_big b, sd_big d, sd_big (dd t)⟩
  have pn : ∀ n m, An (sd a, sd b, sd d) g s0 n m = PF (sd a, sd b, sd d, n + 1) F0 (b2 g) m := fun n m => pn_0 m (sd a, sd b, sd d) n g
  have pq : ∀ n m, Cn (sd a, sd b, sd d) g s0 n m = PF (sd a, sd b, sd d, n + 1) Fq (b2 g) m := fun n m => pn_q m (sd a, sd b, sd d) n g
  have lz : Loss (sd a, sd b, sd d) g s0 (ratR.add ratR.one (ratR.add c3 (ratR.neg ratR.one))) t :=
    le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (dd t) m).symm) (fun m => by
      show ratR.mul c3 (PF (sd a, sd b, sd d, dd (dd t) + 1) F0 (b2 g) m) = _
      rw [pn (dd (dd t)) m]
      lib_ring) h.l3
  have G1 : Le (sq (PF (bb (a, b, d, t)) F0 (b2 g))) (cm g1 (PF (bb (a, b, d, dd t)) F0 (b2 g))) :=
    gain _ _ (B _ L1 _) _ g1 q.g0 q.h1 (le_cg _ _ _ _ (fun m => by rw [pn]; rfl) (fun m => by rw [pn, pn]; rfl) (loss_sq (sd a, sd b, sd d) g s0 hg s0_ab _ t lz))
  have Rq : Le (cm v' (PF (bb (a, b, d, dd t)) F0 (b2 g))) (PF (bb (a, b, d, dd t)) Fq (b2 g)) :=
    time_st _ _ _ _ (B _ L1 _) (B _ L2 _) (B _ L1 _).bd u2 v' g1 q.g0 q.v1 q.f2 h.rq
      (le_cg _ _ _ _ (fun _ => rfl) (fun m => by unfold Ya; rw [pn, pq]; rfl) (ya_nn (sd a, sd b, sd d) g s0 hg s0_ab (dd t))) G1
      (le_cg _ _ _ _ (fun m => by unfold Ya; rw [pn, pq]; rfl) (fun m => by unfold Ya; rw [pn, pq]; rfl) (ya_dbl (sd a, sd b, sd d) g s0 hg s0_ab (dd t)))
  refine ⟨?_, ?_, ?_, ?_, zero_le e he _ _ (B _ L2 _) (B _ L2 _), Rq, zero_le e he _ _ (B _ L2 _) (B _ L2 _), zero_le e he _ _ (B _ L2 _) (B _ L2 _)⟩
  · exact other _ _ _ _ (B (hd a, sd b, sd d, sd t) ⟨hd_big a, sd_big b, sd_big d, sd_big t⟩ _) (B (hd a, sd b, sd d, sd (dd t)) ⟨hd_big a, sd_big b, sd_big d, sd_big (dd t)⟩ _) (B _ L1 _) (B _ L2 _)
      c0 c0' g1 q.c0.1 q.e0 h.l0 (dbl0 g hg (hd a, sd b, sd d) (dd t)) G1
  · exact other _ _ _ _ (B (sd a, hd b, sd d, sd t) ⟨sd_big a, hd_big b, sd_big d, sd_big t⟩ _) (B (sd a, hd b, sd d, sd (dd t)) ⟨sd_big a, hd_big b, sd_big d, sd_big (dd t)⟩ _) (B _ L1 _) (B _ L2 _)
      c1 c1' g1 q.c0.2.1 q.e1 h.l1 (dbl0 g hg (sd a, hd b, sd d) (dd t)) G1
  · exact other _ _ _ _ (B (sd a, sd b, hd d, sd t) ⟨sd_big a, sd_big b, hd_big d, sd_big t⟩ _) (B (sd a, sd b, hd d, sd (dd t)) ⟨sd_big a, sd_big b, hd_big d, sd_big (dd t)⟩ _) (B _ L1 _) (B _ L2 _)
      c2 c2' g1 q.c0.2.2.1 q.e2 h.l2 (dbl0 g hg (sd a, sd b, hd d) (dd t)) G1
  · exact le_tran _ _ _ G1 (cm_mono _ _ q.e3 _ (B _ L2 _))

/-! ## the constants -/

theorem z1 : CondZ (l 10170, l 10170, l 10170, l 10170) (l 10345, l 10345, l 10345, l 10002) (l 0) (l 4999) (l 10002) where
  c0 := ⟨le_dec .z (.l 10170) (by decide +kernel), le_dec .z (.l 10170) (by decide +kernel), le_dec .z (.l 10170) (by decide +kernel), le_dec .z (.l 10170) (by decide +kernel)⟩
  g0 := le_dec .z (.l 10002) (by decide +kernel)
  v1 := le_dec (.l 0) .o (by decide +kernel)
  h1 := le_dec (.add .o .o) (.mul (.l 10002) (.add (.add .o .o) (.neg (.mul (.add (.l 10170) (.neg .o)) (.add (.l 10170) (.neg .o)))))) (by decide +kernel)
  e0 := le_dec (.mul (.mul (.l 10170) (.l 10170)) (.l 10002)) (.l 10345) (by decide +kernel)
  e1 := le_dec (.mul (.mul (.l 10170) (.l 10170)) (.l 10002)) (.l 10345) (by decide +kernel)
  e2 := le_dec (.mul (.mul (.l 10170) (.l 10170)) (.l 10002)) (.l 10345) (by decide +kernel)
  e3 := le_dec (.l 10002) (.l 10002) (by decide +kernel)
  f2 := le_dec (.add (.mul (.add .o .o) (.l 4999)) (.mul (.l 10002) (.mul (.add .o (.neg (.l 0))) (.add .o (.neg (.l 0)))))) (.add .o .o) (by decide +kernel)

theorem z2 : CondZ (l 10002, l 10345, l 10345, l 10345) (l 10011, l 10709, l 10709, l 10006) (l 4999) (l 8748) (l 10006) where
  c0 := ⟨le_dec .z (.l 10002) (by decide +kernel), le_dec .z (.l 10345) (by decide +kernel), le_dec .z (.l 10345) (by decide +kernel), le_dec .z (.l 10345) (by decide +kernel)⟩
  g0 := le_dec .z (.l 10006) (by decide +kernel)
  v1 := le_dec (.l 4999) .o (by decide +kernel)
  h1 := le_dec (.add .o .o) (.mul (.l 10006) (.add (.add .o .o) (.neg (.mul (.add (.l 10345) (.neg .o)) (.add (.l 10345) (.neg .o)))))) (by decide +kernel)
  e0 := le_dec (.mul (.mul (.l 10002) (.l 10002)) (.l 10006)) (.l 10011) (by decide +kernel)
  e1 := le_dec (.mul (.mul (.l 10345) (.l 10345)) (.l 10006)) (.l 10709) (by decide +kernel)
  e2 := le_dec (.mul (.mul (.l 10345) (.l 10345)) (.l 10006)) (.l 10709) (by decide +kernel)
  e3 := le_dec (.l 10006) (.l 10006) (by decide +kernel)
  f2 := le_dec (.add (.mul (.add .o .o) (.l 8748)) (.mul (.l 10006) (.mul (.add .o (.neg (.l 4999))) (.add .o (.neg (.l 4999)))))) (.add .o .o) (by decide +kernel)

theorem w3 : Cond (l 10709, l 10011, l 10006, l 10709) (l 8748, l 0, l 0, l 0) (l 11499, l 10049, l 10039, l 10026) (l 7460, l 4987, l 4871, l 3633) (l 10026) (l 10258) (l 11432) :=
  cond_of (.l 10709) (.l 10011) (.l 10006) (.l 10709) (.l 8748) (.l 0) (.l 0) (.l 0) (.l 11499) (.l 10049) (.l 10039) (.l 10026) (.l 7460) (.l 4987) (.l 4871) (.l 3633) (.l 10026) (.l 10258) (.l 11432) (by decide +kernel)

theorem w4 : Cond (l 10026, l 10039, l 10049, l 11499) (l 7460, l 4987, l 4871, l 3633) (l 10167, l 10194, l 10214, l 10114) (l 4749, l 8729, l 8458, l 4016) (l 10114) (l 11718) (l 13405) :=
  cond_of (.l 10026) (.l 10039) (.l 10049) (.l 11499) (.l 7460) (.l 4987) (.l 4871) (.l 3633) (.l 10167) (.l 10194) (.l 10214) (.l 10114) (.l 4749) (.l 8729) (.l 8458) (.l 4016) (.l 10114) (.l 11718) (.l 13405) (by decide +kernel)

theorem w5 : Cond (l 10194, l 10167, l 10114, l 10214) (l 8729, l 4749, l 4016, l 8458) (l 10395, l 10340, l 10233, l 10003) (l 7508, l 8620, l 8183, l 6143) (l 10003) (l 10148) (l 11457) :=
  cond_of (.l 10194) (.l 10167) (.l 10114) (.l 10214) (.l 8729) (.l 4749) (.l 4016) (.l 8458) (.l 10395) (.l 10340) (.l 10233) (.l 10003) (.l 7508) (.l 8620) (.l 8183) (.l 6143) (.l 10003) (.l 10148) (.l 11457) (by decide +kernel)

theorem w6 : Cond (l 10340, l 10395, l 10003, l 10233) (l 8620, l 7508, l 6143, l 8183) (l 10695, l 10809, l 10010, l 10003) (l 7299, l 9689, l 9242, l 6745) (l 10003) (l 10179) (l 11601) :=
  cond_of (.l 10340) (.l 10395) (.l 10003) (.l 10233) (.l 8620) (.l 7508) (.l 6143) (.l 8183) (.l 10695) (.l 10809) (.l 10010) (.l 10003) (.l 7299) (.l 9689) (.l 9242) (.l 6745) (.l 10003) (.l 10179) (.l 11601) (by decide +kernel)

theorem w7 : Cond (l 10003, l 10010, l 10809, l 10695) (l 7299, l 9689, l 9242, l 6745) (l 10032, l 10046, l 11713, l 10025) (l 4750, l 9995, l 9967, l 4734) (l 10025) (l 11215) (l 13701) :=
  cond_of (.l 10003) (.l 10010) (.l 10809) (.l 10695) (.l 7299) (.l 9689) (.l 9242) (.l 6745) (.l 10032) (.l 10046) (.l 11713) (.l 10025) (.l 4750) (.l 9995) (.l 9967) (.l 4734) (.l 10025) (.l 11215) (.l 13701) (by decide +kernel)

theorem w8 : Cond (l 10046, l 10032, l 10025, l 11713) (l 9995, l 4750, l 4734, l 9967) (l 10243, l 10215, l 10200, l 10149) (l 9841, l 8601, l 8592, l 8455) (l 10149) (l 10151) (l 10006) :=
  cond_of (.l 10046) (.l 10032) (.l 10025) (.l 11713) (.l 9995) (.l 4750) (.l 4734) (.l 9967) (.l 10243) (.l 10215) (.l 10200) (.l 10149) (.l 9841) (.l 8601) (.l 8592) (.l 8455) (.l 10149) (.l 10151) (.l 10006) (by decide +kernel)

theorem w9 : Cond (l 10149, l 10200, l 10215, l 10243) (l 9841, l 8601, l 8592, l 8455) (l 10304, l 10408, l 10438, l 10003) (l 9675, l 9902, l 9900, l 9578) (l 10003) (l 10009) (l 10162) :=
  cond_of (.l 10149) (.l 10200) (.l 10215) (.l 10243) (.l 9841) (.l 8601) (.l 8592) (.l 8455) (.l 10304) (.l 10408) (.l 10438) (.l 10003) (.l 9675) (.l 9902) (.l 9900) (.l 9578) (.l 10003) (.l 10009) (.l 10162) (by decide +kernel)

theorem w10 : Cond (l 10408, l 10304, l 10003, l 10438) (l 9902, l 9675, l 9578, l 9900) (l 10844, l 10628, l 10017, l 10010) (l 9790, l 9994, l 9991, l 9781) (l 10010) (l 10015) (l 10099) :=
  cond_of (.l 10408) (.l 10304) (.l 10003) (.l 10438) (.l 9902) (.l 9675) (.l 9578) (.l 9900) (.l 10844) (.l 10628) (.l 10017) (.l 10010) (.l 9790) (.l 9994) (.l 9991) (.l 9781) (.l 10010) (.l 10015) (.l 10099) (by decide +kernel)

theorem w11 : Cond (l 10010, l 10017, l 10628, l 10844) (l 9790, l 9994, l 9991, l 9781) (l 10057, l 10071, l 11337, l 10036) (l 9528, l 9999, l 9999, l 9527) (l 10036) (l 10059) (l 10215) :=
  cond_of (.l 10010) (.l 10017) (.l 10628) (.l 10844) (.l 9790) (.l 9994) (.l 9991) (.l 9781) (.l 10057) (.l 10071) (.l 11337) (.l 10036) (.l 9528) (.l 9999) (.l 9999) (.l 9527) (.l 10036) (.l 10059) (.l 10215) (by decide +kernel)

theorem w12 : Cond (l 10071, l 10057, l 10036, l 11337) (l 9999, l 9528, l 9527, l 9999) (l 10235, l 10207, l 10164, l 10091) (l 9907, l 9988, l 9988, l 9895) (l 10091) (l 10091) (l 10002) :=
  cond_of (.l 10071) (.l 10057) (.l 10036) (.l 11337) (.l 9999) (.l 9528) (.l 9527) (.l 9999) (.l 10235) (.l 10207) (.l 10164) (.l 10091) (.l 9907) (.l 9988) (.l 9988) (.l 9895) (.l 10091) (.l 10091) (.l 10002) (by decide +kernel)

theorem w13 : Cond (l 10091, l 10164, l 10207, l 10235) (l 9907, l 9988, l 9988, l 9895) (l 10186, l 10334, l 10422, l 10003) (l 9808, l 9999, l 9999, l 9807) (l 10003) (l 10006) (l 10094) :=
  cond_of (.l 10091) (.l 10164) (.l 10207) (.l 10235) (.l 9907) (.l 9988) (.l 9988) (.l 9895) (.l 10186) (.l 10334) (.l 10422) (.l 10003) (.l 9808) (.l 9999) (.l 9999) (.l 9807) (.l 10003) (.l 10006) (.l 10094) (by decide +kernel)

theorem w14 : Cond (l 10334, l 10186, l 10003, l 10422) (l 9999, l 9808, l 9807, l 9999) (l 10689, l 10385, l 10016, l 10009) (l 9988, l 9998, l 9998, l 9986) (l 10009) (l 10010) (l 10002) :=
  cond_of (.l 10334) (.l 10186) (.l 10003) (.l 10422) (.l 9999) (.l 9808) (.l 9807) (.l 9999) (.l 10689) (.l 10385) (.l 10016) (.l 10009) (.l 9988) (.l 9998) (.l 9998) (.l 9986) (.l 10009) (.l 10010) (.l 10002) (by decide +kernel)

theorem w15 : Cond (l 10009, l 10016, l 10385, l 10689) (l 9988, l 9998, l 9998, l 9986) (l 10043, l 10057, l 10811, l 10024) (l 9951, l 9999, l 9999, l 9950) (l 10024) (l 10025) (l 10013) :=
  cond_of (.l 10009) (.l 10016) (.l 10385) (.l 10689) (.l 9988) (.l 9998) (.l 9998) (.l 9986) (.l 10043) (.l 10057) (.l 10811) (.l 10024) (.l 9951) (.l 9999) (.l 9999) (.l 9950) (.l 10024) (.l 10025) (.l 10013) (by decide +kernel)

theorem w16 : Cond (l 10057, l 10043, l 10024, l 10811) (l 9999, l 9951, l 9950, l 9999) (l 10148, l 10120, l 10082, l 10033) (l 9964, l 9999, l 9999, l 9963) (l 10033) (l 10034) (l 10002) :=
  cond_of (.l 10057) (.l 10043) (.l 10024) (.l 10811) (.l 9999) (.l 9951) (.l 9950) (.l 9999) (.l 10148) (.l 10120) (.l 10082) (.l 10033) (.l 9964) (.l 9999) (.l 9999) (.l 9963) (.l 10033) (.l 10034) (.l 10002) (by decide +kernel)

theorem w17 : Cond (l 10033, l 10082, l 10120, l 10148) (l 9964, l 9999, l 9999, l 9963) (l 10069, l 10167, l 10244, l 10002) (l 9926, l 9999, l 9999, l 9925) (l 10002) (l 10002) (l 10037) :=
  cond_of (.l 10033) (.l 10082) (.l 10120) (.l 10148) (.l 9964) (.l 9999) (.l 9999) (.l 9963) (.l 10069) (.l 10167) (.l 10244) (.l 10002) (.l 9926) (.l 9999) (.l 9999) (.l 9925) (.l 10002) (.l 10002) (.l 10037) (by decide +kernel)

theorem w18 : Cond (l 10167, l 10069, l 10002, l 10244) (l 9999, l 9926, l 9925, l 9999) (l 10340, l 10142, l 10008, l 10003) (l 9994, l 9999, l 9999, l 9993) (l 10003) (l 10004) (l 10002) :=
  cond_of (.l 10167) (.l 10069) (.l 10002) (.l 10244) (.l 9999) (.l 9926) (.l 9925) (.l 9999) (.l 10340) (.l 10142) (.l 10008) (.l 10003) (.l 9994) (.l 9999) (.l 9999) (.l 9993) (.l 10003) (.l 10004) (.l 10002) (by decide +kernel)

theorem w19 : Cond (l 10003, l 10008, l 10142, l 10340) (l 9994, l 9999, l 9999, l 9993) (l 10013, l 10023, l 10293, l 10006) (l 9981, l 9999, l 9999, l 9980) (l 10006) (l 10007) (l 10007) :=
  cond_of (.l 10003) (.l 10008) (.l 10142) (.l 10340) (.l 9994) (.l 9999) (.l 9999) (.l 9993) (.l 10013) (.l 10023) (.l 10293) (.l 10006) (.l 9981) (.l 9999) (.l 9999) (.l 9980) (.l 10006) (.l 10007) (.l 10007) (by decide +kernel)

theorem w20 : Cond (l 10023, l 10013, l 10006, l 10293) (l 9999, l 9981, l 9980, l 9999) (l 10052, l 10032, l 10018, l 10005) (l 9993, l 9999, l 9999, l 9992) (l 10005) (l 10005) (l 10002) :=
  cond_of (.l 10023) (.l 10013) (.l 10006) (.l 10293) (.l 9999) (.l 9981) (.l 9980) (.l 9999) (.l 10052) (.l 10032) (.l 10018) (.l 10005) (.l 9993) (.l 9999) (.l 9999) (.l 9992) (.l 10005) (.l 10005) (.l 10002) (by decide +kernel)

/-! ## the first cycle -/

include hg in
/-- the first cycle, with the order 3, 0, 2, 1 of the sides -/
theorem cycz (r : St) (c c1 c2 c3 u3 c4 u4 : Q4) (e v v1 v2 g1 g2 a3 b3 k3 a4 b4 k4 : Q) (he : ratO.le e ratR.zero) (h : Sta g r c (e, v, e, e))
    (q1 : CondZ c c1 v v1 g1) (q2 : CondZ (xR c1) c2 v1 v2 g2) (q3 : Cond (xA c2) (v2, e, e, e) c3 u3 a3 b3 k3) (q4 : Cond (xR c3) u3 c4 u4 a4 b4 k4) :
    Sta g (d4 r) (xA c4) (xA u4) := by
  obtain ⟨a, b, d, t⟩ := r
  have h1 := step3z g hg (a, b, d, t) _ _ _ _ _ e he h q1
  have h3 := step3z g hg (dd t, d, b, a) _ _ _ _ _ e he (ex_a g _ _ _ (ex_b g _ _ _ h1)) q2
  have h5 := step3 g hg (d, dd t, dd a, b) _ _ _ _ _ _ _ (ex_a g _ _ _ h3) q3
  have h7 := step3 g hg (dd b, dd a, dd t, d) _ _ _ _ _ _ _ (ex_a g _ _ _ (ex_b g _ _ _ h5)) q4
  exact ex_a g _ _ _ h7

/-! ## the condition without flux -/

/-- **the finite condition: four losses of partition functions without flux** -/
structure Loss4 (g : Q) (r : St) : Prop where
  l0 : Le (sq (PF (hd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2) F0 (b2 g))) (cm (l 10170) (PF (bb r) F0 (b2 g)))
  l1 : Le (sq (PF (sd r.1, hd r.2.1, sd r.2.2.1, sd r.2.2.2) F0 (b2 g))) (cm (l 10170) (PF (bb r) F0 (b2 g)))
  l2 : Le (sq (PF (sd r.1, sd r.2.1, hd r.2.2.1, sd r.2.2.2) F0 (b2 g))) (cm (l 10170) (PF (bb r) F0 (b2 g)))
  l3 : Le (sq (PF (sd r.1, sd r.2.1, sd r.2.2.1, hd r.2.2.2) F0 (b2 g))) (cm (l 10170) (PF (bb r) F0 (b2 g)))

theorem l0_le : ratO.le (l 0) ratR.zero := le_dec (.l 0) .z (by decide +kernel)

include hg in
theorem loss_sta (r : St) (h : Loss4 g r) : Sta g r (l 10170, l 10170, l 10170, l 10170) (l 0, l 0, l 0, l 0) := by
  have B : ∀ F, Nb (PF (bb r) F (b2 g)) := fun F => pf_nb (bb r) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩ F (b2 g) (b2_nn g hg)
  exact ⟨h.l0, h.l1, h.l2, h.l3, zero_le _ l0_le _ _ (B _) (B _), zero_le _ l0_le _ _ (B _) (B _), zero_le _ l0_le _ _ (B _) (B _), zero_le _ l0_le _ _ (B _) (B _)⟩

include hg in
/-- **after 5 doublings of all sides the box satisfies Start** -/
theorem loss_start (r : St) (h : Loss4 g r) : Start g (it r 5) := by
  have h1 := cycz g hg r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l0_le (loss_sta g hg r h) z1 z2 w3 w4
  have h2 := cyc4 g hg (it r 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 w5 w6 w7 w8
  have h3 := cyc4 g hg (it r 2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 w9 w10 w11 w12
  have h4 := cyc4 g hg (it r 3) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 w13 w14 w15 w16
  have h5 := cyc4 g hg (it r 4) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 w17 w18 w19 w20
  exact weak g hg _ _ _ _ _ h5 (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl)

include hg in
/-- **the ratio in all boxes from 5 doublings on** -/
theorem loss_all (k n : Nat) (hn : sd n = 2 ^ k) (h : Loss4 g (n, n, n, dd n)) (j : Nat) :
    Le (fun _ => l 9900) (fun m => TwistRat.ratS (k + 5 + j) (b2 g) (od m)) := by
  have s := loss_start g hg _ h
  rw [it_box] at s
  exact rat_all g hg (k + 5) (dn n 5) (sd_pow n k hn 5) s j

/-- **the open statement** -/
def LossCell : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k n, sd n = 2 ^ k ∧ Loss4 g (n, n, n, dd n)

/-- what it gives -/
theorem loss_use (h : LossCell) (g : Q) (hg : ratO.le ratR.zero g) : ∃ k, ∀ j, Le (fun _ => l 9900) (fun m => TwistRat.ratS (k + j) (b2 g) (od m)) := by
  obtain ⟨k, n, hn, s⟩ := h g hg
  exact ⟨k + 5, loss_all g hg k n hn s⟩

end ClosedLoss

#print axioms ClosedLoss.step3z
#print axioms ClosedLoss.cycz
#print axioms ClosedLoss.loss_start
#print axioms ClosedLoss.loss_all
#print axioms ClosedLoss.loss_use
