/-
  ym/ClosedWide — T45, CL1-b3, step 4b, route 3, step 3-5b1g: a wider finite condition on one box.
  Wide g r: for the box with the sides 4 (r_i + 1), at the coupling β = 2 g, the four losses are at most 102/100 and the four flux ratios at least 1/2.
    cyc4       one cycle of the four sides for any constants that satisfy the four conditions of ym/ClosedStep
    wide_start **Wide for a box gives Start (ym/ClosedCyc) for the box with all sides doubled 5 times**
    wide_all   **ratS (k + 5 + j) β ≥ 99/100 for all j**, in the limit of the order of truncation, if Wide holds for the box of side 2^k, k ≥ 2
    WideCell   the open statement: at every coupling some box satisfies Wide;  start_wide: Start implies Wide, so this asks for less than StartCell
  So the flux ratios may start far from 1; the losses are the narrow part of the condition.
  The constants are printed by tools/closedwide.py.  Lean 4 core only, no axioms.
-/
import ym.ClosedCyc

namespace ClosedWide

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc
open TwistBox (St)

/-! ## the constants -/

theorem w1 : Cond (l 10200, l 10200, l 10200, l 10200) (l 5000, l 5000, l 5000, l 5000) (l 10408, l 10408, l 10408, l 10003) (l 1147, l 8749, l 7277, l 834) (l 10003) (l 21778) (l 20000) :=
  cond_of (.l 10200) (.l 10200) (.l 10200) (.l 10200) (.l 5000) (.l 5000) (.l 5000) (.l 5000) (.l 10408) (.l 10408) (.l 10408) (.l 10003) (.l 1147) (.l 8749) (.l 7277) (.l 834) (.l 10003) (.l 21778) (.l 20000) (by decide +kernel)

theorem w2 : Cond (l 10408, l 10408, l 10003, l 10408) (l 8749, l 1147, l 834, l 7277) (l 10843, l 10843, l 10016, l 10009) (l 7516, l 6077, l 5721, l 4299) (l 10009) (l 10184) (l 11430) :=
  cond_of (.l 10408) (.l 10408) (.l 10003) (.l 10408) (.l 8749) (.l 1147) (.l 834) (.l 7277) (.l 10843) (.l 10843) (.l 10016) (.l 10009) (.l 7516) (.l 6077) (.l 5721) (.l 4299) (.l 10009) (.l 10184) (.l 11430) (by decide +kernel)

theorem w3 : Cond (l 10009, l 10016, l 10843, l 10843) (l 7516, l 6077, l 5721, l 4299) (l 10055, l 10069, l 11800, l 10036) (l 5095, l 9227, l 8984, l 4577) (l 10036) (l 11087) (l 13305) :=
  cond_of (.l 10009) (.l 10016) (.l 10843) (.l 10843) (.l 7516) (.l 6077) (.l 5721) (.l 4299) (.l 10055) (.l 10069) (.l 11800) (.l 10036) (.l 5095) (.l 9227) (.l 8984) (.l 4577) (.l 10036) (.l 11087) (.l 13305) (by decide +kernel)

theorem w4 : Cond (l 10069, l 10055, l 10036, l 11800) (l 9227, l 5095, l 4577, l 8984) (l 10306, l 10278, l 10239, l 10165) (l 8182, l 8777, l 8470, l 6930) (l 10165) (l 10405) (l 10838) :=
  cond_of (.l 10069) (.l 10055) (.l 10036) (.l 11800) (.l 9227) (.l 5095) (.l 4577) (.l 8984) (.l 10306) (.l 10278) (.l 10239) (.l 10165) (.l 8182) (.l 8777) (.l 8470) (.l 6930) (.l 10165) (.l 10405) (.l 10838) (by decide +kernel)

theorem w5 : Cond (l 10165, l 10239, l 10278, l 10306) (l 8182, l 8777, l 8470, l 6930) (l 10338, l 10489, l 10570, l 10005) (l 6468, l 9925, l 9878, l 6389) (l 10005) (l 10349) (l 12222) :=
  cond_of (.l 10165) (.l 10239) (.l 10278) (.l 10306) (.l 8182) (.l 8777) (.l 8470) (.l 6930) (.l 10338) (.l 10489) (.l 10570) (.l 10005) (.l 6468) (.l 9925) (.l 9878) (.l 6389) (.l 10005) (.l 10349) (.l 12222) (by decide +kernel)

theorem w6 : Cond (l 10489, l 10338, l 10005, l 10570) (l 9925, l 6468, l 6389, l 9878) (l 11021, l 10706, l 10028, l 10017) (l 9828, l 9375, l 9346, l 9185) (l 10017) (l 10022) (l 10076) :=
  cond_of (.l 10489) (.l 10338) (.l 10005) (.l 10570) (.l 9925) (.l 6468) (.l 6389) (.l 9878) (.l 11021) (.l 10706) (.l 10028) (.l 10017) (.l 9828) (.l 9375) (.l 9346) (.l 9185) (.l 10017) (.l 10022) (.l 10076) (by decide +kernel)

theorem w7 : Cond (l 10017, l 10028, l 10706, l 11021) (l 9828, l 9375, l 9346, l 9185) (l 10088, l 10110, l 11523, l 10053) (l 9587, l 9980, l 9978, l 9565) (l 10053) (l 10075) (l 10176) :=
  cond_of (.l 10017) (.l 10028) (.l 10706) (.l 11021) (.l 9828) (.l 9375) (.l 9346) (.l 9185) (.l 10088) (.l 10110) (.l 11523) (.l 10053) (.l 9587) (.l 9980) (.l 9978) (.l 9565) (.l 10053) (.l 10075) (.l 10176) (by decide +kernel)

theorem w8 : Cond (l 10110, l 10088, l 10053, l 11523) (l 9980, l 9587, l 9565, l 9978) (l 10342, l 10297, l 10226, l 10118) (l 9839, l 9991, l 9990, l 9829) (l 10118) (l 10122) (l 10021) :=
  cond_of (.l 10110) (.l 10088) (.l 10053) (.l 11523) (.l 9980) (.l 9587) (.l 9565) (.l 9978) (.l 10342) (.l 10297) (.l 10226) (.l 10118) (.l 9839) (.l 9991) (.l 9990) (.l 9829) (.l 10118) (.l 10122) (.l 10021) (by decide +kernel)

theorem w9 : Cond (l 10118, l 10226, l 10297, l 10342) (l 9839, l 9991, l 9990, l 9829) (l 10244, l 10464, l 10610, l 10006) (l 9667, l 9999, l 9999, l 9666) (l 10006) (l 10014) (l 10164) :=
  cond_of (.l 10118) (.l 10226) (.l 10297) (.l 10342) (.l 9839) (.l 9991) (.l 9990) (.l 9829) (.l 10244) (.l 10464) (.l 10610) (.l 10006) (.l 9667) (.l 9999) (.l 9999) (.l 9666) (.l 10006) (.l 10014) (.l 10164) (by decide +kernel)

theorem w10 : Cond (l 10464, l 10244, l 10006, l 10610) (l 9999, l 9667, l 9666, l 9999) (l 10971, l 10514, l 10032, l 10019) (l 9979, l 9994, l 9994, l 9973) (l 10019) (l 10019) (l 10002) :=
  cond_of (.l 10464) (.l 10244) (.l 10006) (.l 10610) (.l 9999) (.l 9667) (.l 9666) (.l 9999) (.l 10971) (.l 10514) (.l 10032) (.l 10019) (.l 9979) (.l 9994) (.l 9994) (.l 9973) (.l 10019) (.l 10019) (.l 10002) (by decide +kernel)

theorem w11 : Cond (l 10019, l 10032, l 10514, l 10971) (l 9979, l 9994, l 9994, l 9973) (l 10087, l 10113, l 11108, l 10048) (l 9908, l 9999, l 9999, l 9907) (l 10048) (l 10050) (l 10022) :=
  cond_of (.l 10019) (.l 10032) (.l 10514) (.l 10971) (.l 9979) (.l 9994) (.l 9994) (.l 9973) (.l 10087) (.l 10113) (.l 11108) (.l 10048) (.l 9908) (.l 9999) (.l 9999) (.l 9907) (.l 10048) (.l 10050) (.l 10022) (by decide +kernel)

theorem w12 : Cond (l 10113, l 10087, l 10048, l 11108) (l 9999, l 9908, l 9907, l 9999) (l 10291, l 10238, l 10159, l 10062) (l 9935, l 9999, l 9999, l 9934) (l 10062) (l 10063) (l 10002) :=
  cond_of (.l 10113) (.l 10087) (.l 10048) (.l 11108) (.l 9999) (.l 9908) (.l 9907) (.l 9999) (.l 10291) (.l 10238) (.l 10159) (.l 10062) (.l 9935) (.l 9999) (.l 9999) (.l 9934) (.l 10062) (.l 10063) (.l 10002) (by decide +kernel)

theorem w13 : Cond (l 10062, l 10159, l 10238, l 10291) (l 9935, l 9999, l 9999, l 9934) (l 10130, l 10326, l 10487, l 10005) (l 9863, l 9999, l 9999, l 9862) (l 10005) (l 10007) (l 10066) :=
  cond_of (.l 10062) (.l 10159) (.l 10238) (.l 10291) (.l 9935) (.l 9999) (.l 9999) (.l 9934) (.l 10130) (.l 10326) (.l 10487) (.l 10005) (.l 9863) (.l 9999) (.l 9999) (.l 9862) (.l 10005) (.l 10007) (.l 10066) (by decide +kernel)

theorem w14 : Cond (l 10326, l 10130, l 10005, l 10487) (l 9999, l 9863, l 9862, l 9999) (l 10676, l 10275, l 10023, l 10012) (l 9986, l 9999, l 9999, l 9985) (l 10012) (l 10012) (l 10002) :=
  cond_of (.l 10326) (.l 10130) (.l 10005) (.l 10487) (.l 9999) (.l 9863) (.l 9862) (.l 9999) (.l 10676) (.l 10275) (.l 10023) (.l 10012) (.l 9986) (.l 9999) (.l 9999) (.l 9985) (.l 10012) (.l 10012) (.l 10002) (by decide +kernel)

theorem w15 : Cond (l 10012, l 10023, l 10275, l 10676) (l 9986, l 9999, l 9999, l 9985) (l 10048, l 10070, l 10582, l 10023) (l 9947, l 9999, l 9999, l 9946) (l 10023) (l 10025) (l 10015) :=
  cond_of (.l 10012) (.l 10023) (.l 10275) (.l 10676) (.l 9986) (.l 9999) (.l 9999) (.l 9985) (.l 10048) (.l 10070) (.l 10582) (.l 10023) (.l 9947) (.l 9999) (.l 9999) (.l 9946) (.l 10023) (.l 10025) (.l 10015) (by decide +kernel)

theorem w16 : Cond (l 10070, l 10048, l 10023, l 10582) (l 9999, l 9947, l 9946, l 9999) (l 10158, l 10114, l 10064, l 10017) (l 9980, l 9999, l 9999, l 9979) (l 10017) (l 10018) (l 10002) :=
  cond_of (.l 10070) (.l 10048) (.l 10023) (.l 10582) (.l 9999) (.l 9947) (.l 9946) (.l 9999) (.l 10158) (.l 10114) (.l 10064) (.l 10017) (.l 9980) (.l 9999) (.l 9999) (.l 9979) (.l 10017) (.l 10018) (.l 10002) (by decide +kernel)

theorem w17 : Cond (l 10017, l 10064, l 10114, l 10158) (l 9980, l 9999, l 9999, l 9979) (l 10037, l 10131, l 10232, l 10002) (l 9958, l 9999, l 9999, l 9957) (l 10002) (l 10002) (l 10021) :=
  cond_of (.l 10017) (.l 10064) (.l 10114) (.l 10158) (.l 9980) (.l 9999) (.l 9999) (.l 9979) (.l 10037) (.l 10131) (.l 10232) (.l 10002) (.l 9958) (.l 9999) (.l 9999) (.l 9957) (.l 10002) (.l 10002) (.l 10021) (by decide +kernel)

theorem w18 : Cond (l 10131, l 10037, l 10002, l 10232) (l 9999, l 9958, l 9957, l 9999) (l 10267, l 10078, l 10008, l 10003) (l 9995, l 9999, l 9999, l 9994) (l 10003) (l 10003) (l 10002) :=
  cond_of (.l 10131) (.l 10037) (.l 10002) (.l 10232) (.l 9999) (.l 9958) (.l 9957) (.l 9999) (.l 10267) (.l 10078) (.l 10008) (.l 10003) (.l 9995) (.l 9999) (.l 9999) (.l 9994) (.l 10003) (.l 10003) (.l 10002) (by decide +kernel)

theorem w19 : Cond (l 10003, l 10008, l 10078, l 10267) (l 9995, l 9999, l 9999, l 9994) (l 10011, l 10021, l 10161, l 10004) (l 9986, l 9999, l 9999, l 9985) (l 10004) (l 10004) (l 10006) :=
  cond_of (.l 10003) (.l 10008) (.l 10078) (.l 10267) (.l 9995) (.l 9999) (.l 9999) (.l 9994) (.l 10011) (.l 10021) (.l 10161) (.l 10004) (.l 9986) (.l 9999) (.l 9999) (.l 9985) (.l 10004) (.l 10004) (.l 10006) (by decide +kernel)

theorem w20 : Cond (l 10021, l 10011, l 10004, l 10161) (l 9999, l 9986, l 9985, l 9999) (l 10045, l 10025, l 10011, l 10002) (l 9996, l 9999, l 9999, l 9995) (l 10002) (l 10002) (l 10002) :=
  cond_of (.l 10021) (.l 10011) (.l 10004) (.l 10161) (.l 9999) (.l 9986) (.l 9985) (.l 9999) (.l 10045) (.l 10025) (.l 10011) (.l 10002) (.l 9996) (.l 9999) (.l 9999) (.l 9995) (.l 10002) (.l 10002) (.l 10002) (by decide +kernel)

/-! ## the cycles -/

abbrev Q4 := Q × Q × Q × Q

/-- the exchanges of the constants -/
def xA (c : Q4) : Q4 := (c.2.1, c.1, c.2.2.2, c.2.2.1)
def xR (c : Q4) : Q4 := (c.2.2.2, c.2.2.1, c.2.1, c.1)

theorem cyc4 (g : Q) (hg : ratO.le ratR.zero g) (r : St) (c u c1 u1 c2 u2 c3 u3 c4 u4 : Q4) (a1 b1 k1 a2 b2' k2 a3 b3 k3 a4 b4 k4 : Q) (h : Sta g r c u)
    (q1 : Cond c u c1 u1 a1 b1 k1) (q2 : Cond (xA c1) (xA u1) c2 u2 a2 b2' k2) (q3 : Cond (xR c2) u2 c3 u3 a3 b3 k3) (q4 : Cond (xA c3) (xA u3) c4 u4 a4 b4 k4) :
    Sta g (d4 r) (xR c4) u4 := by
  obtain ⟨a, b, d, t⟩ := r
  have h1 := step3 g hg (a, b, d, t) _ _ _ _ _ _ _ h q1
  have h3 := step3 g hg (b, a, dd t, d) _ _ _ _ _ _ _ (ex_a g _ _ _ h1) q2
  have h5 := step3 g hg (dd d, dd t, a, b) _ _ _ _ _ _ _ (ex_a g _ _ _ (ex_b g _ _ _ h3)) q3
  have h7 := step3 g hg (dd t, dd d, dd b, a) _ _ _ _ _ _ _ (ex_a g _ _ _ h5) q4
  exact ex_a g _ _ _ (ex_b g _ _ _ h7)

/-- **the wider finite condition on one box** -/
def Wide (g : Q) (r : St) : Prop := Sta g r (l 10200, l 10200, l 10200, l 10200) (l 5000, l 5000, l 5000, l 5000)

section
variable (g : Q) (hg : ratO.le ratR.zero g)

include hg in
theorem start_wide (r : St) (h : Start g r) : Wide g r :=
  weak g hg r _ _ _ _ h (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl)

include hg in
/-- **after 5 doublings of all sides the box satisfies Start** -/
theorem wide_start (r : St) (h : Wide g r) : Start g (it r 5) := by
  have h1 := cyc4 g hg r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h w1 w2 w3 w4
  have h2 := cyc4 g hg (it r 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 w5 w6 w7 w8
  have h3 := cyc4 g hg (it r 2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 w9 w10 w11 w12
  have h4 := cyc4 g hg (it r 3) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 w13 w14 w15 w16
  have h5 := cyc4 g hg (it r 4) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 w17 w18 w19 w20
  exact weak g hg _ _ _ _ _ h5 (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl)

include hg in
/-- **the ratio in all boxes from 5 doublings on** -/
theorem wide_all (k n : Nat) (hn : sd n = 2 ^ k) (h : Wide g (n, n, n, dd n)) (j : Nat) :
    Le (fun _ => l 9900) (fun m => TwistRat.ratS (k + 5 + j) (b2 g) (od m)) := by
  have s := wide_start g hg _ h
  rw [it_box] at s
  exact rat_all g hg (k + 5) (dn n 5) (sd_pow n k hn 5) s j

end

/-- **the open statement** -/
def WideCell : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k n, sd n = 2 ^ k ∧ Wide g (n, n, n, dd n)

/-- what it gives -/
theorem wide_use (h : WideCell) (g : Q) (hg : ratO.le ratR.zero g) : ∃ k, ∀ j, Le (fun _ => l 9900) (fun m => TwistRat.ratS (k + j) (b2 g) (od m)) := by
  obtain ⟨k, n, hn, s⟩ := h g hg
  exact ⟨k + 5, wide_all g hg k n hn s⟩

end ClosedWide

#print axioms ClosedWide.cyc4
#print axioms ClosedWide.start_wide
#print axioms ClosedWide.wide_start
#print axioms ClosedWide.wide_all
#print axioms ClosedWide.wide_use
