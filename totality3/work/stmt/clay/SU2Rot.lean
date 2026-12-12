/-
  stmt/clay/SU2Rot — T45C-b5d/e: every unit quaternion is a finite product of exponentials of e1 and e2 (su2_any),
  hence SU(2) is connected in the sense of GaugeGrp (connected_su2).
  With Z = |z|², W = |w|² decided at a rational approximation (precision 1/64): if Z, W ≥ 1/32 then SU2Fac.fac_big;
  otherwise g' = g · R(3/5, 4/5) = quatM z' w', z' = (3 z − 4 w)/5, w' = (4 z + 3 w)/5, has |z'|², |w'|² ≥ 1/16 by
  the linear bounds (Z ≤ 1/16, Z + W ≥ 1 − 1/64, or the same with W)
      |3z − 4w|² = 3 |4z − w|² − 39 Z + 13 W,   |4z + 3w|² = 3 |4z + w|² − 32 Z + 6 W   (and with z, w exchanged),
  and g = g' · R(3/5, −4/5) (qr_mul, rot).  Lean 4 core only, no axioms.
-/
import stmt.clay.SU2Fac
import stmt.clay.SU2Dec
import stmt.clay.SU2Grp

set_option maxRecDepth 100000

namespace Open.YangMillsC.SU2Rot

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.PowSU2 Open.YangMillsC.Bisect Open.YangMillsC.AngleR Open.YangMillsC.Normalize Open.YangMillsC.RMAlg
  Open.YangMillsC.HalfPt Open.YangMillsC.ExpPt Open.YangMillsC.ProdList Open.YangMillsC.UnitRep Open.YangMillsC.CxNorm
  Open.YangMillsC.SimpleSU2 Open.YangMillsC.SU2Fac

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos

/-! ## constants -/

def q2 : Q := ratR.add ratR.one ratR.one
def n3 : Q := (ratR.add (ratR.mul q2 ratR.one) ratR.one)
def n4 : Q := (ratR.mul q2 (ratR.mul q2 ratR.one))
def n5 : Q := (ratR.add (ratR.mul q2 (ratR.mul q2 ratR.one)) ratR.one)
def n6 : Q := (ratR.mul q2 (ratR.add (ratR.mul q2 ratR.one) ratR.one))
def n13 : Q := (ratR.add (ratR.mul q2 (ratR.mul q2 (ratR.add (ratR.mul q2 ratR.one) ratR.one))) ratR.one)
def n25 : Q := (ratR.add (ratR.mul q2 (ratR.mul q2 (ratR.mul q2 (ratR.add (ratR.mul q2 ratR.one) ratR.one)))) ratR.one)
def n38 : Q := (ratR.mul q2 (ratR.add (ratR.mul q2 (ratR.add (ratR.mul q2 (ratR.mul q2 (ratR.mul q2 ratR.one))) ratR.one)) ratR.one))
def n52 : Q := (ratR.mul q2 (ratR.mul q2 (ratR.add (ratR.mul q2 (ratR.mul q2 (ratR.add (ratR.mul q2 ratR.one) ratR.one))) ratR.one)))
/-- 1/5 -/
def f5 : Q := invQ n5
/-- 1/64 -/
def d6 : Q := ratR.mul hf (ratR.mul hf (ratR.mul hf (ratR.mul hf (ratR.mul hf hf))))
/-- 1/16 -/
def h4q : Q := ratR.mul hf (ratR.mul hf (ratR.mul hf hf))

theorem n5ne : n5 ≠ ratR.zero := fun h => absurd (congrArg Q.num h) (by decide)
theorem k5 : ratR.mul n5 f5 = ratR.one := ratOF.mul_inv n5 n5ne
theorem k25 : ratR.mul n25 (ratR.mul f5 f5) = ratR.one := by
  calc ratR.mul n25 (ratR.mul f5 f5) = ratR.mul (ratR.mul n5 f5) (ratR.mul n5 f5) := by unfold n25 n5 q2; lib_ring
    _ = ratR.one := by rw [k5]; lib_ring

theorem pd6 : PosE ratR ratPos d6 := ⟨sgnB_t _ rfl, fun h => absurd (congrArg Q.num h) (by decide)⟩
theorem pm1 : PosE ratR ratPos (ratR.mul hf hf) := ⟨sgnB_t _ rfl, fun h => absurd (congrArg Q.num h) (by decide)⟩
theorem pm2 : PosE ratR ratPos (ratR.mul hf (ratR.mul hf hf)) := ⟨sgnB_t _ rfl, fun h => absurd (congrArg Q.num h) (by decide)⟩

/-! ## the rotation -/

/-- (α x + β y)/5 -/
def lin (α β : Q) (x y : RS) (n : Nat) : Q := ratR.mul f5 (ratR.add (ratR.mul α (x n)) (ratR.mul β (y n)))

theorem lin_c (α β : Q) {x y : RS} (hx : RCauchy x) (hy : RCauchy y) : RCauchy (lin α β x y) :=
  cM (cK f5) (cA (cM (cK α) hx) (cM (cK β) hy))

/-- **quatM z w · R(p, q)** (exact at every index) -/
theorem qr_mul (a b c d p q : RS) :
    rmEq 2 (rmMul 2 (quatM a b c d) (rmPt e2 p q))
      (quatM (fun n => sub ratR (ratR.mul (a n) (p n)) (ratR.mul (c n) (q n)))
        (fun n => sub ratR (ratR.mul (b n) (p n)) (ratR.mul (d n) (q n)))
        (fun n => ratR.add (ratR.mul (a n) (q n)) (ratR.mul (c n) (p n)))
        (fun n => ratR.add (ratR.mul (b n) (q n)) (ratR.mul (d n) (p n)))) := fun i j hi hj => by
  rcases ExpPt.lt2 hi with h1 | h1 <;> rcases ExpPt.lt2 hj with h2 | h2 <;> subst h1 <;> subst h2
  · exact ⟨eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (a n) (ratR.add (ratR.mul ratR.one (p n)) (ratR.mul ratR.zero (q n)))) (ratR.neg (ratR.mul (b n) (ratR.mul ratR.zero (q n)))))) (ratR.add (ratR.mul (c n) (ratR.add (ratR.mul ratR.zero (p n)) (ratR.mul (ratR.neg ratR.one) (q n)))) (ratR.neg (ratR.mul (d n) (ratR.mul ratR.zero (q n)))))) =
          (sub ratR (ratR.mul (a n) (p n)) (ratR.mul (c n) (q n)))
        (try unfold sub); lib_ring⟩,
      eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (a n) (ratR.mul ratR.zero (q n))) (ratR.mul (b n) (ratR.add (ratR.mul ratR.one (p n)) (ratR.mul ratR.zero (q n)))))) (ratR.add (ratR.mul (c n) (ratR.mul ratR.zero (q n))) (ratR.mul (d n) (ratR.add (ratR.mul ratR.zero (p n)) (ratR.mul (ratR.neg ratR.one) (q n)))))) =
          (sub ratR (ratR.mul (b n) (p n)) (ratR.mul (d n) (q n)))
        (try unfold sub); lib_ring⟩⟩
  · exact ⟨eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (a n) (ratR.add (ratR.mul ratR.zero (p n)) (ratR.mul ratR.one (q n)))) (ratR.neg (ratR.mul (b n) (ratR.mul ratR.zero (q n)))))) (ratR.add (ratR.mul (c n) (ratR.add (ratR.mul ratR.one (p n)) (ratR.mul ratR.zero (q n)))) (ratR.neg (ratR.mul (d n) (ratR.mul (ratR.neg ratR.zero) (q n)))))) =
          (ratR.add (ratR.mul (a n) (q n)) (ratR.mul (c n) (p n)))
        (try unfold sub); lib_ring⟩,
      eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (a n) (ratR.mul ratR.zero (q n))) (ratR.mul (b n) (ratR.add (ratR.mul ratR.zero (p n)) (ratR.mul ratR.one (q n)))))) (ratR.add (ratR.mul (c n) (ratR.mul (ratR.neg ratR.zero) (q n))) (ratR.mul (d n) (ratR.add (ratR.mul ratR.one (p n)) (ratR.mul ratR.zero (q n)))))) =
          (ratR.add (ratR.mul (b n) (q n)) (ratR.mul (d n) (p n)))
        (try unfold sub); lib_ring⟩⟩
  · exact ⟨eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.neg (c n)) (ratR.add (ratR.mul ratR.one (p n)) (ratR.mul ratR.zero (q n)))) (ratR.neg (ratR.mul (d n) (ratR.mul ratR.zero (q n)))))) (ratR.add (ratR.mul (a n) (ratR.add (ratR.mul ratR.zero (p n)) (ratR.mul (ratR.neg ratR.one) (q n)))) (ratR.neg (ratR.mul (ratR.neg (b n)) (ratR.mul ratR.zero (q n)))))) =
          (ratR.neg (ratR.add (ratR.mul (a n) (q n)) (ratR.mul (c n) (p n))))
        (try unfold sub); lib_ring⟩,
      eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.neg (c n)) (ratR.mul ratR.zero (q n))) (ratR.mul (d n) (ratR.add (ratR.mul ratR.one (p n)) (ratR.mul ratR.zero (q n)))))) (ratR.add (ratR.mul (a n) (ratR.mul ratR.zero (q n))) (ratR.mul (ratR.neg (b n)) (ratR.add (ratR.mul ratR.zero (p n)) (ratR.mul (ratR.neg ratR.one) (q n)))))) =
          (ratR.add (ratR.mul (b n) (q n)) (ratR.mul (d n) (p n)))
        (try unfold sub); lib_ring⟩⟩
  · exact ⟨eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.neg (c n)) (ratR.add (ratR.mul ratR.zero (p n)) (ratR.mul ratR.one (q n)))) (ratR.neg (ratR.mul (d n) (ratR.mul ratR.zero (q n)))))) (ratR.add (ratR.mul (a n) (ratR.add (ratR.mul ratR.one (p n)) (ratR.mul ratR.zero (q n)))) (ratR.neg (ratR.mul (ratR.neg (b n)) (ratR.mul (ratR.neg ratR.zero) (q n)))))) =
          (sub ratR (ratR.mul (a n) (p n)) (ratR.mul (c n) (q n)))
        (try unfold sub); lib_ring⟩,
      eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.neg (c n)) (ratR.mul ratR.zero (q n))) (ratR.mul (d n) (ratR.add (ratR.mul ratR.zero (p n)) (ratR.mul ratR.one (q n)))))) (ratR.add (ratR.mul (a n) (ratR.mul (ratR.neg ratR.zero) (q n))) (ratR.mul (ratR.neg (b n)) (ratR.add (ratR.mul ratR.one (p n)) (ratR.mul ratR.zero (q n)))))) =
          (ratR.neg (sub ratR (ratR.mul (b n) (p n)) (ratR.mul (d n) (q n))))
        (try unfold sub); lib_ring⟩⟩

/-- the generators of a list are e1 and e2 -/
def GenOK (l : List (RS × LM)) : Prop := ∀ rX, rX ∈ l → RCauchy rX.1 ∧ (rX.2 = e1 ∨ rX.2 = e2)

/-- the unit sum a² + b² + c² + d² -/
def U4 (a b c d : RS) : Prop := REq (fun n => ratR.add (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n)))
  (ratR.add (ratR.mul (c n) (c n)) (ratR.mul (d n) (d n)))) (fun _ => ratR.one)

/-- **the rotated quaternion with bounded coordinates gives the original one** -/
theorem rot (a b c d : RS) (ha : RCauchy a) (hb : RCauchy b) (hc : RCauchy c) (hd : RCauchy d) (h4 : U4 a b c d)
    (hz : ∃ N, ∀ n, N ≤ n → Le (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf))
      (nsq (lin n3 (ratR.neg n4) a c) (lin n3 (ratR.neg n4) b d) n))
    (hw : ∃ N, ∀ n, N ≤ n → Le (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf)) (nsq (lin n4 n3 a c) (lin n4 n3 b d) n)) :
    ∃ l : List (RS × LM), FacC l ∧ GenOK l ∧ rmEq 2 (rmProdExp 2 l) (quatM a b c d) := by
  have h4' : U4 (lin n3 (ratR.neg n4) a c) (lin n3 (ratR.neg n4) b d) (lin n4 n3 a c) (lin n4 n3 b d) :=
    eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
      calc _ = ratR.mul (ratR.mul n25 (ratR.mul f5 f5)) (ratR.add (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n)))
            (ratR.add (ratR.mul (c n) (c n)) (ratR.mul (d n) (d n)))) := by
            (try dsimp only); unfold lin n25 n3 n4 q2; lib_ring
        _ = _ := by rw [k25]; (try dsimp only); lib_ring⟩) h4
  obtain ⟨l1, f1, g1, q1⟩ := fac_big _ _ _ _ (lin_c _ _ ha hc) (lin_c _ _ hb hd) (lin_c _ _ ha hc) (lin_c _ _ hb hd)
    h4' pm1 hz hw
  have uR : UnitP (fun _ => ratR.mul n3 f5) (fun _ => ratR.neg (ratR.mul n4 f5)) := eqv_ev ⟨0, fun n _ => by
    calc _ = ratR.mul n25 (ratR.mul f5 f5) := by (try dsimp only); unfold n25 n3 n4 q2; lib_ring
      _ = ratR.one := k25⟩
  obtain ⟨lR, fR, aR, qR⟩ := rep_unit e2 ent2 dl2 hd2 _ _ (cK _) (cK _) uR
  refine ⟨l1 ++ lR, fac_app f1 fR, fun rX hm => ?_, ?_⟩
  · cases mem_app hm with
    | inl h => exact g1 rX h
    | inr h => exact ⟨(aR rX h).1, Or.inr (aR rX h).2⟩
  refine rmEq_trans (prod_app lR fR l1 f1) (rmEq_trans
    (rmMul_congr (prod_cauchy l1 f1) (pt_cauchy e2 (cK _) (cK _)) q1 qR) (rmEq_trans (qr_mul _ _ _ _ _ _)
      (quat_congr ?_ ?_ ?_ ?_)))
  · exact eqv_ev ⟨0, fun n _ => by
      calc _ = ratR.mul (ratR.mul n25 (ratR.mul f5 f5)) (a n) := by
            (try dsimp only); unfold lin n25 n3 n4 q2; (try unfold sub); lib_ring
        _ = a n := by rw [k25]; lib_ring⟩
  · exact eqv_ev ⟨0, fun n _ => by
      calc _ = ratR.mul (ratR.mul n25 (ratR.mul f5 f5)) (b n) := by
            (try dsimp only); unfold lin n25 n3 n4 q2; (try unfold sub); lib_ring
        _ = b n := by rw [k25]; lib_ring⟩
  · exact eqv_ev ⟨0, fun n _ => by
      calc _ = ratR.mul (ratR.mul n25 (ratR.mul f5 f5)) (c n) := by
            (try dsimp only); unfold lin n25 n3 n4 q2; (try unfold sub); lib_ring
        _ = c n := by rw [k25]; lib_ring⟩
  · exact eqv_ev ⟨0, fun n _ => by
      calc _ = ratR.mul (ratR.mul n25 (ratR.mul f5 f5)) (d n) := by
            (try dsimp only); unfold lin n25 n3 n4 q2; (try unfold sub); lib_ring
        _ = d n := by rw [k25]; lib_ring⟩

/-! ## the linear bounds -/

/-- Z ≤ 1/16, Z + W ≥ 1 − 1/64 ⇒ |3z − 4w|²/25 ≥ 1/16 -/
theorem zs_z (z1 z2 w1 w2 : Q) (h1 : ratPos.nn (sub ratR h4q (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2))))
    (h2 : ratPos.nn (sub ratR (ratR.add (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2)) (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2))) (sub ratR ratR.one d6))) :
    ratPos.nn (sub ratR (ratR.add (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n3 z1) (ratR.mul (ratR.neg n4) w1))) (ratR.mul f5 (ratR.add (ratR.mul n3 z1) (ratR.mul (ratR.neg n4) w1)))) (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n3 z2) (ratR.mul (ratR.neg n4) w2))) (ratR.mul f5 (ratR.add (ratR.mul n3 z2) (ratR.mul (ratR.neg n4) w2))))) (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf))) := by
  have K : ratPos.nn (sub ratR (sub ratR (ratR.mul n13 (sub ratR ratR.one d6)) (ratR.mul n52 h4q)) (ratR.mul n25 h4q)) := sgnB_t _ rfl
  have K0 : ratPos.nn (sub ratR (ratR.mul n25 (ratR.mul f5 f5)) ratR.one) := sgnB_t _ rfl
  have sos := ratPos.nn_add _ _ (ratPos.nn_sq (ratR.add (ratR.mul n4 z1) (ratR.mul (ratR.neg ratR.one) w1))) (ratPos.nn_sq (ratR.add (ratR.mul n4 z2) (ratR.mul (ratR.neg ratR.one) w2)))
  rw [show (sub ratR (ratR.add (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n3 z1) (ratR.mul (ratR.neg n4) w1))) (ratR.mul f5 (ratR.add (ratR.mul n3 z1) (ratR.mul (ratR.neg n4) w1)))) (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n3 z2) (ratR.mul (ratR.neg n4) w2))) (ratR.mul f5 (ratR.add (ratR.mul n3 z2) (ratR.mul (ratR.neg n4) w2))))) (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf))) =
    (ratR.add (ratR.mul (ratR.mul f5 f5) (ratR.add (ratR.add (ratR.add
      (ratR.mul n3 (ratR.add (ratR.mul (ratR.add (ratR.mul n4 z1) (ratR.mul (ratR.neg ratR.one) w1)) (ratR.add (ratR.mul n4 z1) (ratR.mul (ratR.neg ratR.one) w1))) (ratR.mul (ratR.add (ratR.mul n4 z2) (ratR.mul (ratR.neg ratR.one) w2)) (ratR.add (ratR.mul n4 z2) (ratR.mul (ratR.neg ratR.one) w2)))))
      (ratR.mul n52 (sub ratR h4q (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2)))))
      (ratR.mul n13 (sub ratR (ratR.add (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2)) (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2))) (sub ratR ratR.one d6))))
      (sub ratR (sub ratR (ratR.mul n13 (sub ratR ratR.one d6)) (ratR.mul n52 h4q)) (ratR.mul n25 h4q))))
      (ratR.mul h4q (sub ratR (ratR.mul n25 (ratR.mul f5 f5)) ratR.one))) by unfold h4q n3 n4 n13 n25 n52 q2 sub; lib_ring]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq f5) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
    (ratPos.nn_mul _ _ (sgnB_t _ rfl) sos) (ratPos.nn_mul _ _ (sgnB_t _ rfl) h1)) (ratPos.nn_mul _ _ (sgnB_t _ rfl) h2)) K))
    (ratPos.nn_mul _ _ (sgnB_t _ rfl) K0)

/-- Z ≤ 1/16, Z + W ≥ 1 − 1/64 ⇒ |4z + 3w|²/25 ≥ 1/16 -/
theorem zs_w (z1 z2 w1 w2 : Q) (h1 : ratPos.nn (sub ratR h4q (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2))))
    (h2 : ratPos.nn (sub ratR (ratR.add (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2)) (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2))) (sub ratR ratR.one d6))) :
    ratPos.nn (sub ratR (ratR.add (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n4 z1) (ratR.mul n3 w1))) (ratR.mul f5 (ratR.add (ratR.mul n4 z1) (ratR.mul n3 w1)))) (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n4 z2) (ratR.mul n3 w2))) (ratR.mul f5 (ratR.add (ratR.mul n4 z2) (ratR.mul n3 w2))))) (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf))) := by
  have K : ratPos.nn (sub ratR (sub ratR (ratR.mul n6 (sub ratR ratR.one d6)) (ratR.mul n38 h4q)) (ratR.mul n25 h4q)) := sgnB_t _ rfl
  have K0 : ratPos.nn (sub ratR (ratR.mul n25 (ratR.mul f5 f5)) ratR.one) := sgnB_t _ rfl
  have sos := ratPos.nn_add _ _ (ratPos.nn_sq (ratR.add (ratR.mul n4 z1) (ratR.mul ratR.one w1))) (ratPos.nn_sq (ratR.add (ratR.mul n4 z2) (ratR.mul ratR.one w2)))
  rw [show (sub ratR (ratR.add (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n4 z1) (ratR.mul n3 w1))) (ratR.mul f5 (ratR.add (ratR.mul n4 z1) (ratR.mul n3 w1)))) (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n4 z2) (ratR.mul n3 w2))) (ratR.mul f5 (ratR.add (ratR.mul n4 z2) (ratR.mul n3 w2))))) (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf))) =
    (ratR.add (ratR.mul (ratR.mul f5 f5) (ratR.add (ratR.add (ratR.add
      (ratR.mul n3 (ratR.add (ratR.mul (ratR.add (ratR.mul n4 z1) (ratR.mul ratR.one w1)) (ratR.add (ratR.mul n4 z1) (ratR.mul ratR.one w1))) (ratR.mul (ratR.add (ratR.mul n4 z2) (ratR.mul ratR.one w2)) (ratR.add (ratR.mul n4 z2) (ratR.mul ratR.one w2)))))
      (ratR.mul n38 (sub ratR h4q (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2)))))
      (ratR.mul n6 (sub ratR (ratR.add (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2)) (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2))) (sub ratR ratR.one d6))))
      (sub ratR (sub ratR (ratR.mul n6 (sub ratR ratR.one d6)) (ratR.mul n38 h4q)) (ratR.mul n25 h4q))))
      (ratR.mul h4q (sub ratR (ratR.mul n25 (ratR.mul f5 f5)) ratR.one))) by unfold h4q n3 n4 n6 n25 n38 q2 sub; lib_ring]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq f5) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
    (ratPos.nn_mul _ _ (sgnB_t _ rfl) sos) (ratPos.nn_mul _ _ (sgnB_t _ rfl) h1)) (ratPos.nn_mul _ _ (sgnB_t _ rfl) h2)) K))
    (ratPos.nn_mul _ _ (sgnB_t _ rfl) K0)

/-- W ≤ 1/16, Z + W ≥ 1 − 1/64 ⇒ |3z − 4w|²/25 ≥ 1/16 -/
theorem ws_z (z1 z2 w1 w2 : Q) (h1 : ratPos.nn (sub ratR h4q (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2))))
    (h2 : ratPos.nn (sub ratR (ratR.add (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2)) (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2))) (sub ratR ratR.one d6))) :
    ratPos.nn (sub ratR (ratR.add (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n3 z1) (ratR.mul (ratR.neg n4) w1))) (ratR.mul f5 (ratR.add (ratR.mul n3 z1) (ratR.mul (ratR.neg n4) w1)))) (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n3 z2) (ratR.mul (ratR.neg n4) w2))) (ratR.mul f5 (ratR.add (ratR.mul n3 z2) (ratR.mul (ratR.neg n4) w2))))) (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf))) := by
  have K : ratPos.nn (sub ratR (sub ratR (ratR.mul n6 (sub ratR ratR.one d6)) (ratR.mul n38 h4q)) (ratR.mul n25 h4q)) := sgnB_t _ rfl
  have K0 : ratPos.nn (sub ratR (ratR.mul n25 (ratR.mul f5 f5)) ratR.one) := sgnB_t _ rfl
  have sos := ratPos.nn_add _ _ (ratPos.nn_sq (ratR.add (ratR.mul ratR.one z1) (ratR.mul (ratR.neg n4) w1))) (ratPos.nn_sq (ratR.add (ratR.mul ratR.one z2) (ratR.mul (ratR.neg n4) w2)))
  rw [show (sub ratR (ratR.add (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n3 z1) (ratR.mul (ratR.neg n4) w1))) (ratR.mul f5 (ratR.add (ratR.mul n3 z1) (ratR.mul (ratR.neg n4) w1)))) (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n3 z2) (ratR.mul (ratR.neg n4) w2))) (ratR.mul f5 (ratR.add (ratR.mul n3 z2) (ratR.mul (ratR.neg n4) w2))))) (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf))) =
    (ratR.add (ratR.mul (ratR.mul f5 f5) (ratR.add (ratR.add (ratR.add
      (ratR.mul n3 (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one z1) (ratR.mul (ratR.neg n4) w1)) (ratR.add (ratR.mul ratR.one z1) (ratR.mul (ratR.neg n4) w1))) (ratR.mul (ratR.add (ratR.mul ratR.one z2) (ratR.mul (ratR.neg n4) w2)) (ratR.add (ratR.mul ratR.one z2) (ratR.mul (ratR.neg n4) w2)))))
      (ratR.mul n38 (sub ratR h4q (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2)))))
      (ratR.mul n6 (sub ratR (ratR.add (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2)) (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2))) (sub ratR ratR.one d6))))
      (sub ratR (sub ratR (ratR.mul n6 (sub ratR ratR.one d6)) (ratR.mul n38 h4q)) (ratR.mul n25 h4q))))
      (ratR.mul h4q (sub ratR (ratR.mul n25 (ratR.mul f5 f5)) ratR.one))) by unfold h4q n3 n4 n6 n25 n38 q2 sub; lib_ring]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq f5) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
    (ratPos.nn_mul _ _ (sgnB_t _ rfl) sos) (ratPos.nn_mul _ _ (sgnB_t _ rfl) h1)) (ratPos.nn_mul _ _ (sgnB_t _ rfl) h2)) K))
    (ratPos.nn_mul _ _ (sgnB_t _ rfl) K0)

/-- W ≤ 1/16, Z + W ≥ 1 − 1/64 ⇒ |4z + 3w|²/25 ≥ 1/16 -/
theorem ws_w (z1 z2 w1 w2 : Q) (h1 : ratPos.nn (sub ratR h4q (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2))))
    (h2 : ratPos.nn (sub ratR (ratR.add (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2)) (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2))) (sub ratR ratR.one d6))) :
    ratPos.nn (sub ratR (ratR.add (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n4 z1) (ratR.mul n3 w1))) (ratR.mul f5 (ratR.add (ratR.mul n4 z1) (ratR.mul n3 w1)))) (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n4 z2) (ratR.mul n3 w2))) (ratR.mul f5 (ratR.add (ratR.mul n4 z2) (ratR.mul n3 w2))))) (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf))) := by
  have K : ratPos.nn (sub ratR (sub ratR (ratR.mul n13 (sub ratR ratR.one d6)) (ratR.mul n52 h4q)) (ratR.mul n25 h4q)) := sgnB_t _ rfl
  have K0 : ratPos.nn (sub ratR (ratR.mul n25 (ratR.mul f5 f5)) ratR.one) := sgnB_t _ rfl
  have sos := ratPos.nn_add _ _ (ratPos.nn_sq (ratR.add (ratR.mul ratR.one z1) (ratR.mul n4 w1))) (ratPos.nn_sq (ratR.add (ratR.mul ratR.one z2) (ratR.mul n4 w2)))
  rw [show (sub ratR (ratR.add (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n4 z1) (ratR.mul n3 w1))) (ratR.mul f5 (ratR.add (ratR.mul n4 z1) (ratR.mul n3 w1)))) (ratR.mul (ratR.mul f5 (ratR.add (ratR.mul n4 z2) (ratR.mul n3 w2))) (ratR.mul f5 (ratR.add (ratR.mul n4 z2) (ratR.mul n3 w2))))) (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf))) =
    (ratR.add (ratR.mul (ratR.mul f5 f5) (ratR.add (ratR.add (ratR.add
      (ratR.mul n3 (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one z1) (ratR.mul n4 w1)) (ratR.add (ratR.mul ratR.one z1) (ratR.mul n4 w1))) (ratR.mul (ratR.add (ratR.mul ratR.one z2) (ratR.mul n4 w2)) (ratR.add (ratR.mul ratR.one z2) (ratR.mul n4 w2)))))
      (ratR.mul n52 (sub ratR h4q (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2)))))
      (ratR.mul n13 (sub ratR (ratR.add (ratR.add (ratR.mul z1 z1) (ratR.mul z2 z2)) (ratR.add (ratR.mul w1 w1) (ratR.mul w2 w2))) (sub ratR ratR.one d6))))
      (sub ratR (sub ratR (ratR.mul n13 (sub ratR ratR.one d6)) (ratR.mul n52 h4q)) (ratR.mul n25 h4q))))
      (ratR.mul h4q (sub ratR (ratR.mul n25 (ratR.mul f5 f5)) ratR.one))) by unfold h4q n3 n4 n13 n25 n52 q2 sub; lib_ring]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq f5) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
    (ratPos.nn_mul _ _ (sgnB_t _ rfl) sos) (ratPos.nn_mul _ _ (sgnB_t _ rfl) h1)) (ratPos.nn_mul _ _ (sgnB_t _ rfl) h2)) K))
    (ratPos.nn_mul _ _ (sgnB_t _ rfl) K0)

/-! ## all unit quaternions -/

theorem le_tr {N M n : Nat} (h : N + M ≤ n) : N ≤ n := le_l h

/-- the approximation bounds: Z_M ≥ 3/64 ⇒ Z_n ≥ 1/64 + 1/64; Z_M < 3/64 ⇒ Z_n ≤ 1/16 -/
theorem big_of {x y : Q} (hq : ratPos.nn (sub ratR x (ratR.mul n3 d6))) (hc : Cl d6 x y) :
    Le (ratR.mul (ratR.mul hf (ratR.mul hf hf)) (ratR.mul hf (ratR.mul hf hf))) y := by
  have a : ratPos.nn (sub ratR d6 (sub ratR x y)) := hc.1
  have K : ratPos.nn (sub ratR (sub ratR (ratR.mul n3 d6) d6) (ratR.mul (ratR.mul hf (ratR.mul hf hf)) (ratR.mul hf (ratR.mul hf hf)))) :=
    sgnB_t _ rfl
  show ratPos.nn (sub ratR y (ratR.mul (ratR.mul hf (ratR.mul hf hf)) (ratR.mul hf (ratR.mul hf hf))))
  rw [show sub ratR y (ratR.mul (ratR.mul hf (ratR.mul hf hf)) (ratR.mul hf (ratR.mul hf hf))) =
    ratR.add (ratR.add (sub ratR x (ratR.mul n3 d6)) (sub ratR d6 (sub ratR x y)))
      (sub ratR (sub ratR (ratR.mul n3 d6) d6) (ratR.mul (ratR.mul hf (ratR.mul hf hf)) (ratR.mul hf (ratR.mul hf hf)))) by
    unfold sub; lib_ring]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ hq a) K

theorem small_of {x y : Q} (hq : ratPos.nn (ratR.neg (sub ratR x (ratR.mul n3 d6)))) (hc : Cl d6 x y) :
    ratPos.nn (sub ratR h4q y) := by
  have a : ratPos.nn (sub ratR d6 (sub ratR y x)) := hc.2
  have K : ratPos.nn (sub ratR h4q (ratR.add (ratR.mul n3 d6) d6)) := sgnB_t _ rfl
  rw [show sub ratR h4q y = ratR.add (ratR.add (ratR.neg (sub ratR x (ratR.mul n3 d6))) (sub ratR d6 (sub ratR y x)))
    (sub ratR h4q (ratR.add (ratR.mul n3 d6) d6)) by unfold sub; lib_ring]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ hq a) K

/-- **T45C-b5d: every unit quaternion is a finite product of exponentials of e1 and e2** -/
theorem su2_any (a b c d : RS) (ha : RCauchy a) (hb : RCauchy b) (hc : RCauchy c) (hd : RCauchy d) (h4 : U4 a b c d) :
    ∃ l : List (RS × LM), FacC l ∧ GenOK l ∧ rmEq 2 (rmProdExp 2 l) (quatM a b c d) := by
  obtain ⟨N1, hN1⟩ := nsq_c ha hb _ pd6
  obtain ⟨N2, hN2⟩ := nsq_c hc hd _ pd6
  obtain ⟨N3, hN3⟩ := h4 _ pd6
  have hS : ∀ n, N3 ≤ n → ratPos.nn (sub ratR (ratR.add (nsq a b n) (nsq c d n)) (sub ratR ratR.one d6)) := fun n hn => by
    have h : ratPos.nn (sub ratR d6 (sub ratR ratR.one (ratR.add (nsq a b n) (nsq c d n)))) := (hN3 n hn).2
    rw [show sub ratR (ratR.add (nsq a b n) (nsq c d n)) (sub ratR ratR.one d6) =
      sub ratR d6 (sub ratR ratR.one (ratR.add (nsq a b n) (nsq c d n))) by unfold sub; lib_ring]
    exact h
  have m1 : N1 ≤ N1 + N2 := le_l (Nat.le_refl _)
  have m2 : N2 ≤ N1 + N2 := le_r (Nat.le_refl _)
  have cz : ∀ n, N1 + N2 ≤ n → Cl d6 (nsq a b (N1 + N2)) (nsq a b n) := fun n hn =>
    hN1 _ _ m1 (Nat.le_trans m1 hn)
  have cw : ∀ n, N1 + N2 ≤ n → Cl d6 (nsq c d (N1 + N2)) (nsq c d n) := fun n hn =>
    hN2 _ _ m2 (Nat.le_trans m2 hn)
  cases hZ : sgnB (sub ratR (nsq a b (N1 + N2)) (ratR.mul n3 d6)) with
  | true =>
    have qZ := sgnB_t _ hZ
    cases hW : sgnB (sub ratR (nsq c d (N1 + N2)) (ratR.mul n3 d6)) with
    | true =>
      have qW := sgnB_t _ hW
      exact fac_big a b c d ha hb hc hd h4 pm2 ⟨N1 + N2, fun n hn => big_of qZ (cz n hn)⟩
        ⟨N1 + N2, fun n hn => big_of qW (cw n hn)⟩
    | false =>
      have qW := sgnB_f _ hW
      exact rot a b c d ha hb hc hd h4
        ⟨N1 + N2 + N3, fun n hn => ws_z (a n) (b n) (c n) (d n) (small_of qW (cw n (le_l hn))) (hS n (le_r hn))⟩
        ⟨N1 + N2 + N3, fun n hn => ws_w (a n) (b n) (c n) (d n) (small_of qW (cw n (le_l hn))) (hS n (le_r hn))⟩
  | false =>
    have qZ := sgnB_f _ hZ
    exact rot a b c d ha hb hc hd h4
      ⟨N1 + N2 + N3, fun n hn => zs_z (a n) (b n) (c n) (d n) (small_of qZ (cz n (le_l hn))) (hS n (le_r hn))⟩
      ⟨N1 + N2 + N3, fun n hn => zs_w (a n) (b n) (c n) (d n) (small_of qZ (cz n (le_l hn))) (hS n (le_r hn))⟩

/-- **T45C-b5e: SU(2) is connected** (every point is a finite product of exponentials of its Lie algebra) -/
theorem connected_su2 : Connected SU2 := fun g hg => by
  obtain ⟨hq, hu⟩ := SU2Dec.su2_dec g hg
  have l0 := SU2Dec.l0
  have l1 := SU2Dec.l1
  obtain ⟨l, _, gl, ql⟩ := su2_any _ _ _ _ (hg.1 0 0 l0 l0).1 (hg.1 0 0 l0 l0).2 (hg.1 0 1 l0 l1).1 (hg.1 0 1 l0 l1).2 hu
  refine ⟨l, fun rX h => ⟨(gl rX h).1, ?_⟩, rmEq_trans hq (rmEq_symm ql)⟩
  cases (gl rX h).2 with
  | inl e => rw [e]; exact in1
  | inr e => rw [e]; exact in2

/-- **T45C-b: the non-vacuity cell — SU(2) is a compact simple gauge group in the form of GaugeGrp, and every
    real unit quaternion is a point of it** -/
theorem su2_witness : SU2Witness :=
  ⟨⟨Nat.succ_le_succ (Nat.zero_le 1), SU2Grp.su2_isGroup, SmoothFin.smooth_su2, simple_su2, connected_su2⟩,
    InGSU2.su2_points⟩

end Open.YangMillsC.SU2Rot

#print axioms Open.YangMillsC.SU2Rot.n5ne
#print axioms Open.YangMillsC.SU2Rot.k5
#print axioms Open.YangMillsC.SU2Rot.k25
#print axioms Open.YangMillsC.SU2Rot.pd6
#print axioms Open.YangMillsC.SU2Rot.pm1
#print axioms Open.YangMillsC.SU2Rot.pm2
#print axioms Open.YangMillsC.SU2Rot.lin_c
#print axioms Open.YangMillsC.SU2Rot.qr_mul
#print axioms Open.YangMillsC.SU2Rot.rot
#print axioms Open.YangMillsC.SU2Rot.zs_z
#print axioms Open.YangMillsC.SU2Rot.zs_w
#print axioms Open.YangMillsC.SU2Rot.ws_z
#print axioms Open.YangMillsC.SU2Rot.ws_w
#print axioms Open.YangMillsC.SU2Rot.le_tr
#print axioms Open.YangMillsC.SU2Rot.big_of
#print axioms Open.YangMillsC.SU2Rot.small_of
#print axioms Open.YangMillsC.SU2Rot.su2_any
#print axioms Open.YangMillsC.SU2Rot.connected_su2
#print axioms Open.YangMillsC.SU2Rot.su2_witness
