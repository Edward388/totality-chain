/-
  lib/Theta24D.lean — T46 shared library (G1555, discriminant −24): the difference of the two genus theta series
  is the Eisenstein series E(χ₋₃, χ₈), and the exact formula for x² + 6y².

    chim3, chi8    χ₋₃ (mod 3) and χ₈ (mod 8: 1 at ±1, −1 at ±3), completely multiplicative
    D n            r₁(n) − r₂(n)
    eigD           T_p D = (χ₋₃(p) + χ₈(p)) D  for every prime p   (p = 2, 3 swap the forms: D(pn) = −D(n))
    thetaD         n > 0 ⇒ r₁(n) − r₂(n) = 2 Σ_{d ∣ n} χ₋₃(d) χ₈(n/d)
    r1_formula     n > 0 ⇒ 2 r₁(n) = 2 Σ_{d∣n} χ₋₂₄(d) + 2 Σ_{d∣n} χ₋₃(d) χ₈(n/d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta24
import lib.Theta20D

namespace LibTheta24D
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibComp24 LibFormCount LibFormRel LibFormRam LibPair24A LibPair24B
  LibRoot24 LibChi11 LibTheta24

def F3 : Nat → Int
  | 0 => 0 | 1 => 1 | 2 => -1 | _ + 3 => 0
def F8 : Nat → Int
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => -1 | 6 => 0 | 7 => 1 | _ + 8 => 0

def chim3 (n : Nat) : Int := F3 (md 3 n)
def chi8 (n : Nat) : Int := F8 (md 8 n)

def chkM3 : Bool := allB 3 (fun u => allB 3 (fun v => ieq (F3 (md 3 (u * v))) (F3 u * F3 v)))
def chkM8 : Bool := allB 8 (fun u => allB 8 (fun v => ieq (F8 (md 8 (u * v))) (F8 u * F8 v)))
theorem chkM3_true : chkM3 = true := by decide
set_option maxRecDepth 100000 in
theorem chkM8_true : chkM8 = true := by decide

theorem chim3_cmult : LibDirTwist.CMult LibInt.intR chim3 := ⟨rfl, fun x y => by
  unfold chim3
  rw [md_mul (n := 3) (by decide) x y]
  exact eq_of_ieq (allB_spec _ _ (allB_spec _ _ chkM3_true _ (md_lt (n := 3) (by decide) x)) _ (md_lt (n := 3) (by decide) y))⟩

theorem chi8_cmult : LibDirTwist.CMult LibInt.intR chi8 := ⟨rfl, fun x y => by
  unfold chi8
  rw [md_mul (n := 8) (by decide) x y]
  exact eq_of_ieq (allB_spec _ _ (allB_spec _ _ chkM8_true _ (md_lt (n := 8) (by decide) x)) _ (md_lt (n := 8) (by decide) y))⟩

theorem vals {p r : Nat} (h : md 24 p = r) : chim3 p = F3 (md 3 r) ∧ chi8 p = F8 (md 8 r) := by
  unfold chim3 chi8
  rw [md3_of_md24, md8_of_md24, h]; exact ⟨rfl, rfl⟩

def D (n : Nat) : Int := (RF g1 n : Int) - (RF g2 n : Int)

theorem swapD {p : Nat} (hs : ∀ n, RF g1 (p * n) = RF g2 n ∧ RF g2 (p * n) = RF g1 n) (n : Nat) :
    D (p * n) = (-1 + 0) * D n := by
  unfold D; rw [(hs n).1, (hs n).2]; generalize (RF g1 n : Int) = X; generalize (RF g2 n : Int) = Y; lib_int

theorem swapD2 {p : Nat} (hs : ∀ n, RF g1 (p * n) = RF g2 n ∧ RF g2 (p * n) = RF g1 n) (m : Nat) :
    D (p * (p * m)) + 0 * D m = (-1 + 0) * D (p * m) := by
  unfold D; rw [(hs (p * m)).1, (hs (p * m)).2]
  generalize (RF g1 (p * m) : Int) = X; generalize (RF g2 (p * m) : Int) = Y
  generalize (RF g1 m : Int) = Z; generalize (RF g2 m : Int) = W; lib_int

def chkI : Bool := allB 24 (fun r => !(ieq (F24 r) (-1)) || (ieq (F3 (md 3 r) * F8 (md 8 r)) (-1) && ieq (F3 (md 3 r) + F8 (md 8 r)) 0))
set_option maxRecDepth 100000 in
theorem chkI_true : chkI = true := by decide

theorem eigD (p : Nat) (hP : LibPrimePow.Prime p) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p (LibInt.intR.mul (chim3 p) (chi8 p)) D n
      = LibInt.intR.mul (LibInt.intR.add (chim3 p) (chi8 p)) (D n) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  show LibHeckeOp.hk LibInt.intR p (chim3 p * chi8 p) D n = (chim3 p + chi8 p) * D n
  rcases chi24_cases p with hc | hc | ⟨hc, hd⟩
  · have h23 := prime_to_6 (n := p) (by rw [hc]; decide)
    have h3' := LibTheta24.not_dvd_of hP LibTheta24.three_P h23.2
    have h2' := LibTheta24.not_dvd_of hP LibTheta24.two_P h23.1
    obtain ⟨u, v, h | h⟩ := split24 hP hc
    · have hv : chim3 p * chi8 p = 1 ∧ chim3 p + chi8 p = 2 := by
        rcases gen1 h h23.1 h23.2 with e | e <;> (obtain ⟨a1, a2⟩ := vals e; rw [a1, a2]; exact ⟨rfl, rfl⟩)
      rw [hv.1, hv.2]
      let P11 := pairA11 h hP.1 hP.2 h2' h3'
      let P22 := pairA22 h hP.1 hP.2 h2' h3'
      refine LibTheta20D.eig_of2 D hp0 1 2 (fun n hn => ?_) (fun m => ?_) n
      · unfold D; rw [split_ndvd P11 hn, split_ndvd P22 hn, cast2, cast2]; lib_int
      · have e1 := congrArg (fun z : Nat => (z : Int)) (split_dvd P11 m)
        have e2 := congrArg (fun z : Nat => (z : Int)) (split_dvd P22 m)
        simp only [cast2] at e1 e2
        unfold D
        generalize (RF g1 (p * (p * m)) : Int) = A1 at e1 ⊢
        generalize (RF g1 m : Int) = B1 at e1 ⊢
        generalize (RF g1 (p * m) : Int) = C1 at e1 ⊢
        generalize (RF g2 (p * (p * m)) : Int) = A2 at e2 ⊢
        generalize (RF g2 m : Int) = B2 at e2 ⊢
        generalize (RF g2 (p * m) : Int) = C2 at e2 ⊢
        rw [show A1 = C1 + C1 - B1 by rw [← e1]; lib_int, show A2 = C2 + C2 - B2 by rw [← e2]; lib_int]; lib_int
    · have hv : chim3 p * chi8 p = 1 ∧ chim3 p + chi8 p = -2 := by
        rcases gen2 h h23.1 h23.2 with e | e <;> (obtain ⟨a1, a2⟩ := vals e; rw [a1, a2]; exact ⟨rfl, rfl⟩)
      rw [hv.1, hv.2]
      let P12 := pairB12 h hP.1 hP.2 h2' h3'
      let P21 := pairB21 h hP.1 hP.2 h2' h3'
      refine LibTheta20D.eig_of2 D hp0 1 (-2) (fun n hn => ?_) (fun m => ?_) n
      · unfold D; rw [split_ndvd P12 hn, split_ndvd P21 hn, cast2, cast2]; lib_int
      · have e1 := congrArg (fun z : Nat => (z : Int)) (split_dvd P12 m)
        have e2 := congrArg (fun z : Nat => (z : Int)) (split_dvd P21 m)
        simp only [cast2] at e1 e2
        unfold D
        generalize (RF g1 (p * (p * m)) : Int) = A1 at e1 ⊢
        generalize (RF g1 m : Int) = B1 at e1 ⊢
        generalize (RF g1 (p * m) : Int) = C1 at e1 e2 ⊢
        generalize (RF g2 (p * (p * m)) : Int) = A2 at e2 ⊢
        generalize (RF g2 m : Int) = B2 at e2 ⊢
        generalize (RF g2 (p * m) : Int) = C2 at e1 e2 ⊢
        rw [show A1 = C2 + C2 - B1 by rw [← e1]; lib_int, show A2 = C1 + C1 - B2 by rw [← e2]; lib_int]; lib_int
  · have t := allB_spec _ _ chkI_true (md 24 p) (md_lt (by decide) p)
    have hi : ieq (F24 (md 24 p)) (-1) = true := by
      have : F24 (md 24 p) = -1 := hc
      rw [this]; exact ieq_self (-1)
    rw [hi] at t
    obtain ⟨t1, t2⟩ := LibTwoSqPiQ.and_split t
    have hv1 : chim3 p * chi8 p = -1 := by
      unfold chim3 chi8; rw [md3_of_md24, md8_of_md24]; exact LibTheta11.ieq_eq t1
    have hv2 : chim3 p + chi8 p = 0 := by
      unfold chim3 chi8; rw [md3_of_md24, md8_of_md24]; exact LibTheta11.ieq_eq t2
    rw [hv1, hv2]
    refine LibTheta20D.eig_of2 D hp0 (-1) 0 (fun n hn => ?_) (fun m => ?_) n
    · unfold D
      rw [inert_zero hp0 g1_s (inert24_g1 hP hc) hn, inert_zero hp0 g2_s (inert24_g2 hP hc) hn]
      generalize (RF g1 n : Int) = X; generalize (RF g2 n : Int) = Y
      show (0 : Int) - 0 = 0 * (X - Y); lib_int
    · unfold D
      rw [inert_scale hp0 g1_s g1_bound (inert24_g1 hP hc) m, inert_scale hp0 g2_s g2_bound (inert24_g2 hP hc) m]
      generalize (RF g1 m : Int) = X; generalize (RF g2 m : Int) = Y
      generalize (RF g1 (p * m) : Int) = Z; generalize (RF g2 (p * m) : Int) = W; lib_int
  · rcases hd with d | d
    · have e := LibTheta24.prime_eq hP LibTheta24.two_P d
      subst e
      show LibHeckeOp.hk LibInt.intR 2 (-1 * 0) D n = (-1 + 0) * D n
      exact LibTheta20D.eig_of2 D hp0 (-1 * 0) (-1 + 0) (fun n _ => swapD (p := 2) ram2 n) (fun m => swapD2 (p := 2) ram2 m) n
    · have e := LibTheta24.prime_eq hP LibTheta24.three_P d
      subst e
      show LibHeckeOp.hk LibInt.intR 3 (0 * -1) D n = (0 + -1) * D n
      rw [show (0 * -1 : Int) = -1 * 0 from rfl, show (0 + -1 : Int) = -1 + 0 from rfl]
      exact LibTheta20D.eig_of2 D hp0 (-1 * 0) (-1 + 0) (fun n _ => swapD (p := 3) ram3 n) (fun m => swapD2 (p := 3) ram3 m) n

theorem D_one : D 1 = 2 := by unfold D; rw [RF1_one, RF2_one]; rfl

/-- **The difference is E(χ₋₃, χ₈).** n > 0 ⇒ r₁(n) − r₂(n) = 2 Σ_{d∣n} χ₋₃(d) χ₈(n/d). -/
theorem thetaD {n : Nat} (hn : 0 < n) : D n = 2 * LibEisGen.e LibInt.intR chim3 chi8 n := by
  have h := LibHeckeScale.eis_scale LibInt.intR chim3 chi8 chim3_cmult chi8_cmult D eigD hn
  rw [h, D_one]; rfl

/-- **x² + 6y².** n > 0 ⇒ 2 r₁(n) = 2 Σ χ₋₂₄(d) + 2 Σ χ₋₃(d) χ₈(n/d). -/
theorem r1_formula {n : Nat} (hn : 0 < n) :
    2 * (RF g1 n : Int) = 2 * LibEisGen.e LibInt.intR chi24 (LibDivFun.one1 LibInt.intR) n
      + 2 * LibEisGen.e LibInt.intR chim3 chi8 n := by
  rw [← theta24 hn, ← thetaD hn]; unfold R D; lib_int

end LibTheta24D

#print axioms LibTheta24D.chim3_cmult
#print axioms LibTheta24D.chi8_cmult
#print axioms LibTheta24D.eigD
#print axioms LibTheta24D.thetaD
#print axioms LibTheta24D.r1_formula

#print axioms LibTheta24D.chkM3_true
#print axioms LibTheta24D.chkM8_true
#print axioms LibTheta24D.vals
#print axioms LibTheta24D.swapD
#print axioms LibTheta24D.swapD2
#print axioms LibTheta24D.chkI_true
#print axioms LibTheta24D.D_one
