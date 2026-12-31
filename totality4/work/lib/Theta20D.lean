/-
  lib/Theta20D.lean — T46 shared library (G1550–G1551, discriminant −20): the difference of the two genus theta series
  is the Eisenstein series E(χ₋₄, χ₅), and the exact formula for x² + 5y².

    chim4, chi5    χ₋₄ (mod 4) and χ₅ = (·/5) (mod 5), completely multiplicative
    eig_of2        a(pn) = s·a(n) (p ∤ n), a(p²m) + c·a(m) = s·a(pm)  ⇒  T_p a = s a  (Hecke with c = χ₁χ₂(p))
    D n            r₁(n) − r₂(n)
    eigD           T_p D = (χ₋₄(p) + χ₅(p)) D  for every prime p
    thetaD         n > 0 ⇒ r₁(n) − r₂(n) = 2 Σ_{d ∣ n} χ₋₄(d) χ₅(n/d)
    r1_formula     n > 0 ⇒ 2 r₁(n) = 2 Σ_{d∣n} χ₋₂₀(d) + 2 Σ_{d∣n} χ₋₄(d) χ₅(n/d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta20

namespace LibTheta20D
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibComp20 LibFormCount LibFormRel LibFormRam LibPair20A LibPair20B
  LibRoot20 LibChi11 LibTheta20

def F4i : Nat → Int
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1 | _ + 4 => 0
def F5 : Nat → Int
  | 0 => 0 | 1 => 1 | 2 => -1 | 3 => -1 | 4 => 1 | _ + 5 => 0

def chim4 (n : Nat) : Int := F4i (md 4 n)
def chi5 (n : Nat) : Int := F5 (md 5 n)

def chkM4 : Bool := allB 4 (fun u => allB 4 (fun v => ieq (F4i (md 4 (u * v))) (F4i u * F4i v)))
def chkM5 : Bool := allB 5 (fun u => allB 5 (fun v => ieq (F5 (md 5 (u * v))) (F5 u * F5 v)))
theorem chkM4_true : chkM4 = true := by decide
theorem chkM5_true : chkM5 = true := by decide

theorem chim4_cmult : LibDirTwist.CMult LibInt.intR chim4 := ⟨rfl, fun x y => by
  unfold chim4
  rw [md_mul (n := 4) (by decide) x y]
  exact eq_of_ieq (allB_spec _ _ (allB_spec _ _ chkM4_true _ (md_lt (n := 4) (by decide) x)) _ (md_lt (n := 4) (by decide) y))⟩

theorem chi5_cmult : LibDirTwist.CMult LibInt.intR chi5 := ⟨rfl, fun x y => by
  unfold chi5
  rw [md_mul (n := 5) (by decide) x y]
  exact eq_of_ieq (allB_spec _ _ (allB_spec _ _ chkM5_true _ (md_lt (n := 5) (by decide) x)) _ (md_lt (n := 5) (by decide) y))⟩

theorem vals {p r : Nat} (h : md 20 p = r) : chim4 p = F4i (md 4 r) ∧ chi5 p = F5 (md 5 r) := by
  unfold chim4 chi5
  rw [md4_of_md20, LibGenus20.md5_of_md20, h]; exact ⟨rfl, rfl⟩

theorem eig_of2 (a : Nat → Int) {p : Nat} (hp0 : 0 < p) (c s : Int)
    (h1 : ∀ n, ¬ p ∣ n → a (p * n) = s * a n)
    (h2 : ∀ m, a (p * (p * m)) + c * a m = s * a (p * m)) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p c a n = s * a n := by
  unfold LibHeckeOp.hk
  cases eb : Nat.beq (md p n) 0
  · have hn : ¬ p ∣ n := fun hd => by
      rw [md_zero_of_dvd hp0 hd, LibMod.beq_self] at eb; exact Bool.noConfusion eb
    show a (p * n) + 0 = s * a n
    rw [h1 n hn]; lib_int
  · have sn : n = p * dv p n := by
      have s' := spec p n
      rw [Nat.eq_of_beq_eq_true eb, Nat.add_zero] at s'; exact s'
    show a (p * n) + c * a (dv p n) = s * a n
    generalize dv p n = m at sn ⊢
    subst sn
    have e := h2 m
    generalize a (p * (p * m)) = X at e ⊢
    generalize a m = Y at e ⊢
    generalize a (p * m) = Z at e ⊢
    rw [show X = s * Z - c * Y by rw [← e]; lib_int]; lib_int

def D (n : Nat) : Int := (RF f1 n : Int) - (RF f2 n : Int)

def chkI : Bool := allB 20 (fun r => !(ieq (F20 r) (-1)) || (ieq (F4i (md 4 r) * F5 (md 5 r)) (-1) && ieq (F4i (md 4 r) + F5 (md 5 r)) 0))
set_option maxRecDepth 100000 in
theorem chkI_true : chkI = true := by decide

theorem eigD (p : Nat) (hP : LibPrimePow.Prime p) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p (LibInt.intR.mul (chim4 p) (chi5 p)) D n
      = LibInt.intR.mul (LibInt.intR.add (chim4 p) (chi5 p)) (D n) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  show LibHeckeOp.hk LibInt.intR p (chim4 p * chi5 p) D n = (chim4 p + chi5 p) * D n
  rcases chi20_cases p with hc | hc | ⟨hc, hd⟩
  · have h25 := prime_to_10 (n := p) (by rw [hc]; decide)
    have h5' : ¬ p ∣ 5 := fun hd => h25.2 (by
      cases five_P.2 p hd with
      | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
      | inr e => rw [e]; exact ⟨1, rfl⟩)
    have h2' := ndvd2 hP h25.1
    obtain ⟨u, v, h | h⟩ := split20 hP hc
    · have hv : chim4 p * chi5 p = 1 ∧ chim4 p + chi5 p = 2 := by
        rcases LibGenus20.gen1 h h25.1 h25.2 with e | e <;> (obtain ⟨a1, a2⟩ := vals e; rw [a1, a2]; exact ⟨rfl, rfl⟩)
      rw [hv.1, hv.2]
      let P11 := pairA11 h hP.1 hP.2 h2' h5'
      let P22 := pairA22 h hP.1 hP.2 h2' h5'
      refine eig_of2 D hp0 1 2 (fun n hn => ?_) (fun m => ?_) n
      · unfold D; rw [split_ndvd P11 hn, split_ndvd P22 hn, cast2, cast2]; lib_int
      · have e1 := congrArg (fun z : Nat => (z : Int)) (split_dvd P11 m)
        have e2 := congrArg (fun z : Nat => (z : Int)) (split_dvd P22 m)
        simp only [cast2] at e1 e2
        unfold D
        generalize (RF f1 (p * (p * m)) : Int) = A1 at e1 ⊢
        generalize (RF f1 m : Int) = B1 at e1 ⊢
        generalize (RF f1 (p * m) : Int) = C1 at e1 ⊢
        generalize (RF f2 (p * (p * m)) : Int) = A2 at e2 ⊢
        generalize (RF f2 m : Int) = B2 at e2 ⊢
        generalize (RF f2 (p * m) : Int) = C2 at e2 ⊢
        rw [show A1 = C1 + C1 - B1 by rw [← e1]; lib_int, show A2 = C2 + C2 - B2 by rw [← e2]; lib_int]; lib_int
    · have hv : chim4 p * chi5 p = 1 ∧ chim4 p + chi5 p = -2 := by
        rcases LibGenus20.gen2 h h25.1 h25.2 with e | e <;> (obtain ⟨a1, a2⟩ := vals e; rw [a1, a2]; exact ⟨rfl, rfl⟩)
      rw [hv.1, hv.2]
      let P12 := pairB12 h hP.1 hP.2 h2' h5'
      let P21 := pairB21 h hP.1 hP.2 h2' h5'
      refine eig_of2 D hp0 1 (-2) (fun n hn => ?_) (fun m => ?_) n
      · unfold D; rw [split_ndvd P12 hn, split_ndvd P21 hn, cast2, cast2]; lib_int
      · have e1 := congrArg (fun z : Nat => (z : Int)) (split_dvd P12 m)
        have e2 := congrArg (fun z : Nat => (z : Int)) (split_dvd P21 m)
        simp only [cast2] at e1 e2
        unfold D
        generalize (RF f1 (p * (p * m)) : Int) = A1 at e1 ⊢
        generalize (RF f1 m : Int) = B1 at e1 ⊢
        generalize (RF f1 (p * m) : Int) = C1 at e1 e2 ⊢
        generalize (RF f2 (p * (p * m)) : Int) = A2 at e2 ⊢
        generalize (RF f2 m : Int) = B2 at e2 ⊢
        generalize (RF f2 (p * m) : Int) = C2 at e1 e2 ⊢
        rw [show A1 = C2 + C2 - B1 by rw [← e1]; lib_int, show A2 = C1 + C1 - B2 by rw [← e2]; lib_int]; lib_int
  · have t := allB_spec _ _ chkI_true (md 20 p) (md_lt (by decide) p)
    have hi : ieq (F20 (md 20 p)) (-1) = true := by
      have : F20 (md 20 p) = -1 := hc
      rw [this]; exact ieq_self (-1)
    rw [hi] at t
    obtain ⟨t1, t2⟩ := LibTwoSqPiQ.and_split t
    have hv1 : chim4 p * chi5 p = -1 := by
      unfold chim4 chi5; rw [md4_of_md20, LibGenus20.md5_of_md20]; exact LibTheta11.ieq_eq t1
    have hv2 : chim4 p + chi5 p = 0 := by
      unfold chim4 chi5; rw [md4_of_md20, LibGenus20.md5_of_md20]; exact LibTheta11.ieq_eq t2
    rw [hv1, hv2]
    refine eig_of2 D hp0 (-1) 0 (fun n hn => ?_) (fun m => ?_) n
    · unfold D
      rw [inert_zero hp0 f1_s (inert20_f1 hP hc) hn, inert_zero hp0 f2_s (inert20_f2 hP hc) hn]
      generalize (RF f1 n : Int) = X; generalize (RF f2 n : Int) = Y
      show (0 : Int) - 0 = 0 * (X - Y); lib_int
    · unfold D
      rw [inert_scale hp0 f1_s f1_bound (inert20_f1 hP hc) m, inert_scale hp0 f2_s f2_bound (inert20_f2 hP hc) m]
      generalize (RF f1 m : Int) = X; generalize (RF f2 m : Int) = Y
      generalize (RF f1 (p * m) : Int) = Z; generalize (RF f2 (p * m) : Int) = W; lib_int
  · have e : p = 2 ∨ p = 5 := by
      rcases hd with d | d
      · cases two_P.2 p (by cases hP.2 2 d with
          | inl e => exact absurd e (by decide)
          | inr e => rw [← e]; exact ⟨1, rfl⟩) with
        | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
        | inr e => exact Or.inl e
      · cases five_P.2 p (by cases hP.2 5 d with
          | inl e => exact absurd e (by decide)
          | inr e => rw [← e]; exact ⟨1, rfl⟩) with
        | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
        | inr e => exact Or.inr e
    rcases e with e | e <;> subst e
    · show LibHeckeOp.hk LibInt.intR 2 (0 * -1) D n = (0 + -1) * D n
      refine eig_of2 D hp0 (0 * -1) (0 + -1) (fun n _ => ?_) (fun m => ?_) n
      · unfold D; rw [(ram2 n).1, (ram2 n).2]; generalize (RF f1 n : Int) = X; generalize (RF f2 n : Int) = Y; lib_int
      · unfold D; rw [(ram2 (2 * m)).1, (ram2 (2 * m)).2]
        generalize (RF f1 (2 * m) : Int) = X; generalize (RF f2 (2 * m) : Int) = Y
        generalize (RF f1 m : Int) = Z; generalize (RF f2 m : Int) = W; lib_int
    · show LibHeckeOp.hk LibInt.intR 5 (1 * 0) D n = (1 + 0) * D n
      refine eig_of2 D hp0 (1 * 0) (1 + 0) (fun n _ => ?_) (fun m => ?_) n
      · unfold D; rw [(ram5 n).1, (ram5 n).2]; generalize (RF f1 n : Int) = X; generalize (RF f2 n : Int) = Y; lib_int
      · unfold D; rw [(ram5 (5 * m)).1, (ram5 (5 * m)).2]
        generalize (RF f1 (5 * m) : Int) = X; generalize (RF f2 (5 * m) : Int) = Y
        generalize (RF f1 m : Int) = Z; generalize (RF f2 m : Int) = W; lib_int

theorem D_one : D 1 = 2 := by unfold D; rw [RF1_one, RF2_one]; rfl

/-- **The difference is E(χ₋₄, χ₅).** n > 0 ⇒ r₁(n) − r₂(n) = 2 Σ_{d∣n} χ₋₄(d) χ₅(n/d). -/
theorem thetaD {n : Nat} (hn : 0 < n) : D n = 2 * LibEisGen.e LibInt.intR chim4 chi5 n := by
  have h := LibHeckeScale.eis_scale LibInt.intR chim4 chi5 chim4_cmult chi5_cmult D eigD hn
  rw [h, D_one]; rfl

/-- **x² + 5y².** n > 0 ⇒ 2 r₁(n) = 2 Σ χ₋₂₀(d) + 2 Σ χ₋₄(d) χ₅(n/d). -/
theorem r1_formula {n : Nat} (hn : 0 < n) :
    2 * (RF f1 n : Int) = 2 * LibEisGen.e LibInt.intR chi20 (LibDivFun.one1 LibInt.intR) n
      + 2 * LibEisGen.e LibInt.intR chim4 chi5 n := by
  rw [← theta20 hn, ← thetaD hn]; unfold R D; lib_int

end LibTheta20D

#print axioms LibTheta20D.chim4_cmult
#print axioms LibTheta20D.chi5_cmult
#print axioms LibTheta20D.eigD
#print axioms LibTheta20D.thetaD
#print axioms LibTheta20D.r1_formula

#print axioms LibTheta20D.chkM4_true
#print axioms LibTheta20D.chkM5_true
#print axioms LibTheta20D.vals
#print axioms LibTheta20D.eig_of2
#print axioms LibTheta20D.chkI_true
#print axioms LibTheta20D.D_one
