/-
  lib/ThetaGenus3.lean — T46 shared library (G1578a): the theta framework for a class group of order 3, {1, c, c²},
  with F₀ the principal form and F₁ a form of the class c (the class c² has the same representation numbers).
  Local data at every prime gives

      R = r₀ + 2r₁ :  T_p R = (χ(p) + 1)·R,     so R(n) = 2 Σ_{d ∣ n} χ(d)          (n > 0)
      D = r₀ − r₁  :  T_p D = λ_p·D  (λ_p = 2, −1, 0, 1: p principal, p of class c, inert, ramified),
                      so 2·(T_p D)(n) = D(p)·D(n)  —  D is a Hecke eigenform (a cusp form of weight 1, D(1) = 2).

    LocalData3     splitP (FPair F₀F₀, F₁F₁), splitC (FPair F₀F₁, FTri F₁F₀F₁), inert, ram
    eigR, eigD     the eigen relations
    theta_sum3     R(n) = 2E(χ, 1)
    cusp_eig       2·hk p χ(p) D n = D(p)·D(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaGenus2
import lib.FormRel3

namespace LibThetaGenus3
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRel3 LibFormRam

variable (F0 F1 : Int → Int → Int) (chi : Nat → Int)

/-- The local behaviour at a prime p of the class group {1, c, c²}. -/
inductive LocalData3 (p : Nat) : Prop where
  | splitP (P00 : Nonempty (FPair F0 F0 p)) (P11 : Nonempty (FPair F1 F1 p)) (hc : chi p = 1)
  | splitC (P01 : Nonempty (FPair F0 F1 p)) (T : Nonempty (FTri F1 F0 F1 p)) (hc : chi p = 1)
  | inert (h0 : ∀ x y : Int, IDv (p : Int) (F0 x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
      (h1 : ∀ x y : Int, IDv (p : Int) (F1 x y) → IDv (p : Int) x ∧ IDv (p : Int) y) (hc : chi p = -1)
  | ram (hr : ∀ n, RF F0 (p * n) = RF F0 n ∧ RF F1 (p * n) = RF F1 n) (hc : chi p = 0)

def R (n : Nat) : Int := (RF F0 n : Int) + 2 * (RF F1 n : Int)
def D (n : Nat) : Int := (RF F0 n : Int) - (RF F1 n : Int)

variable {F0 F1} {chi}

theorem cI (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := rfl

section Eig
variable (hb0 : ∀ (m : Nat) x y, F0 x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)
  (hb1 : ∀ (m : Nat) x y, F1 x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)
  (hs0 : ∀ k a b, F0 (k * a) (k * b) = k * k * F0 a b) (hs1 : ∀ k a b, F1 (k * a) (k * b) = k * k * F1 a b)

include hb0 hb1 hs0 hs1 in
theorem eigR {p : Nat} (hP : LibPrimePow.Prime p) (L : LocalData3 F0 F1 chi p) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p (LibInt.intR.mul (chi p) (LibDivFun.one1 LibInt.intR p)) (R F0 F1) n
      = LibInt.intR.mul (LibInt.intR.add (chi p) (LibDivFun.one1 LibInt.intR p)) (R F0 F1 n) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases L with
  | splitP Q00 Q11 hc =>
    obtain ⟨P00⟩ := Q00; obtain ⟨P11⟩ := Q11
    rw [hc]
    refine LibTheta20.eig_of (R F0 F1) hp0 1 (fun n hn => ?_) (fun m => ?_) n
    · unfold R; rw [LibFormRel.split_ndvd P00 hn, LibFormRel.split_ndvd P11 hn, cI, cI]; lib_int
    · have e0 := congrArg (fun z : Nat => (z : Int)) (LibFormRel.split_dvd P00 m)
      have e1 := congrArg (fun z : Nat => (z : Int)) (LibFormRel.split_dvd P11 m)
      simp only [cI] at e0 e1
      unfold R
      generalize (RF F0 (p * (p * m)) : Int) = A at e0 ⊢; generalize (RF F0 m : Int) = B at e0 ⊢
      generalize (RF F0 (p * m) : Int) = C at e0 ⊢; generalize (RF F1 (p * (p * m)) : Int) = A' at e1 ⊢
      generalize (RF F1 m : Int) = B' at e1 ⊢; generalize (RF F1 (p * m) : Int) = C' at e1 ⊢
      have hA : A = C + C - B := by rw [show A = (A + B) - B by lib_int, e0]
      have hA' : A' = C' + C' - B' := by rw [show A' = (A' + B') - B' by lib_int, e1]
      rw [hA, hA']; lib_int
  | splitC Q01 QT hc =>
    obtain ⟨P01⟩ := Q01; obtain ⟨T⟩ := QT
    rw [hc]
    refine LibTheta20.eig_of (R F0 F1) hp0 1 (fun n hn => ?_) (fun m => ?_) n
    · unfold R; rw [LibFormRel.split_ndvd P01 hn, LibFormRel3.split_ndvd T hn, cI, cI]; lib_int
    · have e0 := congrArg (fun z : Nat => (z : Int)) (LibFormRel.split_dvd P01 m)
      have e1 := congrArg (fun z : Nat => (z : Int)) (LibFormRel3.split_dvd T m)
      simp only [cI] at e0 e1
      unfold R
      generalize (RF F0 (p * (p * m)) : Int) = A at e0 ⊢; generalize (RF F0 m : Int) = B at e0 ⊢
      generalize (RF F0 (p * m) : Int) = C at e0 e1 ⊢; generalize (RF F1 (p * (p * m)) : Int) = A' at e1 ⊢
      generalize (RF F1 m : Int) = B' at e1 ⊢; generalize (RF F1 (p * m) : Int) = C' at e0 e1 ⊢
      have hA : A = C' + C' - B := by rw [show A = (A + B) - B by lib_int, e0]
      have hA' : A' = C + C' - B' := by rw [show A' = (A' + B') - B' by lib_int, e1]
      rw [hA, hA']; lib_int
  | inert h0 h1 hc =>
    rw [hc]
    refine LibTheta20.eig_of (R F0 F1) hp0 (-1) (fun n hn => ?_) (fun m => ?_) n
    · unfold R
      rw [inert_zero hp0 hs0 h0 hn, inert_zero hp0 hs1 h1 hn]
      generalize (RF F0 n : Int) = X; generalize (RF F1 n : Int) = Y
      show (0 : Int) + 2 * 0 = (-1 + 1) * (X + 2 * Y); lib_int
    · unfold R
      rw [inert_scale hp0 hs0 hb0 h0 m, inert_scale hp0 hs1 hb1 h1 m]
      generalize (RF F0 m : Int) = X; generalize (RF F1 m : Int) = Y
      generalize (RF F0 (p * m) : Int) = Z; generalize (RF F1 (p * m) : Int) = W; lib_int
  | ram hr hc =>
    rw [hc]
    refine LibTheta20.eig_of (R F0 F1) hp0 0 (fun n _ => ?_) (fun m => ?_) n
    · unfold R; rw [(hr n).1, (hr n).2]; generalize (RF F0 n : Int) = X; generalize (RF F1 n : Int) = Y; lib_int
    · unfold R; rw [(hr (p * m)).1, (hr (p * m)).2]
      generalize (RF F0 (p * m) : Int) = X; generalize (RF F1 (p * m) : Int) = Y
      generalize (RF F0 m : Int) = Z; generalize (RF F1 m : Int) = W; lib_int

include hb0 hb1 hs0 hs1 in
theorem eigD {p : Nat} (hP : LibPrimePow.Prime p) (L : LocalData3 F0 F1 chi p) :
    ∃ s : Int, ∀ n, LibHeckeOp.hk LibInt.intR p (chi p) (D F0 F1) n = s * D F0 F1 n := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases L with
  | splitP Q00 Q11 hc =>
    obtain ⟨P00⟩ := Q00; obtain ⟨P11⟩ := Q11
    refine ⟨2, fun n => ?_⟩
    rw [hc]
    refine LibTheta20D.eig_of2 (D F0 F1) hp0 1 2 (fun n hn => ?_) (fun m => ?_) n
    · unfold D; rw [LibFormRel.split_ndvd P00 hn, LibFormRel.split_ndvd P11 hn, cI, cI]; lib_int
    · have e0 := congrArg (fun z : Nat => (z : Int)) (LibFormRel.split_dvd P00 m)
      have e1 := congrArg (fun z : Nat => (z : Int)) (LibFormRel.split_dvd P11 m)
      simp only [cI] at e0 e1
      unfold D
      generalize (RF F0 (p * (p * m)) : Int) = A at e0 ⊢; generalize (RF F0 m : Int) = B at e0 ⊢
      generalize (RF F0 (p * m) : Int) = C at e0 ⊢; generalize (RF F1 (p * (p * m)) : Int) = A' at e1 ⊢
      generalize (RF F1 m : Int) = B' at e1 ⊢; generalize (RF F1 (p * m) : Int) = C' at e1 ⊢
      have hA : A = C + C - B := by rw [show A = (A + B) - B by lib_int, e0]
      have hA' : A' = C' + C' - B' := by rw [show A' = (A' + B') - B' by lib_int, e1]
      rw [hA, hA']; lib_int
  | splitC Q01 QT hc =>
    obtain ⟨P01⟩ := Q01; obtain ⟨T⟩ := QT
    refine ⟨-1, fun n => ?_⟩
    rw [hc]
    refine LibTheta20D.eig_of2 (D F0 F1) hp0 1 (-1) (fun n hn => ?_) (fun m => ?_) n
    · unfold D; rw [LibFormRel.split_ndvd P01 hn, LibFormRel3.split_ndvd T hn, cI, cI]; lib_int
    · have e0 := congrArg (fun z : Nat => (z : Int)) (LibFormRel.split_dvd P01 m)
      have e1 := congrArg (fun z : Nat => (z : Int)) (LibFormRel3.split_dvd T m)
      simp only [cI] at e0 e1
      unfold D
      generalize (RF F0 (p * (p * m)) : Int) = A at e0 ⊢; generalize (RF F0 m : Int) = B at e0 ⊢
      generalize (RF F0 (p * m) : Int) = C at e0 e1 ⊢; generalize (RF F1 (p * (p * m)) : Int) = A' at e1 ⊢
      generalize (RF F1 m : Int) = B' at e1 ⊢; generalize (RF F1 (p * m) : Int) = C' at e0 e1 ⊢
      have hA : A = C' + C' - B := by rw [show A = (A + B) - B by lib_int, e0]
      have hA' : A' = C + C' - B' := by rw [show A' = (A' + B') - B' by lib_int, e1]
      rw [hA, hA']; lib_int
  | inert h0 h1 hc =>
    refine ⟨0, fun n => ?_⟩
    rw [hc]
    refine LibTheta20D.eig_of2 (D F0 F1) hp0 (-1) 0 (fun n hn => ?_) (fun m => ?_) n
    · unfold D
      rw [inert_zero hp0 hs0 h0 hn, inert_zero hp0 hs1 h1 hn]
      generalize (RF F0 n : Int) = X; generalize (RF F1 n : Int) = Y
      show (0 : Int) - 0 = 0 * (X - Y); lib_int
    · unfold D
      rw [inert_scale hp0 hs0 hb0 h0 m, inert_scale hp0 hs1 hb1 h1 m]
      generalize (RF F0 m : Int) = X; generalize (RF F1 m : Int) = Y
      generalize (RF F0 (p * m) : Int) = Z; generalize (RF F1 (p * m) : Int) = W; lib_int
  | ram hr hc =>
    refine ⟨1, fun n => ?_⟩
    rw [hc]
    refine LibTheta20D.eig_of2 (D F0 F1) hp0 0 1 (fun n _ => ?_) (fun m => ?_) n
    · unfold D; rw [(hr n).1, (hr n).2]; generalize (RF F0 n : Int) = X; generalize (RF F1 n : Int) = Y; lib_int
    · unfold D; rw [(hr (p * m)).1, (hr (p * m)).2]
      generalize (RF F0 (p * m) : Int) = X; generalize (RF F1 (p * m) : Int) = Y
      generalize (RF F0 m : Int) = Z; generalize (RF F1 m : Int) = W; lib_int

variable (hχ : LibDirTwist.CMult LibInt.intR chi) (h1 : RF F0 1 = 2) (h2 : RF F1 1 = 0)
  (data : ∀ p, LibPrimePow.Prime p → LocalData3 F0 F1 chi p)

include hb0 hb1 hs0 hs1 hχ h1 h2 data in
/-- **Class sum.** n > 0 ⇒ r₀(n) + 2r₁(n) = 2 Σ_{d∣n} χ(d). -/
theorem theta_sum3 {n : Nat} (hn : 0 < n) :
    R F0 F1 n = 2 * LibEisGen.e LibInt.intR chi (LibDivFun.one1 LibInt.intR) n := by
  have h := LibHeckeScale.eis_scale LibInt.intR chi (LibDivFun.one1 LibInt.intR) hχ
    (LibEisBridge.one1_cmult LibInt.intR) (R F0 F1) (fun p hP n => eigR hb0 hb1 hs0 hs1 hP (data p hP) n) hn
  rw [h]; unfold R; rw [h1, h2]; rfl

include hb0 hb1 hs0 hs1 h1 h2 data in
/-- **The cusp form is a Hecke eigenform.** 2·(T_p D)(n) = D(p)·D(n) for every prime p. -/
theorem cusp_eig {p : Nat} (hP : LibPrimePow.Prime p) (n : Nat) :
    2 * LibHeckeOp.hk LibInt.intR p (chi p) (D F0 F1) n = D F0 F1 p * D F0 F1 n := by
  obtain ⟨s, hs⟩ := eigD hb0 hb1 hs0 hs1 hP (data p hP)
  have hp1 : D F0 F1 p = s * 2 := by
    have e := hs 1
    have hk1 : LibHeckeOp.hk LibInt.intR p (chi p) (D F0 F1) 1 = D F0 F1 p := by
      unfold LibHeckeOp.hk
      have hm : md p 1 = 1 := md_of_lt (Nat.lt_trans Nat.zero_lt_one hP.1) hP.1
      rw [hm, Nat.mul_one]
      show D F0 F1 p + 0 = D F0 F1 p
      generalize D F0 F1 p = z; lib_int
    rw [hk1] at e
    rw [e]; unfold D; rw [h1, h2]; rfl
  rw [hs n, hp1]; lib_int

end Eig

end LibThetaGenus3

#print axioms LibThetaGenus3.eigR
#print axioms LibThetaGenus3.eigD
#print axioms LibThetaGenus3.theta_sum3
#print axioms LibThetaGenus3.cusp_eig

#print axioms LibThetaGenus3.cI
