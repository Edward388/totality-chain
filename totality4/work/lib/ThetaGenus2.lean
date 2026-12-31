/-
  lib/ThetaGenus2.lean — T46 shared library (G1558): the genus-2 theta framework.  For two binary forms F₁, F₂
  (a class group of order 2 with F₁ principal) and characters χ (the genus field character, = χ_D) and ψ₁, ψ₂
  (the genus characters, ψ₁ψ₂ = χ), local data at every prime p gives

      r₁(n) + r₂(n) = 2 Σ_{d ∣ n} χ(d),      r₁(n) − r₂(n) = 2 Σ_{d ∣ n} ψ₁(d) ψ₂(n/d)      (n > 0).

    LocalData       (Prop) per prime: split11 (FPair F₁F₁, F₂F₂), split12 (FPair F₁F₂, F₂F₁), inert, ramSame, ramSwap
    eigR, eigD      T_p (r₁ ± r₂) = eigenvalue · (r₁ ± r₂)
    theta_sum       r₁ + r₂ = 2E(χ, 1)
    theta_diff      r₁ − r₂ = 2E(ψ₁, ψ₂)
    r1_formula      2r₁ = 2E(χ, 1) + 2E(ψ₁, ψ₂)
  Instances: Theta20/Theta20D (−20) and Theta24/Theta24D (−24) are this pattern written out.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta20D

namespace LibThetaGenus2
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRam

variable (F1 F2 : Int → Int → Int) (chi ψ1 ψ2 : Nat → Int)

/-- The local behaviour of the pair (F₁, F₂) at a prime p, with the character values it forces. -/
inductive LocalData (p : Nat) : Prop where
  | split11 (P11 : Nonempty (FPair F1 F1 p)) (P22 : Nonempty (FPair F2 F2 p)) (hc : chi p = 1) (hm : ψ1 p * ψ2 p = 1) (hs : ψ1 p + ψ2 p = 2)
  | split12 (P12 : Nonempty (FPair F1 F2 p)) (P21 : Nonempty (FPair F2 F1 p)) (hc : chi p = 1) (hm : ψ1 p * ψ2 p = 1) (hs : ψ1 p + ψ2 p = -2)
  | inert (h1 : ∀ x y : Int, IDv (p : Int) (F1 x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
      (h2 : ∀ x y : Int, IDv (p : Int) (F2 x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
      (hc : chi p = -1) (hm : ψ1 p * ψ2 p = -1) (hs : ψ1 p + ψ2 p = 0)
  | ramSame (hr : ∀ n, RF F1 (p * n) = RF F1 n ∧ RF F2 (p * n) = RF F2 n)
      (hc : chi p = 0) (hm : ψ1 p * ψ2 p = 0) (hs : ψ1 p + ψ2 p = 1)
  | ramSwap (hr : ∀ n, RF F1 (p * n) = RF F2 n ∧ RF F2 (p * n) = RF F1 n)
      (hc : chi p = 0) (hm : ψ1 p * ψ2 p = 0) (hs : ψ1 p + ψ2 p = -1)

def R (n : Nat) : Int := (RF F1 n : Int) + (RF F2 n : Int)
def D (n : Nat) : Int := (RF F1 n : Int) - (RF F2 n : Int)

variable {F1 F2} {chi ψ1 ψ2}

theorem split_same {p : Nat} (P11 : FPair F1 F1 p) (P22 : FPair F2 F2 p) :
    (∀ n, ¬ p ∣ n → RF F1 (p * n) = RF F1 n + RF F1 n ∧ RF F2 (p * n) = RF F2 n + RF F2 n) ∧
    (∀ m, (RF F1 (p * (p * m)) : Int) = RF F1 (p * m) + RF F1 (p * m) - RF F1 m ∧
          (RF F2 (p * (p * m)) : Int) = RF F2 (p * m) + RF F2 (p * m) - RF F2 m) := by
  refine ⟨fun n hn => ⟨split_ndvd P11 hn, split_ndvd P22 hn⟩, fun m => ⟨?_, ?_⟩⟩
  · have e1 := congrArg (fun z : Nat => (z : Int)) (split_dvd P11 m)
    simp only [LibTheta20.cast2] at e1
    rw [← e1]; lib_int
  · have e2 := congrArg (fun z : Nat => (z : Int)) (split_dvd P22 m)
    simp only [LibTheta20.cast2] at e2
    rw [← e2]; lib_int

theorem split_cross {p : Nat} (P12 : FPair F1 F2 p) (P21 : FPair F2 F1 p) :
    (∀ n, ¬ p ∣ n → RF F1 (p * n) = RF F2 n + RF F2 n ∧ RF F2 (p * n) = RF F1 n + RF F1 n) ∧
    (∀ m, (RF F1 (p * (p * m)) : Int) = RF F2 (p * m) + RF F2 (p * m) - RF F1 m ∧
          (RF F2 (p * (p * m)) : Int) = RF F1 (p * m) + RF F1 (p * m) - RF F2 m) := by
  refine ⟨fun n hn => ⟨split_ndvd P12 hn, split_ndvd P21 hn⟩, fun m => ⟨?_, ?_⟩⟩
  · have e1 := congrArg (fun z : Nat => (z : Int)) (split_dvd P12 m)
    simp only [LibTheta20.cast2] at e1
    rw [← e1]; lib_int
  · have e2 := congrArg (fun z : Nat => (z : Int)) (split_dvd P21 m)
    simp only [LibTheta20.cast2] at e2
    rw [← e2]; lib_int

section Eig
variable (hb1 : ∀ (m : Nat) x y, F1 x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)
  (hb2 : ∀ (m : Nat) x y, F2 x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)
  (hs1 : ∀ k a b, F1 (k * a) (k * b) = k * k * F1 a b) (hs2 : ∀ k a b, F2 (k * a) (k * b) = k * k * F2 a b)

include hb1 hb2 hs1 hs2 in
theorem eigR {p : Nat} (hP : LibPrimePow.Prime p) (L : LocalData F1 F2 chi ψ1 ψ2 p) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p (LibInt.intR.mul (chi p) (LibDivFun.one1 LibInt.intR p)) (R F1 F2) n
      = LibInt.intR.mul (LibInt.intR.add (chi p) (LibDivFun.one1 LibInt.intR p)) (R F1 F2 n) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases L with
  | split11 Q11 Q22 hc _ _ =>
    obtain ⟨P11⟩ := Q11; obtain ⟨P22⟩ := Q22
    rw [hc]
    obtain ⟨s1, s2⟩ := split_same P11 P22
    refine LibTheta20.eig_of (R F1 F2) hp0 1 (fun n hn => ?_) (fun m => ?_) n
    · unfold R; rw [(s1 n hn).1, (s1 n hn).2, LibTheta20.cast2, LibTheta20.cast2]; lib_int
    · unfold R; rw [(s2 m).1, (s2 m).2]; lib_int
  | split12 Q12 Q21 hc _ _ =>
    obtain ⟨P12⟩ := Q12; obtain ⟨P21⟩ := Q21
    rw [hc]
    obtain ⟨s1, s2⟩ := split_cross P12 P21
    refine LibTheta20.eig_of (R F1 F2) hp0 1 (fun n hn => ?_) (fun m => ?_) n
    · unfold R; rw [(s1 n hn).1, (s1 n hn).2, LibTheta20.cast2, LibTheta20.cast2]; lib_int
    · unfold R; rw [(s2 m).1, (s2 m).2]; lib_int
  | inert h1 h2 hc _ _ =>
    rw [hc]
    refine LibTheta20.eig_of (R F1 F2) hp0 (-1) (fun n hn => ?_) (fun m => ?_) n
    · unfold R
      rw [inert_zero hp0 hs1 h1 hn, inert_zero hp0 hs2 h2 hn]
      generalize (RF F1 n : Int) = X; generalize (RF F2 n : Int) = Y
      show (0 : Int) + 0 = (-1 + 1) * (X + Y); lib_int
    · unfold R
      rw [inert_scale hp0 hs1 hb1 h1 m, inert_scale hp0 hs2 hb2 h2 m]
      generalize (RF F1 m : Int) = X; generalize (RF F2 m : Int) = Y
      generalize (RF F1 (p * m) : Int) = Z; generalize (RF F2 (p * m) : Int) = W; lib_int
  | ramSame hr hc _ _ =>
    rw [hc]
    refine LibTheta20.eig_of (R F1 F2) hp0 0 (fun n _ => ?_) (fun m => ?_) n
    · unfold R; rw [(hr n).1, (hr n).2]; generalize (RF F1 n : Int) = X; generalize (RF F2 n : Int) = Y; lib_int
    · unfold R; rw [(hr (p * m)).1, (hr (p * m)).2]
      generalize (RF F1 (p * m) : Int) = X; generalize (RF F2 (p * m) : Int) = Y
      generalize (RF F1 m : Int) = Z; generalize (RF F2 m : Int) = W; lib_int
  | ramSwap hr hc _ _ =>
    rw [hc]
    refine LibTheta20.eig_of (R F1 F2) hp0 0 (fun n _ => ?_) (fun m => ?_) n
    · unfold R; rw [(hr n).1, (hr n).2]; generalize (RF F1 n : Int) = X; generalize (RF F2 n : Int) = Y; lib_int
    · unfold R; rw [(hr (p * m)).1, (hr (p * m)).2]
      generalize (RF F1 (p * m) : Int) = X; generalize (RF F2 (p * m) : Int) = Y
      generalize (RF F1 m : Int) = Z; generalize (RF F2 m : Int) = W; lib_int

include hb1 hb2 hs1 hs2 in
theorem eigD {p : Nat} (hP : LibPrimePow.Prime p) (L : LocalData F1 F2 chi ψ1 ψ2 p) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p (LibInt.intR.mul (ψ1 p) (ψ2 p)) (D F1 F2) n
      = LibInt.intR.mul (LibInt.intR.add (ψ1 p) (ψ2 p)) (D F1 F2 n) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  show LibHeckeOp.hk LibInt.intR p (ψ1 p * ψ2 p) (D F1 F2) n = (ψ1 p + ψ2 p) * D F1 F2 n
  cases L with
  | split11 Q11 Q22 _ hm hs =>
    obtain ⟨P11⟩ := Q11; obtain ⟨P22⟩ := Q22
    rw [hm, hs]
    obtain ⟨s1, s2⟩ := split_same P11 P22
    refine LibTheta20D.eig_of2 (D F1 F2) hp0 1 2 (fun n hn => ?_) (fun m => ?_) n
    · unfold D; rw [(s1 n hn).1, (s1 n hn).2, LibTheta20.cast2, LibTheta20.cast2]; lib_int
    · unfold D; rw [(s2 m).1, (s2 m).2]; lib_int
  | split12 Q12 Q21 _ hm hs =>
    obtain ⟨P12⟩ := Q12; obtain ⟨P21⟩ := Q21
    rw [hm, hs]
    obtain ⟨s1, s2⟩ := split_cross P12 P21
    refine LibTheta20D.eig_of2 (D F1 F2) hp0 1 (-2) (fun n hn => ?_) (fun m => ?_) n
    · unfold D; rw [(s1 n hn).1, (s1 n hn).2, LibTheta20.cast2, LibTheta20.cast2]; lib_int
    · unfold D; rw [(s2 m).1, (s2 m).2]; lib_int
  | inert h1 h2 _ hm hs =>
    rw [hm, hs]
    refine LibTheta20D.eig_of2 (D F1 F2) hp0 (-1) 0 (fun n hn => ?_) (fun m => ?_) n
    · unfold D
      rw [inert_zero hp0 hs1 h1 hn, inert_zero hp0 hs2 h2 hn]
      generalize (RF F1 n : Int) = X; generalize (RF F2 n : Int) = Y
      show (0 : Int) - 0 = 0 * (X - Y); lib_int
    · unfold D
      rw [inert_scale hp0 hs1 hb1 h1 m, inert_scale hp0 hs2 hb2 h2 m]
      generalize (RF F1 m : Int) = X; generalize (RF F2 m : Int) = Y
      generalize (RF F1 (p * m) : Int) = Z; generalize (RF F2 (p * m) : Int) = W; lib_int
  | ramSame hr _ hm hs =>
    rw [hm, hs]
    refine LibTheta20D.eig_of2 (D F1 F2) hp0 0 1 (fun n _ => ?_) (fun m => ?_) n
    · unfold D; rw [(hr n).1, (hr n).2]; generalize (RF F1 n : Int) = X; generalize (RF F2 n : Int) = Y; lib_int
    · unfold D; rw [(hr (p * m)).1, (hr (p * m)).2]
      generalize (RF F1 (p * m) : Int) = X; generalize (RF F2 (p * m) : Int) = Y
      generalize (RF F1 m : Int) = Z; generalize (RF F2 m : Int) = W; lib_int
  | ramSwap hr _ hm hs =>
    rw [hm, hs]
    refine LibTheta20D.eig_of2 (D F1 F2) hp0 0 (-1) (fun n _ => ?_) (fun m => ?_) n
    · unfold D; rw [(hr n).1, (hr n).2]; generalize (RF F1 n : Int) = X; generalize (RF F2 n : Int) = Y; lib_int
    · unfold D; rw [(hr (p * m)).1, (hr (p * m)).2]
      generalize (RF F1 (p * m) : Int) = X; generalize (RF F2 (p * m) : Int) = Y
      generalize (RF F1 m : Int) = Z; generalize (RF F2 m : Int) = W; lib_int

variable (hχ : LibDirTwist.CMult LibInt.intR chi) (hψ1 : LibDirTwist.CMult LibInt.intR ψ1)
  (hψ2 : LibDirTwist.CMult LibInt.intR ψ2) (h1 : RF F1 1 = 2) (h2 : RF F2 1 = 0)
  (data : ∀ p, LibPrimePow.Prime p → LocalData F1 F2 chi ψ1 ψ2 p)

include hb1 hb2 hs1 hs2 hχ h1 h2 data in
/-- **Genus sum.** n > 0 ⇒ r₁(n) + r₂(n) = 2 Σ_{d∣n} χ(d). -/
theorem theta_sum {n : Nat} (hn : 0 < n) :
    R F1 F2 n = 2 * LibEisGen.e LibInt.intR chi (LibDivFun.one1 LibInt.intR) n := by
  have h := LibHeckeScale.eis_scale LibInt.intR chi (LibDivFun.one1 LibInt.intR) hχ
    (LibEisBridge.one1_cmult LibInt.intR) (R F1 F2) (fun p hP n => eigR hb1 hb2 hs1 hs2 hP (data p hP) n) hn
  rw [h]; unfold R; rw [h1, h2]; rfl

include hb1 hb2 hs1 hs2 hψ1 hψ2 h1 h2 data in
/-- **Genus difference.** n > 0 ⇒ r₁(n) − r₂(n) = 2 Σ_{d∣n} ψ₁(d) ψ₂(n/d). -/
theorem theta_diff {n : Nat} (hn : 0 < n) :
    D F1 F2 n = 2 * LibEisGen.e LibInt.intR ψ1 ψ2 n := by
  have h := LibHeckeScale.eis_scale LibInt.intR ψ1 ψ2 hψ1 hψ2 (D F1 F2) (fun p hP n => eigD hb1 hb2 hs1 hs2 hP (data p hP) n) hn
  rw [h]; unfold D; rw [h1, h2]; rfl

include hb1 hb2 hs1 hs2 hχ hψ1 hψ2 h1 h2 data in
/-- **The principal form.** n > 0 ⇒ 2 r₁(n) = 2 Σ χ(d) + 2 Σ ψ₁(d) ψ₂(n/d). -/
theorem r1_formula {n : Nat} (hn : 0 < n) :
    2 * (RF F1 n : Int) = 2 * LibEisGen.e LibInt.intR chi (LibDivFun.one1 LibInt.intR) n
      + 2 * LibEisGen.e LibInt.intR ψ1 ψ2 n := by
  rw [← theta_sum hb1 hb2 hs1 hs2 hχ h1 h2 data hn, ← theta_diff hb1 hb2 hs1 hs2 hψ1 hψ2 h1 h2 data hn]
  unfold R D; lib_int

end Eig

end LibThetaGenus2

#print axioms LibThetaGenus2.eigR
#print axioms LibThetaGenus2.eigD
#print axioms LibThetaGenus2.theta_sum
#print axioms LibThetaGenus2.theta_diff
#print axioms LibThetaGenus2.r1_formula

#print axioms LibThetaGenus2.split_same
#print axioms LibThetaGenus2.split_cross
