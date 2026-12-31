/-
  lib/ThetaClassOne.lean — T46 shared library (G1525c): theta series of the forms of class number one, discriminants
  −19, −43, −67, −163, as Eisenstein series.

    sqF, legB_eq_sqF   the Legendre test QRChain.legB with % (fast in the kernel)
    norm_one           c ≥ 2, x² + xy + c·y² = 1 ⇒ y = 0, x = ±1
    RH_one             c ≥ 2 ⇒ RH(1) = 1                         (count through (x, y) ↦ (x, y) onto the box [−1, 1]²)
    theta19, theta43, theta67, theta163
                       n > 0 ⇒ #{(x, y) ∈ ℤ² : x² + xy + ((q+1)/4)·y² = n} = 2 Σ_{d ∣ n} (d/q)
  (ThetaQ.thetaQ with the small-prime data from one Boolean table, ClassOneData.dataB.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ClassOneData
import lib.ThetaQ

namespace LibThetaClassOne
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiB LibNormPiF LibChi11 LibClassOne LibClassOneData LibThetaQ LibEulerCrit LibZp LibSplit11

def sqF (m a : Nat) : Nat → Bool
  | 0 => Nat.beq ((0 * 0) % m) (a % m)
  | n + 1 => sqF m a n || Nat.beq (((n + 1) * (n + 1)) % m) (a % m)

theorem sqS_eq_sqF (M a : Nat) : ∀ n, QRChain.sqS (M + 1) a n = sqF (M + 1) a n
  | 0 => by
    show Nat.beq (FTAChain.rem (M + 1) (0 * 0)) (FTAChain.rem (M + 1) a) = Nat.beq ((0 * 0) % (M + 1)) (a % (M + 1))
    rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, LibNatMod.mod_eq_md (Nat.succ_pos M), LibNatMod.mod_eq_md (Nat.succ_pos M)]
  | n + 1 => by
    show (QRChain.sqS (M + 1) a n || Nat.beq (FTAChain.rem (M + 1) ((n + 1) * (n + 1))) (FTAChain.rem (M + 1) a))
      = (sqF (M + 1) a n || Nat.beq (((n + 1) * (n + 1)) % (M + 1)) (a % (M + 1)))
    rw [sqS_eq_sqF M a n, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, LibNatMod.mod_eq_md (Nat.succ_pos M),
      LibNatMod.mod_eq_md (Nat.succ_pos M)]

theorem legB_eq_sqF (M a : Nat) : QRChain.legB (M + 1) a = sqF (M + 1) a (M + 1) := sqS_eq_sqF M a (M + 1)

theorem chi2_ne (M : Nat) (h : sqF (k M + 1) 2 (k M + 1) = false) : chiQ (k M + 1) 2 ≠ 1 := by
  unfold chiQ
  rw [legB_eq_sqF, h]
  cases Nat.beq (md (k M + 1) 2) 0 <;> decide

theorem norm_one (c'' : Nat) {x y : Int} (h : Nf (c'' + 2) x y = 1) : y = 0 ∧ (x = 1 ∨ x = -1) := by
  have i4 : 4 * Nf (c'' + 2) x y = (((2 * x + y).natAbs * (2 * x + y).natAbs + (4 * c'' + 7) * (y.natAbs * y.natAbs) : Nat) : Int) := by
    show _ = (((2 * x + y).natAbs * (2 * x + y).natAbs : Nat) : Int) + (4 * (c'' : Int) + 7) * ((y.natAbs * y.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; unfold Nf; show 4 * (x * x + x * y + ((c'' : Int) + 2) * (y * y)) = _; lib_int
  rw [h] at i4
  have n4 : 4 = (2 * x + y).natAbs * (2 * x + y).natAbs + (4 * c'' + 7) * (y.natAbs * y.natAbs) := Int.ofNat.inj i4
  have hy : y.natAbs * y.natAbs = 0 := by
    cases e : y.natAbs * y.natAbs with
    | zero => rfl
    | succ w =>
      rw [e] at n4
      have : 7 ≤ 4 := by
        rw [n4, show (2 * x + y).natAbs * (2 * x + y).natAbs + (4 * c'' + 7) * (w + 1)
          = ((2 * x + y).natAbs * (2 * x + y).natAbs + (4 * c'' + 7) * w + 4 * c'') + 7 by lib_nat]
        exact Nat.le_add_left 7 _
      exact absurd this (by decide)
  have y0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ hy)
  refine ⟨y0, ?_⟩
  rw [y0] at h
  have hx : x * x = 1 := by rw [← h]; unfold Nf; lib_int
  rw [sq_natAbs] at hx
  have hx' : x.natAbs * x.natAbs = 1 := Int.ofNat.inj hx
  cases x with
  | ofNat n =>
    match n, hx' with
    | 0, h0 => exact absurd h0 (by decide)
    | 1, _ => exact Or.inl rfl
    | n + 2, h2 => exfalso; exact absurd h2 (by
        show (n + 2) * (n + 2) ≠ 1
        rw [show (n + 2) * (n + 2) = (n * n + 4 * n + 2) + 1 + 1 by lib_nat]
        exact fun e => Nat.noConfusion (Nat.succ.inj e))
  | negSucc n =>
    match n, hx' with
    | 0, _ => exact Or.inr rfl
    | n + 1, h2 => exfalso; exact absurd h2 (by
        show (n + 2) * (n + 2) ≠ 1
        rw [show (n + 2) * (n + 2) = (n * n + 4 * n + 2) + 1 + 1 by lib_nat]
        exact fun e => Nat.noConfusion (Nat.succ.inj e))

def oneQ (x y : Int) : Bool := ieq x 1 && ieq y 0

theorem cnt_oneQ : CntZ oneQ 1 = 1 := by decide

theorem RH_one (c'' : Nat) : RH (c'' + 1) 1 = 1 := by
  unfold RH
  rw [← cnt_oneQ]
  refine count_bij_Z _ _ _ _ (fun x y => (x, y)) (fun x y => (x, y)) (fun x y _ _ hP => ?_) (fun x y _ _ hQ => ?_)
  · obtain ⟨hp, hN⟩ := LibTwoSqPiQ.and_split hP
    have hN' : Nf (c'' + 2) x y = 1 := eq_of_ieq hN
    obtain ⟨y0, hx | hx⟩ := norm_one c'' hN'
    · subst y0; subst hx; exact ⟨Nat.le_refl 1, Nat.zero_le 1, rfl, rfl⟩
    · subst y0; subst hx; exact absurd hp (by decide)
  · obtain ⟨hx, hy⟩ := LibTwoSqPiQ.and_split hQ
    have hx' := eq_of_ieq hx
    have hy' := eq_of_ieq hy
    subst hx'; subst hy'
    refine ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.zero_le _, ?_, rfl⟩
    show (hpos 1 0 && ieq (Nf (c'' + 1 + 1) 1 0) ((1 : Nat) : Int)) = true
    have : Nf (c'' + 1 + 1) 1 0 = ((1 : Nat) : Int) := by unfold Nf; show (1 : Int) * 1 + 1 * 0 + _ * (0 * 0) = 1; lib_int
    rw [this, ieq_self]; rfl

theorem data19 : dataB 7 5 = true := by decide
theorem data43 : dataB 13 11 = true := by decide
theorem data67 : dataB 19 17 = true := by decide
theorem data163 : dataB 43 41 = true := by decide

theorem prime19 : Prime1 (LibEulerCrit.k 8) := LibPrimeTest.prime1_of (by decide)
theorem prime43 : Prime1 (LibEulerCrit.k 20) := LibPrimeTest.prime1_of (by decide)
theorem prime67 : Prime1 (LibEulerCrit.k 32) := LibPrimeTest.prime1_of (by decide)
theorem prime163 : Prime1 (LibEulerCrit.k 80) := LibPrimeTest.prime1_of (by decide)

theorem theta19 {n : Nat} (hn : 0 < n) :
    (RZ 4 n : Int) = 2 * LibEisGen.e LibInt.intR (chiQ 19) (LibDivFun.one1 LibInt.intR) n :=
  thetaQ 8 prime19 4 rfl (data_of_dataB data19) (chi2_ne 8 (by decide)) (RH_one 3) hn

theorem theta43 {n : Nat} (hn : 0 < n) :
    (RZ 10 n : Int) = 2 * LibEisGen.e LibInt.intR (chiQ 43) (LibDivFun.one1 LibInt.intR) n :=
  thetaQ 20 prime43 10 rfl (data_of_dataB data43) (chi2_ne 20 (by decide)) (RH_one 9) hn

theorem theta67 {n : Nat} (hn : 0 < n) :
    (RZ 16 n : Int) = 2 * LibEisGen.e LibInt.intR (chiQ 67) (LibDivFun.one1 LibInt.intR) n :=
  thetaQ 32 prime67 16 rfl (data_of_dataB data67) (chi2_ne 32 (by decide)) (RH_one 15) hn

theorem theta163 {n : Nat} (hn : 0 < n) :
    (RZ 40 n : Int) = 2 * LibEisGen.e LibInt.intR (chiQ 163) (LibDivFun.one1 LibInt.intR) n :=
  thetaQ 80 prime163 40 rfl (data_of_dataB data163) (chi2_ne 80 (by decide)) (RH_one 39) hn

end LibThetaClassOne

#print axioms LibThetaClassOne.legB_eq_sqF
#print axioms LibThetaClassOne.chi2_ne
#print axioms LibThetaClassOne.norm_one
#print axioms LibThetaClassOne.RH_one
#print axioms LibThetaClassOne.theta19
#print axioms LibThetaClassOne.theta43
#print axioms LibThetaClassOne.theta67
#print axioms LibThetaClassOne.theta163

#print axioms LibThetaClassOne.sqS_eq_sqF
#print axioms LibThetaClassOne.cnt_oneQ
#print axioms LibThetaClassOne.data19
#print axioms LibThetaClassOne.data43
#print axioms LibThetaClassOne.data67
#print axioms LibThetaClassOne.data163
#print axioms LibThetaClassOne.prime19
#print axioms LibThetaClassOne.prime43
#print axioms LibThetaClassOne.prime67
#print axioms LibThetaClassOne.prime163
