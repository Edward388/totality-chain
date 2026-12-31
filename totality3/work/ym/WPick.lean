/-
  ym/WPick — T45, CL1-b3 (Band0, region of BandP, step 47m-15fp): **the scales W, E and t of a coupling**.
    lg      2^b ≤ W < 2^(b+1)
    scale   for a coupling x ≥ s^5760 + 1: natural numbers W ≥ s^8, W^60 ≤ E, E^12 ≤ x ≤ 4096 E^12, and W, E ≤ 2^t with 16 ≤ t ≤ W
    yz      the numbers y = 1/W and z = W^60 / E of ym/MonNum, and x between E^12 and W E^12
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LamPick
import ym.LatNum

namespace WPick

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open SU2Char (cN)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)
open PeakSum (cn)
open OneRat (cm)
open MonNum (m m_mul nn mono)
open LamPick (pw_mono root nroot)

theorem lg : ∀ W : Nat, ∃ b, 2 ^ b ≤ W + 1 ∧ W + 1 + 1 ≤ 2 ^ (b + 1)
  | 0 => ⟨0, Nat.le_refl _, Nat.le_refl _⟩
  | W + 1 => by
    obtain ⟨b, h1, h2⟩ := lg W
    cases Nat.lt_or_ge (W + 1 + 1) (2 ^ (b + 1)) with
    | inl h => exact ⟨b, Nat.le_trans h1 (Nat.le_succ _), h⟩
    | inr h =>
      refine ⟨b + 1, h, Nat.le_trans (Nat.succ_le_succ h2) ?_⟩
      have p := WidNum.pos 2 (by decide) (b + 1)
      show 2 ^ (b + 1) + 1 ≤ 2 ^ (b + 1) * 2
      generalize 2 ^ (b + 1) = u at p
      exact Nat.le_trans (Nat.add_le_add_left p u) (Nat.le_of_eq (by lib_nat))

theorem sixty : ∀ b, (b + 11) * 60 ≤ 2 ^ (b + 10)
  | 0 => by decide
  | b + 1 => by
    have h := sixty b
    have p : 60 ≤ 2 ^ (b + 10) := Nat.le_trans (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le (b + 10))) (Nat.le_refl 60)) h
    have e : (b + 1 + 11) * 60 = (b + 11) * 60 + 60 := Nat.succ_mul (b + 11) 60
    rw [e]
    refine Nat.le_trans (Nat.add_le_add h p) (Nat.le_of_eq ?_)
    show _ = 2 ^ (b + 10) * 2
    generalize 2 ^ (b + 10) = u
    lib_nat

theorem no_le (a : Nat) (h : ratO.le (cN ratR (a + 1)) (cN ratR a)) : False := by
  rw [SU2Char.cN_add ratR a 1, show cN ratR 1 = ratR.one from by decide] at h
  refine HaarGenS.one_ne (ratO.le_antisymm _ _ (of_cert ratR ratO _ _ _ (sb h) ?_) o1)
  generalize cN ratR a = x
  lib_ring

/-- **the scales** -/
theorem scale (x : Q) (s : Nat) (s2 : 4 ≤ s) (hx : ratO.le (cN ratR (((s ^ 8) ^ 60) ^ 12 + 1)) x) :
    ∃ W E t, s ^ 8 ≤ W ∧ W ^ 60 ≤ E ∧ ratO.le (cN ratR (E ^ 12)) x ∧ ratO.le x (cN ratR (4096 * E ^ 12)) ∧ W ≤ 2 ^ t ∧ E ≤ 2 ^ t ∧ 16 ≤ t ∧ t ≤ W := by
  have x1 : ratO.le ratR.one x := ratO.le_trans _ _ _ (RatPick.one_c (Nat.succ_le_succ (Nat.zero_le _))) hx
  obtain ⟨E, E1, h1, h2⟩ := root 11 x x1
  change ratO.le (cN ratR (E ^ 12)) x at h1
  change ratO.le x (cN ratR ((E + 1) ^ 12)) at h2
  cases E with
  | zero => exact absurd E1 (Nat.not_succ_le_zero 0)
  | succ B =>
    obtain ⟨W, W1, w1, w2⟩ := nroot 59 B
    change W ^ 60 ≤ B + 1 at w1
    change B + 1 + 1 ≤ (W + 1) ^ 60 at w2
    have hs : s ^ 8 ≤ W := by
      cases Nat.lt_or_ge W (s ^ 8) with
      | inr h => exact h
      | inl h => exact (no_le _ (ratO.le_trans _ _ _ hx (ratO.le_trans _ _ _ h2 (RatPick.cmo (pw_mono _ _ (Nat.le_trans w2 (pw_mono _ _ h 60)) 12))))).elim
    have h8 : 65536 ≤ s ^ 8 := Nat.le_trans (by decide : 65536 ≤ 4 ^ 8) (pw_mono 4 s s2 8)
    have hW := Nat.le_trans h8 hs
    cases W with
    | zero => exact absurd W1 (Nat.not_succ_le_zero 0)
    | succ V =>
      obtain ⟨b, b1, b2⟩ := lg V
      obtain ⟨d, hd⟩ : ∃ d, b = d + 10 := by
        cases Nat.lt_or_ge b 10 with
        | inr h =>
          obtain ⟨d, e⟩ := BasePlain.le_ex 10 b h
          exact ⟨d, e.trans (Nat.add_comm 10 d)⟩
        | inl h =>
          have k := Nat.le_trans (Nat.succ_le_succ hW) (Nat.le_trans b2 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.le_of_lt_succ h))))
          exact absurd k (by decide)
      have t2 : V + 1 + 1 ≤ 2 ^ ((b + 1) * 60) := Nat.le_trans b2 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl (b + 1)) (by decide))))
      refine ⟨V + 1, B + 1, (b + 1) * 60, hs, w1, h1, ratO.le_trans _ _ _ h2 (RatPick.cmo ?_), Nat.le_trans (Nat.le_succ _) t2, ?_, ?_, ?_⟩
      · have k := pw_mono (B + 1 + 1) (2 * (B + 1)) (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le B)) (B + 1)) (Nat.le_of_eq (by lib_nat))) 12
        have e : ∀ r, (2 * (B + 1)) ^ r = 2 ^ r * (B + 1) ^ r := fun r => by
          induction r with
          | zero => rfl
          | succ r ih =>
            show (2 * (B + 1)) ^ r * (2 * (B + 1)) = 2 ^ r * 2 * ((B + 1) ^ r * (B + 1))
            rw [ih]
            generalize 2 ^ r = u
            generalize (B + 1) ^ r = v
            lib_nat
        rw [e 12] at k
        exact k
      · have k := Nat.le_trans w2 (pw_mono _ _ b2 60)
        have e : ∀ r, (2 ^ (b + 1)) ^ r = 2 ^ ((b + 1) * r) := fun r => by
          induction r with
          | zero => rfl
          | succ r ih =>
            show (2 ^ (b + 1)) ^ r * 2 ^ (b + 1) = _
            rw [ih, ← WidNum.pwa]
            exact congrArg (fun z => 2 ^ z) (by lib_nat)
        rw [e 60] at k
        exact Nat.le_trans (Nat.le_succ _) k
      · exact Nat.le_trans (by decide : 16 ≤ 1 * 60) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le b)) (Nat.le_refl 60))
      · refine Nat.le_trans ?_ b1
        rw [hd]
        exact sixty d

/-- **the numbers y and z** -/
theorem yz (x : Q) (W E : Nat) (hW : 65536 ≤ W) (hE : W ^ 60 ≤ E) (h1 : ratO.le (cN ratR (E ^ 12)) x) (h2 : ratO.le x (cN ratR (8192 * E ^ 12))) :
    ∃ y z : Q, ratR.mul (cN ratR W) y = ratR.one ∧ ratR.mul (cN ratR E) (m y z 60 1) = ratR.one ∧ ratO.le ratR.zero y ∧ ratO.le ratR.zero z ∧ ratO.le z ratR.one ∧ ratO.le (ratR.mul (cN ratR 65536) y) ratR.one ∧
      ratO.le ratR.one (ratR.mul x (m y z 720 12)) ∧ ratO.le (ratR.mul x (m y z 721 12)) ratR.one := by
  have W1 : 1 ≤ W := Nat.le_trans (by decide) hW
  have E1 : 1 ≤ E := Nat.le_trans (WidNum.pos W W1 60) hE
  obtain ⟨hy, y0⟩ := RatPick.inv W W1
  obtain ⟨hj, j0⟩ := RatPick.inv E E1
  generalize invQ (cN ratR W) = y at hy y0
  generalize invQ (cN ratR E) = j at hj j0
  have w60 : ratR.mul (cN ratR (W ^ 60)) (m y (ratR.mul (cN ratR (W ^ 60)) j) 60 0) = ratR.one := WidNum.w_pw W y _ hy 60
  have z0 : ratO.le ratR.zero (ratR.mul (cN ratR (W ^ 60)) j) := mn (cn _) j0
  have z1 : ratO.le (ratR.mul (cN ratR (W ^ 60)) j) ratR.one := by
    rw [← hj]
    exact mm _ _ _ _ (cn _) j0 (RatPick.cmo hE) (ratO.le_refl _)
  have hz : ratR.mul (cN ratR E) (m y (ratR.mul (cN ratR (W ^ 60)) j) 60 1) = ratR.one := by
    rw [← show ratR.mul (m y (ratR.mul (cN ratR (W ^ 60)) j) 60 0) (m y (ratR.mul (cN ratR (W ^ 60)) j) 0 1) = m y (ratR.mul (cN ratR (W ^ 60)) j) 60 1 from m_mul y _ 60 0 0 1,
      show m y (ratR.mul (cN ratR (W ^ 60)) j) 0 1 = ratR.mul (cN ratR (W ^ 60)) j from by
        show ratR.mul ratR.one (ratR.mul ratR.one (ratR.mul (cN ratR (W ^ 60)) j)) = _
        rw [ratR.one_mul, ratR.one_mul]]
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (W ^ 60)) (m y (ratR.mul (cN ratR (W ^ 60)) j) 60 0)) (ratR.mul (cN ratR E) j)) ?_ (by rw [w60, hj, ratR.one_mul])
    generalize m y (ratR.mul (cN ratR (W ^ 60)) j) 60 0 = a
    generalize cN ratR (W ^ 60) = b
    generalize cN ratR E = c
    lib_ring
  generalize ratR.mul (cN ratR (W ^ 60)) j = z at hz z0 z1
  have yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one := by
    rw [← hy]
    exact mm _ _ _ _ (cn _) y0 (RatPick.cmo hW) (ratO.le_refl _)
  have q := nn y z y0 z0
  have e12 := WidNum.e_pw E y z hz 12
  change ratR.mul (cN ratR (E ^ 12)) (m y z 720 12) = ratR.one at e12
  refine ⟨y, z, hy, hz, y0, z0, z1, yb, ?_, ?_⟩
  · rw [← e12]
    exact mm _ _ _ _ (cn _) (q 720 12) h1 (ratO.le_refl _)
  · refine ratO.le_trans _ _ _ (mm _ _ _ _ (ratO.le_trans _ _ _ (cn _) h1) (q 721 12) h2 (ratO.le_refl _)) ?_
    have p := ErrNum.pay y z y0 z0 yb 8192 (by decide) 720 12
    have e := mm _ _ _ _ (cn (E ^ 12)) (q 720 12) (ratO.le_refl _) p
    rw [e12] at e
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) e
    rw [cm]
    generalize cN ratR 8192 = a
    generalize cN ratR (E ^ 12) = b
    show ratR.mul (ratR.mul a b) (m y z 721 12) = ratR.mul b (ratR.mul a (m y z 721 12))
    generalize m y z 721 12 = c
    lib_ring

end WPick
#print axioms WPick.lg
#print axioms WPick.sixty
#print axioms WPick.no_le
#print axioms WPick.scale
#print axioms WPick.yz
