/-
  ym/OddPos — T45C, UV2: truncated partition functions of odd order are nonnegative once the order is large.
  With N = 2m+2 one has E_N(Y) = Y^N + N E_(N-1)(Y).  The integral of E_N(Y) is at least ((m+1)!)^2 (ym/EvenLow) and that of Y^N is
  at most b^N for |Y| ≤ b, so the integral of E_(2m+1)(Y) is nonnegative as soon as b^(m+1) ≤ (m+1)!, which holds for 2 b² ≤ m+1.
    fp_low       1 ≤ b, 2 b² ≤ M gives b^M ≤ M!
    odd_nn       **0 ≤ I(E_(2m+1)(Y)) for |Y| ≤ b and 2 b² ≤ m+1**, for every positive functional of the polynomial model
  Lean 4 core only, no axioms.
-/
import ym.EvenLow
import ym.PeakMean
import ym.WilsonStrict
import ym.ConcHalf

namespace OddPos

open YMChain LinkIntegral SU2Char HaarE PolyJensen JensenHaar BoundE EvenLow

theorem p_add (b x : Nat) : ∀ y, b ^ (x + y) = b ^ x * b ^ y
  | 0 => (Nat.mul_one _).symm
  | y + 1 => by
    show b ^ (x + y) * b = b ^ x * (b ^ y * b)
    rw [p_add b x y]
    lib_nat

theorem p_sq (b : Nat) : ∀ y, (b * b) ^ y = b ^ y * b ^ y
  | 0 => rfl
  | y + 1 => by
    show (b * b) ^ y * (b * b) = b ^ y * b * (b ^ y * b)
    rw [p_sq b y]
    lib_nat

theorem p_one (b : Nat) (h : 1 ≤ b) : ∀ y, 1 ≤ b ^ y
  | 0 => Nat.le_refl 1
  | y + 1 => Nat.mul_le_mul (p_one b h y) h

theorem fp_add : ∀ a n t, fp n (a + t) = fp n a * fp (n + a) t
  | 0, n, t => by
    rw [Nat.zero_add]
    show fp n t = 1 * fp n t
    lib_nat
  | a + 1, n, t => by
    rw [show a + 1 + t = a + t + 1 by lib_nat, show n + (a + 1) = n + 1 + a by lib_nat]
    show (n + 1) * fp (n + 1) (a + t) = (n + 1) * fp (n + 1) a * fp (n + 1 + a) t
    rw [fp_add a (n + 1) t]
    lib_nat

theorem fp_ge (c : Nat) : ∀ t n, c ≤ n + 1 → c ^ t ≤ fp n t
  | 0, _, _ => Nat.le_refl 1
  | t + 1, n, h => by
    have a := Nat.mul_le_mul (fp_ge c t (n + 1) (Nat.le_succ_of_le h)) h
    show c ^ t * c ≤ (n + 1) * fp (n + 1) t
    rw [show (n + 1) * fp (n + 1) t = fp (n + 1) t * (n + 1) by lib_nat]
    exact a

/-- **b^M ≤ M! for 2 b² ≤ M** -/
theorem fp_low (b M : Nat) (hb : 1 ≤ b) (h : 2 * (b * b) ≤ M) : b ^ M ≤ fp 0 M := by
  obtain ⟨s, e⟩ := ConcHalf.le_ex _ _ h
  have e2 : M = b * b + (b * b + s) := by
    rw [e]
    lib_nat
  rw [e2, fp_add, p_add]
  have a := fp_ge (b * b) (b * b + s) (0 + b * b) (by
    rw [Nat.zero_add]
    exact Nat.le_succ _)
  rw [p_sq] at a
  have c : b ^ (b * b) ≤ b ^ (b * b + s) := by
    rw [p_add]
    have q := Nat.mul_le_mul (Nat.le_refl (b ^ (b * b))) (p_one b hb s)
    rw [Nat.mul_one] at q
    exact q
  have d := Nat.mul_le_mul (fp_pos (b * b) 0) (Nat.le_trans (Nat.mul_le_mul c (Nat.le_refl (b ^ (b * b + s)))) a)
  rw [Nat.one_mul] at d
  exact d

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE.HaarE K O G L)

/-- **the truncated partition function of odd order is nonnegative** -/
theorem odd_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (b : Nat) (hb : 1 ≤ b) (Y : H.A) (hY : Bd K O H (cN K b) Y) (m : Nat)
    (hm : 2 * (b * b) ≤ m + 1) : O.le K.zero (H.I (EH K O H Y (2 * m + 1))) := by
  have a := (I_low K O H h1 h10 Y m).1
  have e : H.I (EH K O H Y (2 * m + 2)) = K.add (H.I (pwH K O H Y (2 * m + 2))) (K.mul (cN K (2 * m + 2)) (H.I (EH K O H Y (2 * m + 1)))) :=
    (H.I_add (pwH K O H Y (2 * m + 2)) (H.mul (H.const (cN K (2 * m + 2))) (EH K O H Y (2 * m + 1)))).trans
      (congrArg (K.add (H.I (pwH K O H Y (2 * m + 2)))) (H.I_smul (cN K (2 * m + 2)) (EH K O H Y (2 * m + 1))))
  have u := (bd_I K O H _ _ (PeakMean.bd_pwH K O H h1 _ Y hY (2 * m + 2))).2
  have f := fp_low b (m + 1) hb hm
  have g : O.le (pwR K (cN K b) (2 * m + 2)) (K.mul (low K m) (low K m)) := by
    rw [← WilsonStrict.cN_pw]
    unfold low
    rw [← SU2CharExp.cN_mul]
    apply SU2CharExp.cN_mono K O h1
    rw [show 2 * m + 2 = m + 1 + (m + 1) by lib_nat, p_add]
    exact Nat.mul_le_mul f f
  have t := UVRec.to_sub K O _ _ (O.le_trans _ _ _ u (O.le_trans _ _ _ g a))
  apply B2Box.nn_cancel K O (cN K (2 * m + 2)) _ (SU2CharExp.pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _)))
  refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
  rw [e]
  generalize H.I (pwH K O H Y (2 * m + 2)) = x
  generalize K.mul (cN K (2 * m + 2)) (H.I (EH K O H Y (2 * m + 1))) = y
  lib_ring

end OddPos

#print axioms OddPos.fp_low
#print axioms OddPos.odd_nn
