/-
  ym/PeakMom — T45, UV2 step (b), one link: the moments of the weight ((1+x)/2)^n of SU(2), x = Re tr U / 2.
  The weight x^(2k) does not single out the identity (it is as large at U = −1), so the peaked weight is a power of (1+x)/2.
  Let b j be the moments of x: b 1 = 0 and (j+1)(b j − b (j+2)) = 3 b (j+2), the identity ∫ (1−x²) f' = 3 ∫ x f for f = x^(j+1).
    B n j        = ∫ (1+x)^n x^j, by the recursion B (n+1) j = B n j + B n (j+1)
    stein        the same identity for f = (1+x)^n x^j
    peak_step    **(n+3) ∫ (1+x)^(n+1) = (2n+3) ∫ (1+x)^n**
    peak_low     2^n b 0 ≤ (n+1)² ∫ (1+x)^n
    mom_step     (j+4) mom (j+2) = 4 (j+1) mom j for the Haar moments of tr U (ym/SU2Haar), so they satisfy the hypotheses
  Lean 4 core only, no axioms.
-/
import ym.GaussCatalan
import ym.B2Box
import ym.VThetaLo
import ym.UVRec
import ym.R2aAbs
import ym.LevelPick

namespace PeakMom

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- ∫ (1+x)^n x^j -/
def B (b : Nat → R) : Nat → Nat → R
  | 0, j => b j
  | n + 1, j => K.add (B b n j) (B b n (j + 1))

/-- the hypotheses on the moments -/
def Mom (b : Nat → R) : Prop := b 1 = K.zero ∧
  ∀ j, K.mul (cN K (j + 1)) (K.add (b j) (K.neg (b (j + 2)))) = K.mul (cN K 3) (b (j + 2))

/-- **∫ (1−x²) f' = 3 ∫ x f for f = (1+x)^n x^j** -/
theorem stein (b : Nat → R) (h : Mom K b) : ∀ n,
    K.mul (cN K n) (K.add (B K b n 0) (K.neg (B K b n 1))) = K.mul (cN K 3) (B K b n 1) ∧
    ∀ j, K.add (K.mul (cN K n) (K.add (B K b n (j + 1)) (K.neg (B K b n (j + 2)))))
      (K.mul (cN K (j + 1)) (K.add (B K b n j) (K.neg (B K b n (j + 2))))) = K.mul (cN K 3) (B K b n (j + 2))
  | 0 => by
    constructor
    · show K.mul K.zero (K.add (b 0) (K.neg (b 1))) = K.mul (cN K 3) (b 1)
      rw [h.1]
      lib_ring
    · intro j
      show K.add (K.mul K.zero (K.add (b (j + 1)) (K.neg (b (j + 2))))) (K.mul (cN K (j + 1)) (K.add (b j) (K.neg (b (j + 2))))) = K.mul (cN K 3) (b (j + 2))
      rw [h.2 j]
      lib_ring
  | n + 1 => by
    obtain ⟨h0, hj⟩ := stein b h n
    constructor
    · show K.mul (K.add K.one (cN K n)) (K.add (K.add (B K b n 0) (B K b n 1)) (K.neg (K.add (B K b n 1) (B K b n 2)))) = K.mul (cN K 3) (K.add (B K b n 1) (B K b n 2))
      have h1 : K.add (K.mul (cN K n) (K.add (B K b n 1) (K.neg (B K b n 2)))) (K.mul (K.add K.one K.zero) (K.add (B K b n 0) (K.neg (B K b n 2)))) = K.mul (cN K 3) (B K b n 2) := hj 0
      refine Eq.trans (b := K.add (K.mul (cN K 3) (B K b n 1)) (K.mul (cN K 3) (B K b n 2))) ?_ (by lib_ring)
      rw [← h0, ← h1]
      lib_ring
    · intro j
      show K.add (K.mul (K.add K.one (cN K n)) (K.add (K.add (B K b n (j + 1)) (B K b n (j + 2))) (K.neg (K.add (B K b n (j + 2)) (B K b n (j + 3))))))
        (K.mul (cN K (j + 1)) (K.add (K.add (B K b n j) (B K b n (j + 1))) (K.neg (K.add (B K b n (j + 2)) (B K b n (j + 3))))))
        = K.mul (cN K 3) (K.add (B K b n (j + 2)) (B K b n (j + 3)))
      have a := hj j
      have c : K.add (K.mul (cN K n) (K.add (B K b n (j + 2)) (K.neg (B K b n (j + 3))))) (K.mul (K.add K.one (cN K (j + 1))) (K.add (B K b n (j + 1)) (K.neg (B K b n (j + 3))))) = K.mul (cN K 3) (B K b n (j + 3)) := hj (j + 1)
      refine Eq.trans (b := K.add (K.mul (cN K 3) (B K b n (j + 2))) (K.mul (cN K 3) (B K b n (j + 3)))) ?_ (by lib_ring)
      rw [← a, ← c]
      generalize cN K (j + 1) = u
      lib_ring

/-- **the moments of the peaked weight** -/
theorem peak_step (b : Nat → R) (h : Mom K b) (n : Nat) : K.mul (cN K (n + 3)) (B K b (n + 1) 0) = K.mul (cN K (2 * n + 3)) (B K b n 0) := by
  have h0 := (stein K b h n).1
  show K.mul (cN K (n + 3)) (K.add (B K b n 0) (B K b n 1)) = _
  rw [show 2 * n + 3 = n + (n + 3) by lib_nat, cN_add K n (n + 3), cN_add K n 3]
  generalize B K b n 0 = x at h0 ⊢
  generalize B K b n 1 = y at h0 ⊢
  generalize cN K 3 = c at h0 ⊢
  generalize cN K n = m at h0 ⊢
  have z : K.add (K.mul m (K.add x (K.neg y))) (K.neg (K.mul c y)) = K.zero := by rw [h0]; lib_ring
  refine Eq.trans (b := K.add (K.mul (K.add m (K.add m c)) x) (K.neg (K.add (K.mul m (K.add x (K.neg y))) (K.neg (K.mul c y))))) (by lib_ring) ?_
  rw [z]
  lib_ring

/-- **the peaked weight has integral at least (n+1)^(−2)** -/
theorem peak_low (O : ORing K) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (b : Nat → R) (h : Mom K b) (hb : O.le K.zero (b 0)) : ∀ n,
    O.le (K.mul (cN K (2 ^ n)) (b 0)) (K.mul (cN K ((n + 1) * (n + 1))) (B K b n 0)) ∧ O.le K.zero (B K b n 0)
  | 0 => ⟨O.le_refl _, hb⟩
  | n + 1 => by
    obtain ⟨ih, nn⟩ := peak_low O h1 h10 b h hb n
    have p3 : YMChain.Pos K O (cN K (n + 3)) := SU2CharExp.pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _))
    have ps : YMChain.Pos K O (cN K ((n + 1) * (n + 1))) := SU2CharExp.pos_of_ge_one K O h1 h10 _ (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (Nat.succ_le_succ (Nat.zero_le n)))
    have st := peak_step K b h n
    have cn := B2Box.cN_nn K O h1
    have nn' : O.le K.zero (B K b (n + 1) 0) := by
      apply B2Box.nn_cancel K O _ _ p3
      rw [st]
      exact O.mul_nonneg _ _ (cn _) nn
    refine ⟨?_, nn'⟩
    have nat : 2 * (n + 3) * ((n + 1) * (n + 1)) + (n * n + 6 * n + 6) = (n + 1 + 1) * (n + 1 + 1) * (2 * n + 3) := by lib_nat
    have e : K.add (K.mul (K.mul (cN K 2) (cN K (n + 3))) (cN K ((n + 1) * (n + 1)))) (cN K (n * n + 6 * n + 6)) = K.mul (cN K ((n + 1 + 1) * (n + 1 + 1))) (cN K (2 * n + 3)) := by
      rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← cN_add, nat]
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p3
    have w1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (cn 2) (cn (n + 3))) (UVRec.to_sub K O _ _ ih)
    have w2 := O.mul_nonneg _ _ (cn (n * n + 6 * n + 6)) nn
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ w1 w2) (R2aAbs.leq K O _ _ ?_)
    rw [show 2 ^ (n + 1) = 2 ^ n * 2 from rfl, SU2CharExp.cN_mul K (2 ^ n) 2]
    generalize B K b (n + 1) 0 = y at st ⊢
    generalize B K b n 0 = x at st ⊢
    generalize cN K (2 * n + 3) = t at st e
    generalize cN K (n + 3) = s at st e ⊢
    generalize cN K ((n + 1 + 1) * (n + 1 + 1)) = q at e ⊢
    generalize cN K ((n + 1) * (n + 1)) = p at e ⊢
    generalize cN K (n * n + 6 * n + 6) = r at e ⊢
    generalize cN K (2 ^ n) = w
    generalize cN K 2 = d at e ⊢
    generalize b 0 = z
    refine Eq.trans (b := K.add (K.mul (K.add (K.mul (K.mul d s) p) r) x) (K.neg (K.mul (K.mul (K.mul d s) w) z))) (by lib_ring) ?_
    rw [e]
    refine Eq.trans (b := K.add (K.mul q (K.mul t x)) (K.neg (K.mul (K.mul (K.mul d s) w) z))) (by lib_ring) ?_
    rw [← st]
    lib_ring

theorem mom_even (k : Nat) : (2 * k + 4) * SU2Haar.mom (2 * k + 2) = 4 * ((2 * k + 1) * SU2Haar.mom (2 * k)) := by
  have a := GaussCatalan.mom_fact k
  have b := GaussCatalan.mom_fact (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 2 by lib_nat] at b
  have f1 : SU2CharExp.fact (k + 1) = (k + 1) * SU2CharExp.fact k := by
    first | rfl | (show SU2CharExp.fact k * (k + 1) = _; lib_nat)
  have f2 : SU2CharExp.fact (k + 1 + 1) = (k + 2) * SU2CharExp.fact (k + 1) := by
    first | rfl | (show SU2CharExp.fact (k + 1) * (k + 1 + 1) = _; lib_nat)
  have f3 : SU2CharExp.fact (2 * k + 2) = (2 * k + 2) * ((2 * k + 1) * SU2CharExp.fact (2 * k)) := by
    first | rfl | (show SU2CharExp.fact (2 * k) * (2 * k + 1) * (2 * k + 1 + 1) = _; lib_nat)
  rw [f2, f3, ← a] at b
  have p0 : 1 ≤ SU2CharExp.fact k := SU2CharExp.fact_pos k
  have p1 : 1 ≤ SU2CharExp.fact (k + 1) := SU2CharExp.fact_pos (k + 1)
  have p : 1 ≤ (k + 1) * (SU2CharExp.fact k * SU2CharExp.fact (k + 1)) := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.mul_le_mul p0 p1)
  have e : (k + 1) * (SU2CharExp.fact k * SU2CharExp.fact (k + 1)) * ((2 * k + 4) * SU2Haar.mom (2 * k + 2))
      = (k + 1) * (SU2CharExp.fact k * SU2CharExp.fact (k + 1)) * (4 * ((2 * k + 1) * SU2Haar.mom (2 * k))) := by
    rw [f1] at b ⊢
    generalize SU2CharExp.fact k = f at b ⊢
    generalize SU2Haar.mom (2 * k + 2) = y at b ⊢
    generalize SU2Haar.mom (2 * k) = x at b ⊢
    have c := congrArg (fun z => 2 * z) b
    refine Eq.trans ?_ (c.trans ?_)
    · show _ = 2 * (y * ((k + 1) * f) * ((k + 2) * ((k + 1) * f)))
      lib_nat
    · show 2 * ((2 * k + 2) * ((2 * k + 1) * (x * f * ((k + 1) * f)))) = _
      lib_nat
  generalize (k + 1) * (SU2CharExp.fact k * SU2CharExp.fact (k + 1)) = c at p e
  have canc : ∀ u v : Nat, c * u ≤ c * v → u ≤ v := fun u v g => by
    cases Nat.lt_or_ge v u with
    | inr q => exact q
    | inl q =>
      have t := Nat.le_trans (Nat.mul_le_mul_left c q) g
      exact absurd (Nat.le_trans (Nat.add_le_add_left p (c * v)) t) (Nat.not_succ_le_self _)
  exact Nat.le_antisymm (canc _ _ (Nat.le_of_eq e)) (canc _ _ (Nat.le_of_eq e.symm))

/-- **the Haar moments of tr U** -/
theorem mom_step : ∀ j, (j + 4) * SU2Haar.mom (j + 2) = 4 * ((j + 1) * SU2Haar.mom j) := fun j => by
  have two : ∀ j, (∃ k, j = 2 * k) ∨ ∃ k, j = 2 * k + 1 := fun j => by
    induction j with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ j ih =>
      cases ih with
      | inl h => obtain ⟨k, e⟩ := h; exact Or.inr ⟨k, by rw [e]⟩
      | inr h => obtain ⟨k, e⟩ := h; exact Or.inl ⟨k + 1, by rw [e]; lib_nat⟩
  cases two j with
  | inl h =>
    obtain ⟨k, e⟩ := h
    subst e
    exact mom_even k
  | inr h =>
    obtain ⟨k, e⟩ := h
    subst e
    rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by lib_nat, SU2Haar.odd_zero, SU2Haar.odd_zero]
    lib_nat

/-- moments b j with 2^j b j = mom j satisfy the hypotheses -/
theorem mom_ok (O : ORing K) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (b : Nat → R) (hb : ∀ j, K.mul (cN K (2 ^ j)) (b j) = cN K (SU2Haar.mom j)) : Mom K b := by
  have pw : ∀ j, YMChain.Pos K O (cN K (2 ^ j)) := fun j => SU2CharExp.pos_of_ge_one K O h1 h10 _ (LevelPick.one_pw 2 (by decide) j)
  have canc : ∀ c x y : R, YMChain.Pos K O c → K.mul c x = K.mul c y → x = y := fun c x y hc e => by
    have t : ∀ u v : R, K.mul c u = K.mul c v → O.le u v := fun u v e => by
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ hc
      refine R2aAbs.leq K O _ _ ?_
      rw [show K.mul c (K.add v (K.neg u)) = K.add (K.mul c v) (K.neg (K.mul c u)) by lib_ring, e]
      lib_ring
    exact O.le_antisymm _ _ (t _ _ e) (t _ _ e.symm)
  constructor
  · refine canc _ _ _ (pw 1) ?_
    rw [hb 1]
    show K.zero = K.mul _ K.zero
    lib_ring
  · intro j
    refine canc _ _ _ (pw (j + 2)) ?_
    have e := congrArg (cN K) (mom_step j)
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← hb (j + 2), ← hb j, show j + 4 = j + 1 + 3 by lib_nat, cN_add K (j + 1) 3] at e
    rw [show 2 ^ (j + 2) = 4 * 2 ^ j by show 2 ^ j * 2 * 2 = _; lib_nat] at e ⊢
    rw [SU2CharExp.cN_mul K 4] at e ⊢
    generalize b (j + 2) = y at e ⊢
    generalize b j = x at e ⊢
    generalize cN K (j + 1) = m at e ⊢
    generalize cN K 3 = c at e ⊢
    generalize cN K 4 = d at e ⊢
    generalize cN K (2 ^ j) = w at e ⊢
    have z : K.add (K.mul (K.add m c) (K.mul (K.mul d w) y)) (K.neg (K.mul d (K.mul m (K.mul w x)))) = K.zero := by rw [e]; lib_ring
    refine Eq.trans (b := K.add (K.mul (K.mul d w) (K.mul c y)) (K.neg (K.add (K.mul (K.add m c) (K.mul (K.mul d w) y)) (K.neg (K.mul d (K.mul m (K.mul w x))))))) (by lib_ring) ?_
    rw [z]
    lib_ring

end PeakMom

#print axioms PeakMom.stein
#print axioms PeakMom.peak_step
#print axioms PeakMom.peak_low
#print axioms PeakMom.mom_step
#print axioms PeakMom.mom_ok
