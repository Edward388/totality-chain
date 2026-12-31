/-
  lib/ANzMult.lean — T46 shared library (G2646, for agent1 / agent2 (supports of multiplicative functions)):
    nzI             the nonvanishing indicator Int → Nat (0 at 0, 1 elsewhere)
    nzI_mul         nzI (a b) = nzI a · nzI b                 (no zero divisors, Nat form)
    nzI_ne / ne_of_nzI   nzI z = 1 ↔ z ≠ 0
    nz_mult         a multiplicative ⇒ n ↦ nzI (a n) multiplicative
    mult_eq_nat     F, G multiplicative Nat functions agreeing at 1 and at every prime power ⇒ F n = G n (n > 0)
    alt_sum         Σ_{i ≤ m} (−1)^i = 1 (m even), 0 (m odd)     (1 ⋆ (−1)^· at a prime power)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ATauBound

namespace LibANzMult
open DetChain LibNewton LibCvAlg LibInt LibDirConv LibARamGlobal LibAMult LibAVPoly LibABound LibAWeil LibNormPiA

def nzI : Int → Nat
  | Int.ofNat 0 => 0
  | Int.ofNat (_ + 1) => 1
  | Int.negSucc _ => 1

theorem nzI_mul : ∀ a b : Int, nzI (a * b) = nzI a * nzI b
  | Int.ofNat 0, b => by
    show nzI (0 * b) = 0 * nzI b
    rw [show (0 : Int) * b = 0 by lib_int, Nat.zero_mul]; rfl
  | Int.ofNat (m + 1), Int.ofNat 0 => by
    show nzI (Int.ofNat (m + 1) * 0) = 1 * 0
    rw [show Int.ofNat (m + 1) * 0 = 0 by lib_int]; rfl
  | Int.negSucc m, Int.ofNat 0 => by
    show nzI (Int.negSucc m * 0) = 1 * 0
    rw [show Int.negSucc m * 0 = 0 by lib_int]; rfl
  | Int.ofNat (m + 1), Int.ofNat (n + 1) => by
    show nzI (Int.ofNat ((m + 1) * (n + 1))) = 1 * 1
    rw [show (m + 1) * (n + 1) = (m * n + m + n) + 1 by lib_nat]; rfl
  | Int.ofNat (m + 1), Int.negSucc n => by
    show nzI (Int.negOfNat ((m + 1) * (n + 1))) = 1 * 1
    rw [show (m + 1) * (n + 1) = (m * n + m + n) + 1 by lib_nat]; rfl
  | Int.negSucc m, Int.ofNat (n + 1) => by
    show nzI (Int.negOfNat ((m + 1) * (n + 1))) = 1 * 1
    rw [show (m + 1) * (n + 1) = (m * n + m + n) + 1 by lib_nat]; rfl
  | Int.negSucc m, Int.negSucc n => by
    show nzI (Int.ofNat ((m + 1) * (n + 1))) = 1 * 1
    rw [show (m + 1) * (n + 1) = (m * n + m + n) + 1 by lib_nat]; rfl

theorem nzI_ne : ∀ z : Int, z ≠ 0 → nzI z = 1
  | Int.ofNat 0, h => absurd rfl h
  | Int.ofNat (_ + 1), _ => rfl
  | Int.negSucc _, _ => rfl

theorem nzI_zero : nzI 0 = 0 := rfl

theorem ne_of_nzI : ∀ z : Int, nzI z = 1 → z ≠ 0
  | Int.ofNat 0, h, _ => absurd h (fun h' => nomatch h')
  | Int.ofNat (_ + 1), _, h0 => nomatch h0
  | Int.negSucc _, _, h0 => nomatch h0

theorem nz_mult (a : Nat → Int) (ha : Mult intR a) : NMult (fun n => nzI (a n)) := fun x y hx hy hc => by
  show nzI (a (x * y)) = nzI (a x) * nzI (a y)
  rw [ha x y hx hy hc]; exact nzI_mul (a x) (a y)

/-- **Multiplicative functions are determined by prime powers.** -/
theorem mult_eq_nat (F G : Nat → Nat) (hF : NMult F) (hG : NMult G) (h1 : F 1 = G 1)
    (hpp : ∀ p k, LibPrimePow.Prime p → F (p ^ (k + 1)) = G (p ^ (k + 1))) : ∀ n, 0 < n → F n = G n := fun n hn =>
  Nat.le_antisymm
    (mult_dom F G hF hG (Nat.le_of_eq h1) (fun p k hp => Nat.le_of_eq (hpp p k hp)) n n (Nat.le_refl n) hn)
    (mult_dom G F hG hF (Nat.le_of_eq h1.symm) (fun p k hp => Nat.le_of_eq (hpp p k hp).symm) n n (Nat.le_refl n) hn)

/-- Partial sums of a sequence: 1 ⋆ h at a prime power. -/
theorem cv_one_left (h : Nat → Int) : ∀ k, cv intR one1 h (k + 1) = h (k + 1) + cv intR one1 h k := fun k => by
  show 1 * h (k + 1) + cv intR (fun i => one1 (i + 1)) h k = _
  rw [cv_ext intR k (fun i => one1 (i + 1)) one1 h h (fun _ => rfl) (fun _ => rfl)]
  generalize cv intR one1 h k = S; generalize h (k + 1) = X; lib_int

theorem alt_sum : ∀ i, cv intR one1 (powZ (-1)) (2 * i) = 1 ∧ cv intR one1 (powZ (-1)) (2 * i + 1) = 0
  | 0 => ⟨rfl, rfl⟩
  | i + 1 => by
    obtain ⟨_, h1⟩ := alt_sum i
    have e0 : cv intR one1 (powZ (-1)) (2 * (i + 1)) = powZ (-1) (2 * i + 2) + 0 := by
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by lib_nat, cv_one_left, h1]
    have hpe : powZ (-1 : Int) (2 * i + 2) = 1 := by
      have : ∀ j, powZ (-1 : Int) (2 * j) = 1 := by
        intro j; induction j with
        | zero => rfl
        | succ j ih =>
          show (-1) * ((-1) * powZ (-1 : Int) (2 * j)) = 1
          rw [ih]; rfl
      rw [show 2 * i + 2 = 2 * (i + 1) by lib_nat]; exact this (i + 1)
    have e0' : cv intR one1 (powZ (-1)) (2 * (i + 1)) = 1 := by rw [e0, hpe]; rfl
    refine ⟨e0', ?_⟩
    rw [show 2 * (i + 1) + 1 = 2 * (i + 1) + 1 from rfl, cv_one_left, e0']
    show (-1) * powZ (-1 : Int) (2 * (i + 1)) + 1 = 0
    rw [show 2 * (i + 1) = 2 * i + 2 by lib_nat, hpe]; rfl

end LibANzMult

#print axioms LibANzMult.nzI_mul
#print axioms LibANzMult.nzI_ne
#print axioms LibANzMult.ne_of_nzI
#print axioms LibANzMult.nz_mult
#print axioms LibANzMult.mult_eq_nat
#print axioms LibANzMult.cv_one_left
#print axioms LibANzMult.alt_sum

#print axioms LibANzMult.nzI_zero
