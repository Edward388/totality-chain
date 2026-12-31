/-
  lib/acc/AccEvalI.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C1)): integer polynomials in gate
  variables and Fact 2.7 of Beigel–Tarui. A polynomial is a list of (coefficient, mask); a mask lists gate numbers.
    evalI r v        value at an integer point v
    norm r           sum of |coefficients|
    evalI_bound      at a 0/1 point, evalI r v = a - b with a + b ≤ norm r
    evalI_cong       congruent points mod M give congruent values mod M
    fact27           if every a_i is 0 or 1 modulo m (balanced residue) and 2 norm r < m^(2^j), then
                     bmod (m^(2^j)) (evalI r (ampN j ∘ a)) = evalI r (bmod m ∘ a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBMod
import lib.acc.AccModAmp

namespace LibAccEvalI
open LibInt LibAccBMod LibAccModAmp

/-- product of the variables in a mask. -/
def monI (v : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: is => v i * monI v is

/-- value of a gate-variable polynomial at an integer point. -/
def evalI : List (Int × List Nat) → (Nat → Int) → Int
  | [], _ => 0
  | (c, ms) :: r, v => c * monI v ms + evalI r v

/-- sum of the absolute values of the coefficients. -/
def norm : List (Int × List Nat) → Nat
  | [] => 0
  | (c, _) :: r => c.natAbs + norm r

/-- x ≡ y (mod M). -/
def CongM (M x y : Int) : Prop := ∃ t : Int, x = y + M * t

theorem cong_refl (M x : Int) : CongM M x x := ⟨0, by lib_int⟩

theorem cong_add {M x y x' y' : Int} (h : CongM M x y) (h' : CongM M x' y') : CongM M (x + x') (y + y') :=
  match h, h' with
  | ⟨t, ht⟩, ⟨t', ht'⟩ => ⟨t + t', by rw [ht, ht']; lib_int⟩

theorem cong_mul {M x y x' y' : Int} (h : CongM M x y) (h' : CongM M x' y') : CongM M (x * x') (y * y') :=
  match h, h' with
  | ⟨t, ht⟩, ⟨t', ht'⟩ => ⟨t * y' + y * t' + M * t * t', by rw [ht, ht']; lib_int⟩

theorem monI_cong {M : Int} {x y : Nat → Int} (h : ∀ i, CongM M (x i) (y i)) : ∀ ms, CongM M (monI x ms) (monI y ms)
  | [] => cong_refl M 1
  | i :: is => cong_mul (h i) (monI_cong h is)

/-- **Congruence.** -/
theorem evalI_cong {M : Int} {x y : Nat → Int} (h : ∀ i, CongM M (x i) (y i)) : ∀ r, CongM M (evalI r x) (evalI r y)
  | [] => cong_refl M 0
  | (c, ms) :: r => cong_add (cong_mul (cong_refl M c) (monI_cong h ms)) (evalI_cong h r)

theorem monI01 (v : Nat → Int) (hv : ∀ i, v i = 0 ∨ v i = 1) : ∀ ms, monI v ms = 0 ∨ monI v ms = 1
  | [] => Or.inr rfl
  | i :: is =>
    match hv i, monI01 v hv is with
    | Or.inl h, _ => Or.inl (by show v i * monI v is = 0; rw [h]; lib_int)
    | Or.inr h, Or.inl h' => Or.inl (by show v i * monI v is = 0; rw [h, h']; lib_int)
    | Or.inr h, Or.inr h' => Or.inr (by show v i * monI v is = 1; rw [h, h']; lib_int)

theorem pm : ∀ c : Int, ∃ a b : Nat, c = Int.ofNat a - Int.ofNat b ∧ a + b ≤ c.natAbs
  | Int.ofNat k => ⟨k, 0, by show Int.ofNat k = Int.ofNat k - 0; lib_int, Nat.le_refl k⟩
  | Int.negSucc k => ⟨0, k + 1, by show -(Int.ofNat k + 1) = 0 - (Int.ofNat k + 1); lib_int,
      Nat.le_of_eq (Nat.zero_add (k + 1))⟩

/-- **Bound at a 0/1 point.** -/
theorem evalI_bound (v : Nat → Int) (hv : ∀ i, v i = 0 ∨ v i = 1) :
    ∀ r, ∃ a b : Nat, evalI r v = Int.ofNat a - Int.ofNat b ∧ a + b ≤ norm r
  | [] => ⟨0, 0, rfl, Nat.le_refl 0⟩
  | (c, ms) :: r =>
    match evalI_bound v hv r, pm c, monI01 v hv ms with
    | ⟨a2, b2, h2, l2⟩, _, Or.inl hm => ⟨a2, b2, by
        show c * monI v ms + evalI r v = Int.ofNat a2 - Int.ofNat b2
        rw [hm, h2]; lib_int, Nat.le_trans l2 (Nat.le_add_left _ _)⟩
    | ⟨a2, b2, h2, l2⟩, ⟨a1, b1, h1, l1⟩, Or.inr hm => ⟨a1 + a2, b1 + b2, by
        show c * monI v ms + evalI r v = Int.ofNat a1 + Int.ofNat a2 - (Int.ofNat b1 + Int.ofNat b2)
        rw [hm, h2, h1]; lib_int, by
        show a1 + a2 + (b1 + b2) ≤ c.natAbs + norm r
        rw [show a1 + a2 + (b1 + b2) = (a1 + b1) + (a2 + b2) by lib_nat]
        exact Nat.add_le_add l1 l2⟩

/-- **Small values are fixed by bmod.** -/
theorem bmod_small {M : Nat} (hM : 0 < M) (a b : Nat) (h : 2 * (a + b) < M) :
    bmod M (Int.ofNat a - Int.ofNat b) = Int.ofNat a - Int.ofNat b := by
  cases hb : Nat.ble b a
  · match Nat.le.dest (lt_of_ble_false _ _ hb) with
    | ⟨d, hd⟩ =>
      subst hd
      have e : Int.ofNat a - Int.ofNat (a + 1 + d) = Int.negSucc d := by
        show Int.ofNat a - (Int.ofNat a + 1 + Int.ofNat d) = -(Int.ofNat d + 1); lib_int
      rw [e]
      exact bmod_negSucc hM (Nat.lt_of_le_of_lt
        (Nat.le.intro (show 2 * (d + 1) + 4 * a = 2 * (a + (a + 1 + d)) by lib_nat)) h)
  · match Nat.le.dest (le_of_ble _ _ hb) with
    | ⟨d, hd⟩ =>
      subst hd
      have e : Int.ofNat (b + d) - Int.ofNat b = Int.ofNat d := by
        show Int.ofNat b + Int.ofNat d - Int.ofNat b = Int.ofNat d; lib_int
      rw [e]
      exact bmod_ofNat hM (Nat.le_of_lt (Nat.lt_of_le_of_lt
        (Nat.le.intro (show 2 * d + 4 * b = 2 * (b + d + b) by lib_nat)) h))

/-- m^(2^j) in Nat. -/
def sqNat (m : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => sqNat m j * sqNat m j

theorem sqNat_cast (m : Nat) : ∀ j, Int.ofNat (sqNat m j) = sqN (Int.ofNat m) j
  | 0 => rfl
  | j + 1 => by
    show Int.ofNat (sqNat m j * sqNat m j) = sqN (Int.ofNat m) j * sqN (Int.ofNat m) j
    rw [← sqNat_cast m j]; rfl

/-- amplification keeps a 0/1 residue and lifts it to m^(2^j). -/
theorem amp_cong {m : Nat} (hm : 0 < m) (j : Nat) (y : Int) (h01 : bmod m y = 0 ∨ bmod m y = 1) :
    CongM (Int.ofNat (sqNat m j)) (ampN j y) (bmod m y) := by
  rw [sqNat_cast m j]
  match bmod_spec hm y with
  | ⟨t, ht⟩ =>
    have e : y = (y + Int.ofNat m * t) - Int.ofNat m * t := by lib_int
    rw [← ht] at e
    match h01 with
    | Or.inl h0 =>
      rw [h0] at e
      match ampN_zero (Int.ofNat m) j y (-t) (by rw [e]; lib_int) with
      | ⟨t', ht'⟩ => rw [h0]; exact ⟨t', by rw [ht']; lib_int⟩
    | Or.inr h1 =>
      rw [h1] at e
      match ampN_one (Int.ofNat m) j y (-t) (by rw [e]; lib_int) with
      | ⟨t', ht'⟩ => rw [h1]; exact ⟨t', by rw [ht']; lib_int⟩

/-- **Fact 2.7 (Beigel–Tarui).** -/
theorem fact27 {m : Nat} (hm : 0 < m) (j : Nat) (a : Nat → Int)
    (h01 : ∀ i, bmod m (a i) = 0 ∨ bmod m (a i) = 1) (r : List (Int × List Nat))
    (hN : 2 * norm r < sqNat m j) :
    bmod (sqNat m j) (evalI r (fun i => ampN j (a i))) = evalI r (fun i => bmod m (a i)) := by
  have hM : 0 < sqNat m j := Nat.lt_of_le_of_lt (Nat.zero_le _) hN
  match evalI_cong (fun i => amp_cong hm j (a i) (h01 i)) r with
  | ⟨t, ht⟩ =>
    rw [ht, bmod_add_mul hM]
    match evalI_bound (fun i => bmod m (a i)) h01 r with
    | ⟨x, y, hxy, hle⟩ =>
      rw [hxy]
      exact bmod_small hM x y (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) hN)

end LibAccEvalI

#print axioms LibAccEvalI.evalI_cong
#print axioms LibAccEvalI.evalI_bound
#print axioms LibAccEvalI.bmod_small
#print axioms LibAccEvalI.amp_cong
#print axioms LibAccEvalI.fact27

#print axioms LibAccEvalI.cong_refl
#print axioms LibAccEvalI.cong_add
#print axioms LibAccEvalI.cong_mul
#print axioms LibAccEvalI.monI_cong
#print axioms LibAccEvalI.monI01
#print axioms LibAccEvalI.pm
#print axioms LibAccEvalI.sqNat_cast
