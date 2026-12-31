/-
  lib/LLIff.lean — T46 shared library, cycle 696 (G560): Lucas–Lehmer test (equivalence).

  q = 2^{2c+3} − 1 = k(b+b) + 1 (exponent p = 2c + 3 odd ≥ 3):
    md3_pow     2^{2c+3} ≡ 2 (mod 3)
    castN_pow   castN (aⁿ) = (castN a)ⁿ
    half_eq     x + x = y + y ⇒ x = y (Nat, without axioms)
    ll_conv     q prime ⇒ s_{2c+1} = 0 in ℤ/q      (converse direction)
    ll_iff      q prime ⇔ s_{p−2} = 0 in ℤ/q       (combined with LLMain.ll_prime)
  Lean 4 core only, no axioms.
-/
import lib.LLNum
import lib.FibModP
import lib.ProthTest

namespace LibLLIff
open DetChain LibRing LibMod LibEulerCrit LibLucasLehmer LibLucasEuler LibLucasDbl

theorem md3_pow : ∀ c, md 3 (2 ^ (2 * c + 3)) = 2
  | 0 => rfl
  | c + 1 => by
    show md 3 (2 ^ (2 * c + 3) * 2 * 2) = 2
    rw [show 2 ^ (2 * c + 3) * 2 * 2 = 2 ^ (2 * c + 3) + 3 * 2 ^ (2 * c + 3) by lib_nat, md_add_mul (by decide : 0 < 3)]
    exact md3_pow c

theorem castN_pow {R : Type} (K : CRing R) (a : Nat) : ∀ n, castN K (a ^ n) = pw K (castN K a) n
  | 0 => by show K.add K.one K.zero = K.one; lib_ring
  | n + 1 => by
    show castN K (a ^ n * a) = K.mul (pw K (castN K a) n) (castN K a)
    rw [LibFrob.castN_mul, castN_pow K a n]

theorem half_eq : ∀ x y : Nat, x + x = y + y → x = y
  | 0, 0, _ => rfl
  | 0, y + 1, h => by exact absurd h (by show ¬ (0 = Nat.succ (y + 1 + y)); exact fun e => Nat.noConfusion e)
  | x + 1, 0, h => by exact absurd h (by show ¬ (Nat.succ (x + 1 + x) = 0); exact fun e => Nat.noConfusion e)
  | x + 1, y + 1, h => by
    have : x + x = y + y := by
      have h' : Nat.succ (Nat.succ (x + x)) = Nat.succ (Nat.succ (y + y)) := by
        rw [show Nat.succ (Nat.succ (x + x)) = x + 1 + (x + 1) by lib_nat, h]; lib_nat
      exact Nat.succ.inj (Nat.succ.inj h')
    rw [half_eq x y this]

variable (b c : Nat) (hM : k (b + b) + 2 = 2 ^ (2 * c + 3))

abbrev F := znR (k (b + b))

include hM in
theorem b_pos : 1 ≤ b := by
  cases b with
  | succ b => exact Nat.succ_le_succ (Nat.zero_le b)
  | zero =>
    exfalso
    have h8 : 8 ≤ 2 ^ (2 * c + 3) := by
      show 1 * 8 ≤ 2 ^ (2 * c) * 2 * 2 * 2
      rw [show 2 ^ (2 * c) * 2 * 2 * 2 = 2 ^ (2 * c) * 8 by lib_nat]
      exact Nat.mul_le_mul (LibProth.pow2_pos (2 * c)) (Nat.le_refl 8)
    rw [← hM] at h8
    exact absurd h8 (by decide)

include hM in
theorem q_mod3 : FTAChain.rem 3 (k (b + b) + 1) = 1 := by
  rw [show (3 : Nat) = 2 + 1 from rfl, LibFTAB.rem_eq_md]
  have e : md 3 (k (b + b) + 1 + 1) = 2 := by rw [show k (b + b) + 1 + 1 = k (b + b) + 2 from rfl, hM]; exact md3_pow c
  rw [← md_add_l (by decide : 0 < 3)] at e
  have hr := md_lt (by decide : 0 < 3) (k (b + b) + 1)
  show md 3 (k (b + b) + 1) = 1
  generalize md 3 (k (b + b) + 1) = r at e hr
  cases r with
  | zero => exact absurd e (by decide)
  | succ r => cases r with
    | zero => rfl
    | succ r => cases r with
      | zero => exact absurd e (by decide)
      | succ r => exact absurd hr (by show ¬ (r + 3 < 3); exact Nat.not_lt_of_le (Nat.le_add_left 3 r))

include hM in
/-- **Converse:** q prime ⇒ s_{2c+1} = 0 (mod q). -/
theorem ll_conv (hp : LibZp.Prime1 (k (b + b))) : ll (F b) (four (F b)) (2 * c + 1) = (F b).zero := by
  have hb := b_pos b c hM
  have hc : castN (F b) (2 * (b + b + 1) + 1) = (F b).zero := LibCentralBinom2.two_h_zero (b + b + 1)
  -- 3^h = −1
  have h3 := LibLLNum.three_pow b hb hp (q_mod3 b c hM)
  have h3' : pw (F b) (three (F b)) (b + b + 1) = (F b).neg (F b).one := by
    rw [← h3]; congr 1
  -- 2^p = 1
  have h2p : pw (F b) (two (F b)) (2 * c + 3) = (F b).one := by
    have e : castN (F b) (2 ^ (2 * c + 3)) = (F b).one := by
      rw [← hM]; show (F b).add (F b).one (castN (F b) (k (b + b) + 1)) = _
      rw [hc]; generalize (F b) = M; lib_ring
    rw [castN_pow] at e
    rw [← e]; congr 1
  -- t = 2^{c+2}, t² = 2
  have ht : (F b).mul (pw (F b) (two (F b)) (c + 2)) (pw (F b) (two (F b)) (c + 2)) = two (F b) := by
    rw [← pw_add', show c + 2 + (c + 2) = 2 * c + 3 + 1 by lib_nat]
    show (F b).mul (pw (F b) (two (F b)) (2 * c + 3)) (two (F b)) = _
    rw [h2p]; generalize two (F b) = x; generalize (F b) = M; lib_ring
  have htne : pw (F b) (two (F b)) (c + 2) ≠ (F b).zero := by
    intro e; rw [e] at ht
    exact LibFibModP.two_ne (b + b) (by rw [← ht]; generalize (F b) = M; lib_ring)
  have h2h : pw (F b) (two (F b)) (b + b + 1) = (F b).one := by
    rw [← ht, mul_pw', ← pw_add', show b + b + 1 + (b + b + 1) = k (b + b) by show _ = 2 * (b + b + 1); rw [Nat.two_mul]]
    exact LibFermat.fermat_unit (k (b + b)) hp _ htne
  have hs : (F b).mul (two (F b)) (pw (F b) (two (F b)) (b + b)) = (F b).one := by
    rw [← h2h]; show _ = (F b).mul (pw (F b) (two (F b)) (b + b)) (two (F b)); generalize (F b) = M; lib_ring
  have hom := LibLLConv.om_half (F b) (b + b + 1) hp hc h3' h2h _ hs
  have hidx : b + b + 1 + 1 = 2 ^ (2 * c + 1 + 1) := by
    apply half_eq
    rw [show b + b + 1 + 1 + (b + b + 1 + 1) = k (b + b) + 2 by show _ = 2 * (b + b + 1) + 2; rw [Nat.two_mul]; lib_nat, hM]
    rw [show 2 * c + 3 = (2 * c + 1 + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_two]
  rw [hidx] at hom
  exact LibLLConv.ll_zero_of (F b) (2 * c + 1) hom

include hM in
/-- **Lucas–Lehmer test (equivalence).** -/
theorem ll_iff : (∀ d, d ∣ k (b + b) + 1 → d = 1 ∨ d = k (b + b) + 1) ↔ ll (F b) (four (F b)) (2 * c + 1) = (F b).zero :=
  ⟨fun hp => ll_conv b c hM hp, fun h0 => LibLLMain.ll_prime (2 * c + 1) (k (b + b)) hM h0⟩

end LibLLIff

#print axioms LibLLIff.half_eq
#print axioms LibLLIff.q_mod3
#print axioms LibLLIff.ll_conv
#print axioms LibLLIff.ll_iff

#print axioms LibLLIff.md3_pow
#print axioms LibLLIff.castN_pow
#print axioms LibLLIff.b_pos
