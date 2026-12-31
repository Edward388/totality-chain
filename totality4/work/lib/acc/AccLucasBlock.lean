/-
  lib/acc/AccLucasBlock.lean — T46 shared library (P vs NP cell 5' round 1700, route (v3) step 1). Lucas's theorem
  in block form for a prime p = k + 1 and P = p^j: for c, r < P, C(P M + c, P a + r) ≡ C(M, a) C(c, r) (mod p)
  (block_lucas, induction on M with AccLucasC.lucas_pp and Pascal). Consequences: C(p − 1, r) ≢ 0 for r ≤ p − 1
  (Cpm1_ne), and C(p^L − 1, i) ≢ 0 for i ≤ p^L − 1 (full_digits, with allq L = p^L − 1).
    mul_ne, block_lucas, Cp_zero, Cpm1_ne, allq, allq_succ_pp, full_digits
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucasC

namespace LibAccLucasBlock
open LibMod LibBinom LibZp LibAccLucasA LibAccLucasB LibAccLucasC

variable {k : Nat} (hp : Prime1 k)

include hp in
/-- a product of two nonzero residues mod a prime is nonzero. -/
theorem mul_ne (a b : Nat) (ha : md (k + 1) a ≠ 0) (hb : md (k + 1) b ≠ 0) : md (k + 1) (a * b) ≠ 0 := by
  have hn : 0 < k + 1 := Nat.succ_pos k
  intro h
  cases LibGcd.euclid_prime hp (dvd_of_md_zero h) with
  | inl h1 => exact ha (md_zero_of_dvd hn h1)
  | inr h2 => exact hb (md_zero_of_dvd hn h2)

theorem add_mul' (a b : Nat) : ∀ c, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => by
    show (a + b) * c + (a + b) = (a * c + a) + (b * c + b)
    rw [add_mul' a b c]
    generalize a * c = x; generalize b * c = y
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc y a b, Nat.add_comm y a, Nat.add_assoc a y b]

include hp in
/-- **block Lucas.** -/
theorem block_lucas (j c r : Nat) (hc : c < pp (k + 1) j) (hr : r < pp (k + 1) j) :
    ∀ M a, md (k + 1) (C (pp (k + 1) j * M + c) (pp (k + 1) j * a + r)) = md (k + 1) (C M a * C c r)
  | 0, 0 => by
    rw [show pp (k + 1) j * 0 + c = c by rw [Nat.mul_zero, Nat.zero_add],
      show pp (k + 1) j * 0 + r = r by rw [Nat.mul_zero, Nat.zero_add], C_zero_right, Nat.one_mul]
  | 0, a + 1 => by
    have hlt : c < pp (k + 1) j * (a + 1) + r :=
      Nat.lt_of_lt_of_le hc (Nat.le_trans (by rw [Nat.mul_succ]; exact Nat.le_add_left _ _) (Nat.le_add_right _ r))
    rw [show pp (k + 1) j * 0 + c = c by rw [Nat.mul_zero, Nat.zero_add], C_lt_zero hlt,
      show C 0 (a + 1) = 0 from rfl, Nat.zero_mul]
  | M + 1, a => by
    have hn : 0 < k + 1 := Nat.succ_pos k
    rw [show pp (k + 1) j * (M + 1) + c = pp (k + 1) j + (pp (k + 1) j * M + c) by
      rw [Nat.mul_succ, Nat.add_comm (pp (k + 1) j * M) (pp (k + 1) j), Nat.add_assoc]]
    rw [lucas_pp hp j]
    cases a with
    | zero =>
      rw [show pp (k + 1) j * 0 + r = r by rw [Nat.mul_zero, Nat.zero_add], shiftBy_lt _ _ r hr]
      have e0 : C (pp (k + 1) j * M + c) r + 0 = C (pp (k + 1) j * M + c) r := rfl
      rw [e0]
      have ih := block_lucas j c r hc hr M 0
      rw [show pp (k + 1) j * 0 + r = r by rw [Nat.mul_zero, Nat.zero_add]] at ih
      rw [ih, C_zero_right, C_zero_right]
    | succ a' =>
      rw [show pp (k + 1) j * (a' + 1) + r = pp (k + 1) j + (pp (k + 1) j * a' + r) by
        rw [Nat.mul_succ, Nat.add_comm (pp (k + 1) j * a') (pp (k + 1) j), Nat.add_assoc], shiftBy_add,
        ← show pp (k + 1) j * (a' + 1) + r = pp (k + 1) j + (pp (k + 1) j * a' + r) by
        rw [Nat.mul_succ, Nat.add_comm (pp (k + 1) j * a') (pp (k + 1) j), Nat.add_assoc]]
      rw [md_add hn, block_lucas j c r hc hr M (a' + 1), block_lucas j c r hc hr M a', ← md_add hn]
      show _ = md (k + 1) ((C M a' + C M (a' + 1)) * C c r)
      rw [add_mul', Nat.add_comm (C M a' * C c r)]

include hp in
theorem Cp_zero (i : Nat) (h0 : 0 < i) (hi : i < k + 1) : md (k + 1) (C (k + 1) i) = 0 := by
  rw [C_prime_md hp i, shiftBy_lt _ _ i hi]
  cases i with
  | zero => exact absurd h0 (Nat.lt_irrefl 0)
  | succ i' => exact md_of_lt (Nat.succ_pos k) (Nat.succ_pos k)

include hp in
/-- C(p − 1, r) ≢ 0 (mod p) for r ≤ p − 1. -/
theorem Cpm1_ne (hk : 0 < k) : ∀ r, r ≤ k → md (k + 1) (C k r) ≠ 0
  | 0, _ => by rw [C_zero_right, md_of_lt (Nat.succ_pos k) (Nat.succ_lt_succ hk)]; exact fun h => Nat.noConfusion h
  | r + 1, h => by
    have hn : 0 < k + 1 := Nat.succ_pos k
    have ih := Cpm1_ne hk r (Nat.le_trans (Nat.le_succ r) h)
    have hz := Cp_zero hp (r + 1) (Nat.succ_pos r) (Nat.succ_le_succ h)
    rw [pascal] at hz
    intro h1
    apply ih
    rw [md_add hn, h1] at hz
    have e0 : md (k + 1) (C k r) + 0 = md (k + 1) (C k r) := rfl
    rw [e0, md_md hn] at hz
    exact hz

/-- p^L − 1. -/
def allq (k : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => pp (k + 1) 1 * allq k L + k

include hp in
/-- **C(p^L − 1, i) ≢ 0 (mod p)** for i ≤ p^L − 1. -/
theorem full_digits (hk : 0 < k) : ∀ L i, i ≤ allq k L → md (k + 1) (C (allq k L) i) ≠ 0
  | 0, i, h => by
    have : i = 0 := Nat.le_zero.mp h
    rw [this]
    show md (k + 1) 1 ≠ 0
    rw [md_of_lt (Nat.succ_pos k) (Nat.succ_lt_succ hk)]; exact fun h => Nat.noConfusion h
  | L + 1, i, h => by
    have hn : 0 < k + 1 := Nat.succ_pos k
    have hP : pp (k + 1) 1 = k + 1 := by show (k + 1) * 1 = k + 1; rw [Nat.mul_one]
    have hs := LibMod.spec (k + 1) i
    have hr : md (k + 1) i < pp (k + 1) 1 := by rw [hP]; exact md_lt hn i
    have hkP : k < pp (k + 1) 1 := by rw [hP]; exact Nat.lt_succ_self k
    have hi : i = pp (k + 1) 1 * dv (k + 1) i + md (k + 1) i := by rw [hP]; exact hs
    have e : C (allq k (L + 1)) i = C (pp (k + 1) 1 * allq k L + k) (pp (k + 1) 1 * dv (k + 1) i + md (k + 1) i) := by
      rw [← hi]; rfl
    rw [e, block_lucas hp 1 k (md (k + 1) i) hkP hr]
    have hrk : md (k + 1) i ≤ k := Nat.le_of_lt_succ (md_lt hn i)
    apply mul_ne hp _ _ _ (Cpm1_ne hp hk _ hrk)
    apply full_digits hk L
    -- dv i ≤ allq L
    have h' : i ≤ pp (k + 1) 1 * allq k L + k := h
    rw [hP] at h'
    have h2 : (k + 1) * dv (k + 1) i ≤ (k + 1) * allq k L + k :=
      Nat.le_trans (Nat.le_add_right ((k + 1) * dv (k + 1) i) (md (k + 1) i)) (by rw [← hs]; exact h')
    cases Nat.lt_or_ge (allq k L) (dv (k + 1) i) with
    | inl hl =>
      have h3 : (k + 1) * (allq k L + 1) ≤ (k + 1) * dv (k + 1) i := Nat.mul_le_mul_left (k + 1) hl
      rw [Nat.mul_succ] at h3
      exact absurd (Nat.le_trans h3 h2) (Nat.not_le_of_gt (Nat.add_lt_add_left (Nat.lt_succ_self k) _))
    | inr hg => exact hg

end LibAccLucasBlock

#print axioms LibAccLucasBlock.add_mul'
#print axioms LibAccLucasBlock.mul_ne
#print axioms LibAccLucasBlock.block_lucas
#print axioms LibAccLucasBlock.Cp_zero
#print axioms LibAccLucasBlock.Cpm1_ne
#print axioms LibAccLucasBlock.full_digits
