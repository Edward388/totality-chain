/-
  lib/acc/AccF3Lower.lean — T46 shared library, P vs NP cell 5' (round 238, route (ii)): **Smolensky's lower bound,
  parity is not in small AC0[3]** for window 5's AF formulas. If an AF formula f all of whose MOD gates have
  modulus 3, with OR/AND fan-in ≤ K and depth h, computes the parity of 2m bits, then for every t ≥ 1 with
      16 · ((t + t)^h + 1)² ≤ 3m + 1
  its size satisfies 3^t ≤ 4 · szA f (smol_lower). (Taking t ≈ (√(3m)/4)^(1/h)/2 gives size ≥ 3^t/4, exponential in a
  root of m.) Proof: the Smolensky inequality (AccF3Par.par3_bound) with c = m + 1, the binomial tail and symmetry
  (AccBinom.nm_tail, nm_sym, nm_succ) and the central bound C(2m,m)²(3m+1) ≤ 2^(4m) (AccBinom.central).
    sq_le, smol_lower
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF3Par
import lib.acc.AccBinom

namespace LibAccF3Lower
open Found.Pnp815 LibAccYCoef LibAccF3Ap LibAccF3Par LibAccBinom LibAccEwAF2 LibAccEwAF3

theorem sq_le {a b : Nat} (h : a * a ≤ b * b) : a ≤ b :=
  match Nat.decLe a b with
  | isTrue hab => hab
  | isFalse hn => by
    have hgt : b + 1 ≤ a := Nat.gt_of_not_le hn
    have h2 : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hgt hgt
    have h3 : b * b + 1 ≤ (b + 1) * (b + 1) := by
      have e : (b + 1) * (b + 1) = b * b + 1 + (b + b) := by lib_nat
      rw [e]; exact Nat.le_add_right _ _
    exact absurd (Nat.le_trans h3 (Nat.le_trans h2 h)) (Nat.not_succ_le_self _)

/-- **Smolensky: parity needs size ≥ 3^t / 4 in AC0[3].** -/
theorem smol_lower (m K t : Nat) (ht : 1 ≤ t) (f : AF) (hm : ModP3 f) (hK : FanK K f)
    (hf : ∀ y : List Bool, y.length = m + m → evA (asgB y) f = parX y)
    (hD : 16 * (((t + t) ^ dpA f + 1) * ((t + t) ^ dpA f + 1)) ≤ 3 * m + 1) :
    3 ^ t ≤ 4 * szA f := by
  have hc : m + m + 1 ≤ (m + 1) + (m + 1) := Nat.le_of_lt (by
    show m + m + 1 < m + 1 + (m + 1)
    have e : m + 1 + (m + 1) = m + m + 1 + 1 := by lib_nat
    rw [e]; exact Nat.lt_succ_self _)
  obtain ⟨E, h1, h2⟩ := par3_bound (m + m) K t (m + 1) ht hc f hm hK hf
  have htail := nm_tail m ((t + t) ^ dpA f)
  have hsym := nm_sym (m + m) m (m + 1) (by lib_nat)
  have hsucc := nm_succ (m + m) m
  have hcen := central m
  have hpos : 0 < 2 ^ (m + m) := Nat.lt_of_lt_of_le Nat.zero_lt_one (LibAccEwParam.one_le_pow 2 (Nat.le_succ 1) (m + m))
  generalize (t + t) ^ dpA f = D at hD h2 htail
  generalize ch (m + m) m = X at htail hsucc hcen
  generalize 2 ^ (m + m) = N at h1 h2 hsym hcen hpos
  generalize nm (m + m) (m + 1 + D) = T at h2 htail
  generalize nm (m + m) m = A at hsym hsucc
  rw [hsucc] at htail hsym
  -- 4(D+1)X ≤ N
  have hq : (4 * (D + 1) * X) * (4 * (D + 1) * X) ≤ N * N := by
    have e : (4 * (D + 1) * X) * (4 * (D + 1) * X) = 16 * ((D + 1) * (D + 1)) * (X * X) := by lib_nat
    rw [e]
    refine Nat.le_trans (Nat.mul_le_mul_right _ hD) (Nat.le_trans (Nat.le_of_eq ?_) hcen)
    lib_nat
  have hX := sq_le hq
  -- N ≤ 4E
  have hN : N ≤ 4 * E := by
    have s1 : 4 * N ≤ 4 * E + 4 * T := by
      have := Nat.mul_le_mul_left 4 h2
      exact Nat.le_trans this (Nat.le_of_eq (by lib_nat))
    have s2 : 4 * T ≤ 4 * (A + X) + 4 * (D * X) := by
      have := Nat.mul_le_mul_left 4 htail
      exact Nat.le_trans this (Nat.le_of_eq (by lib_nat))
    have s4 : 4 * (A + X) + 4 * (D * X) ≤ 2 * N + 4 * (D + 1) * X := by
      have e : 4 * (A + X) + 4 * (D * X) = 2 * (A + (A + X)) + (2 * X + 4 * (D * X)) := by lib_nat
      rw [e, hsym]
      refine Nat.add_le_add_left ?_ _
      have e2 : 4 * (D + 1) * X = (2 * X + 4 * (D * X)) + 2 * X := by lib_nat
      rw [e2]; exact Nat.le_add_right _ _
    have s5 : N + 3 * N ≤ 4 * E + 3 * N := by
      have t1 : 4 * N ≤ 4 * E + (2 * N + 4 * (D + 1) * X) := Nat.le_trans s1 (Nat.add_le_add_left (Nat.le_trans s2 s4) _)
      have t2 : 4 * E + (2 * N + 4 * (D + 1) * X) ≤ 4 * E + 3 * N := by
        refine Nat.add_le_add_left ?_ _
        refine Nat.le_trans (Nat.add_le_add_left hX _) (Nat.le_of_eq ?_)
        lib_nat
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t1 t2)
      lib_nat
    exact le_of_add_r s5
  have hfin : 3 ^ t * N ≤ (4 * szA f) * N := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ hN) ?_
    have e : 3 ^ t * (4 * E) = 4 * (3 ^ t * E) := by generalize 3 ^ t = P; lib_nat
    rw [e]
    refine Nat.le_trans (Nat.mul_le_mul_left 4 h1) (Nat.le_of_eq ?_)
    generalize szA f = S; lib_nat
  exact Nat.le_of_mul_le_mul_right hfin hpos

end LibAccF3Lower

#print axioms LibAccF3Lower.sq_le
#print axioms LibAccF3Lower.smol_lower
