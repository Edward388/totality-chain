/-
  lib/SU2CGSupp.lean — T46 shared library, cycle 571 (G275): support of SU(2) Clebsch–Gordan coefficients.

  cgc j m k (SU2Orth: χ_jχ_{j+m} = Σ castN(cgc j m k)χ_k):
    odd_ne_even   2i + 1 ≠ 2j
    cgc_low       k < m ⇒ cgc j m k = 0
    cgc_hit       i ≤ j ⇒ cgc j m (m + i + i) = 1
    cgc_odd       cgc j m (m + (i + i + 1)) = 0
  i.e. χ_jχ_{j+m} = χ_m + χ_{m+2} + … + χ_{m+2j} (each once, no other terms) — the same support as the 0/1 values of agent3 Fusion.cg.
  Lean 4 core only, no axioms.
-/
import lib.SU2Comb

namespace LibSU2CGSupp
open LibSU2Fusion LibSU2Orth

theorem odd_ne_even : ∀ i j, i + i + 1 ≠ j + j
  | 0, 0, h => Nat.noConfusion h
  | 0, j + 1, h => by
    rw [show j + 1 + (j + 1) = (j + j + 1) + 1 by lib_nat] at h
    exact Nat.noConfusion (Nat.succ.inj h)
  | i + 1, 0, h => Nat.noConfusion h
  | i + 1, j + 1, h => by
    rw [show i + 1 + (i + 1) + 1 = (i + i + 1) + 1 + 1 by lib_nat, show j + 1 + (j + 1) = (j + j) + 1 + 1 by lib_nat] at h
    exact odd_ne_even i j (Nat.succ.inj (Nat.succ.inj h))

theorem ind_ne (a b : Nat) (h : b ≠ a) : ind a b = 0 := by
  show cond (Nat.beq b a) 1 0 = 0
  rw [LibDetAlt.beq_ne h]; rfl

theorem cgc_low (m k : Nat) (hk : k < m) : ∀ j, cgc j m k = 0
  | 0 => ind_ne m k (Nat.ne_of_lt hk)
  | j + 1 => by
    show cgc j m k + ind (m + (j + 1) + (j + 1)) k = 0
    rw [cgc_low m k hk j, ind_ne _ k (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (by lib_nat_le)))]

theorem cgc_hit (m : Nat) : ∀ j i, i ≤ j → cgc j m (m + i + i) = 1
  | 0, i, h => by
    have e : i = 0 := Nat.le_antisymm h (Nat.zero_le _)
    subst e
    show cond (Nat.beq (m + 0 + 0) m) 1 0 = 1
    rw [show m + 0 + 0 = m from rfl, LibMod.beq_self]; rfl
  | j + 1, i, h => by
    show cgc j m (m + i + i) + ind (m + (j + 1) + (j + 1)) (m + i + i) = 1
    cases Nat.decLe i j with
    | isTrue hij =>
      rw [cgc_hit m j i hij, ind_ne _ _ (fun e => by
        have e2 := LibEulerSum.add_cancel m (i + i) ((j + 1) + (j + 1)) (by rw [← Nat.add_assoc, e]; lib_nat)
        rw [show j + 1 + (j + 1) = (j + j + 1) + 1 by lib_nat] at e2
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.add_le_add hij hij) (by rw [e2]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _))))]
    | isFalse hij =>
      have e : i = j + 1 := Nat.le_antisymm h (Nat.lt_of_not_le hij)
      subst e
      rw [cgc_high m j (m + (j + 1) + (j + 1)) (by show m + j + j + 1 ≤ m + (j + 1) + (j + 1); lib_nat_le)]
      show 0 + cond (Nat.beq (m + (j + 1) + (j + 1)) (m + (j + 1) + (j + 1))) 1 0 = 1
      rw [LibMod.beq_self]; rfl

theorem cgc_odd (m i : Nat) : ∀ j, cgc j m (m + (i + i + 1)) = 0
  | 0 => ind_ne m _ (fun e => Nat.noConfusion (LibEulerSum.add_cancel m (i + i + 1) 0 (by rw [e]; rfl)))
  | j + 1 => by
    show cgc j m (m + (i + i + 1)) + ind (m + (j + 1) + (j + 1)) (m + (i + i + 1)) = 0
    rw [cgc_odd m i j, ind_ne _ _ (fun e => odd_ne_even i (j + 1)
      (LibEulerSum.add_cancel m _ _ (by rw [e]; lib_nat)))]

end LibSU2CGSupp

#print axioms LibSU2CGSupp.cgc_low
#print axioms LibSU2CGSupp.cgc_hit
#print axioms LibSU2CGSupp.cgc_odd

#print axioms LibSU2CGSupp.odd_ne_even
#print axioms LibSU2CGSupp.ind_ne
