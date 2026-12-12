/-
  lang/ChooseFac — T53, cycle 828 (Stickelberger converse, step 1): **binomials and factorials, and p ∤ C(b, i) for b < p**:
    fac          n!
    cf           C(k + l, k) · (k! · l!) = (k + l)!
    fac_ndv      p ∤ m! for m < p                         (FTAChain.euclid_core, dv_le)
    C_ndv        p ∤ C(k + l, k) for k + l < p
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.HasseCM
import lib.Semi

namespace ChooseFac

open FTAChain Frobenius

def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

theorem cf : ∀ n k l : Nat, k + l = n → C (k + l) k * (fac k * fac l) = fac (k + l)
  | _, 0, l, _ => by
    rw [Nat.zero_add, C_zero_right]
    show 1 * (1 * fac l) = fac l
    lib_nat
  | _, k + 1, 0, _ => by
    rw [Nat.add_zero, C_self]
    show 1 * (fac (k + 1) * 1) = fac (k + 1)
    lib_nat
  | 0, k + 1, l + 1, h => by
    have h' : k + 1 + (l + 1) = (k + l + 1) + 1 := by lib_nat
    rw [h'] at h
    exact Nat.noConfusion h
  | n + 1, k + 1, l + 1, h => by
    have hn : k + l + 1 = n := Nat.succ.inj ((show k + l + 1 + 1 = k + 1 + (l + 1) by lib_nat).trans h)
    have i1 : C (k + l + 1) k * (fac k * ((l + 1) * fac l)) = fac (k + l + 1) := by
      have e := cf n k (l + 1) ((show k + (l + 1) = k + l + 1 by lib_nat).trans hn)
      rw [show k + (l + 1) = k + l + 1 by lib_nat] at e
      exact e
    have i2 : C (k + l + 1) (k + 1) * ((k + 1) * fac k * fac l) = fac (k + l + 1) := by
      have e := cf n (k + 1) l ((show k + 1 + l = k + l + 1 by lib_nat).trans hn)
      rw [show k + 1 + l = k + l + 1 by lib_nat] at e
      exact e
    rw [show k + 1 + (l + 1) = (k + l + 1) + 1 by lib_nat]
    show (C (k + l + 1) k + C (k + l + 1) (k + 1)) * ((k + 1) * fac k * ((l + 1) * fac l)) = (k + l + 1 + 1) * fac (k + l + 1)
    calc (C (k + l + 1) k + C (k + l + 1) (k + 1)) * ((k + 1) * fac k * ((l + 1) * fac l))
        = (k + 1) * (C (k + l + 1) k * (fac k * ((l + 1) * fac l))) +
          (l + 1) * (C (k + l + 1) (k + 1) * ((k + 1) * fac k * fac l)) := by lib_nat
      _ = (k + 1) * fac (k + l + 1) + (l + 1) * fac (k + l + 1) := by rw [i1, i2]
      _ = (k + l + 1 + 1) * fac (k + l + 1) := by lib_nat

theorem not_dv_small (j m : Nat) (hm : m + 1 ≤ j + 1) (h : Dv (j + 1 + 1) (m + 1)) : False := by
  obtain ⟨t, ht⟩ := dv_le (j + 1 + 1) m h
  have h2 : j + 1 + 1 ≤ j + 1 := Nat.le_trans (Nat.le_trans (Nat.le_add_right (j + 1 + 1) t) (Nat.le_of_eq ht)) hm
  exact Nat.not_succ_le_self (j + 1) h2

/-- **p ∤ m! for m < p** (p = j + 2 prime). -/
theorem fac_ndv (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) :
    ∀ m : Nat, m ≤ j + 1 → Dv (j + 1 + 1) (fac m) → False
  | 0, _, h => not_dv_small j 0 (Nat.succ_le_succ (Nat.zero_le j)) h
  | m + 1, hm, h =>
    match euclid_core j m (fac m) hpr h with
    | Or.inl h1 => not_dv_small j m hm h1
    | Or.inr h2 => fac_ndv j hpr m (Nat.le_trans (Nat.le_succ m) hm) h2

/-- **p ∤ C(k + l, k) for k + l < p.** -/
theorem C_ndv (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (k l : Nat) (hkl : k + l ≤ j + 1)
    (h : Dv (j + 1 + 1) (C (k + l) k)) : False := by
  obtain ⟨q, hq⟩ := h
  apply fac_ndv j hpr (k + l) hkl
  refine ⟨q * (fac k * fac l), ?_⟩
  rw [← cf (k + l) k l rfl, hq]
  lib_nat

end ChooseFac

#print axioms ChooseFac.cf
#print axioms ChooseFac.not_dv_small
#print axioms ChooseFac.fac_ndv
#print axioms ChooseFac.C_ndv
