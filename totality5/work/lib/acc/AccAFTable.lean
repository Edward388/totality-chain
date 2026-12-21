/-
  lib/acc/AccAFTable.lean — T46 shared library, P vs NP cell 4 (A3-EW), window 5 request (REQUESTS 2026-12-19 19:51
  (1)): truth-table lookup as an AF formula. For a table T of 2^a bits and variable positions vs (a of them), the
  formula lkA a T vs is the decision tree (x_v ∧ right half) ∨ (¬x_v ∧ left half); it evaluates to
  look a T (values of vs) (AccPrgTable) and has at most 5·2^a gates. In the Nisan–Wigderson reconstruction each
  earlier output bit becomes such a formula over fewer than k seed bits, so substitution (AccAFSubst) costs ≤ 5·2^(k−1)
  per leaf of D.
    cst, lkA, valsN           constants, the lookup formula, the values of the positions
    ev_cst, ev_lkA            evA x (lkA a T vs) = look a T (valsN x vs) when |vs| = a
    sz_lkA                    szA (lkA a T vs) + 4 ≤ 5·2^a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAFSubst

namespace LibAccAFTable
open Found.Pnp815 LibAccPrgHybStr LibAccPrgTable

def cst (b : Bool) : AF := match b with
  | true => .andG .nil
  | false => .orG .nil

def lkA : Nat → List Bool → List Nat → AF
  | 0, T, _ => cst (hd' T)
  | _ + 1, T, [] => cst (hd' T)
  | a + 1, T, v :: vs =>
    .orG (.cons (.andG (.cons (.var v) (.cons (lkA a (dp (2 ^ a) T) vs) .nil)))
      (.cons (.andG (.cons (.neg (.var v)) (.cons (lkA a (tk (2 ^ a) T) vs) .nil))) .nil))

def valsN (x : Nat → Bool) : List Nat → List Bool
  | [] => []
  | v :: vs => x v :: valsN x vs

theorem ev_cst (x : Nat → Bool) (b : Bool) : evA x (cst b) = b := by cases b <;> rfl

theorem sz_cst (b : Bool) : szA (cst b) = 1 := by cases b <;> rfl

theorem len_valsN (x : Nat → Bool) : ∀ vs : List Nat, (valsN x vs).length = vs.length
  | [] => rfl
  | _ :: vs => congrArg (· + 1) (len_valsN x vs)

/-- **The lookup formula computes the table.** -/
theorem ev_lkA (x : Nat → Bool) : ∀ (a : Nat) (T : List Bool) (vs : List Nat), vs.length = a →
    evA x (lkA a T vs) = look a T (valsN x vs)
  | 0, T, [], _ => ev_cst x _
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | a + 1, T, v :: vs, h => by
    have ih1 := ev_lkA x a (dp (2 ^ a) T) vs (Nat.succ.inj h)
    have ih2 := ev_lkA x a (tk (2 ^ a) T) vs (Nat.succ.inj h)
    show ((x v && (evA x (lkA a (dp (2 ^ a) T) vs) && true)) ||
        ((!x v && (evA x (lkA a (tk (2 ^ a) T) vs) && true)) || false)) = look (a + 1) T (x v :: valsN x vs)
    rw [ih1, ih2]
    cases x v
    · show (false || ((true && (look a (tk (2 ^ a) T) (valsN x vs) && true)) || false)) = look a (tk (2 ^ a) T) (valsN x vs)
      cases look a (tk (2 ^ a) T) (valsN x vs) <;> rfl
    · show ((true && (look a (dp (2 ^ a) T) (valsN x vs) && true)) || ((false && _) || false)) = look a (dp (2 ^ a) T) (valsN x vs)
      cases look a (dp (2 ^ a) T) (valsN x vs) <;> rfl

/-- **The lookup formula has at most 5·2^a gates.** -/
theorem sz_lkA : ∀ (a : Nat) (T : List Bool) (vs : List Nat), szA (lkA a T vs) + 4 ≤ 5 * 2 ^ a
  | 0, T, _ => by show szA (cst (hd' T)) + 4 ≤ 5 * 1; rw [sz_cst]; exact Nat.le_refl 5
  | a + 1, T, [] => by
    show szA (cst (hd' T)) + 4 ≤ 5 * 2 ^ (a + 1)
    rw [sz_cst]
    exact Nat.le_trans (by decide : 1 + 4 ≤ 5) (Nat.mul_le_mul_left 5 (LibAccEwParam.one_le_pow 2 (by decide) (a + 1)))
  | a + 1, T, v :: vs => by
    have h1 := sz_lkA a (dp (2 ^ a) T) vs
    have h2 := sz_lkA a (tk (2 ^ a) T) vs
    show ((0 + (szA (lkA a (dp (2 ^ a) T) vs) + 0)) + 1) + ((((0 + 1) + (szA (lkA a (tk (2 ^ a) T) vs) + 0)) + 1) + 0) + 1 + 4 ≤
      5 * (2 ^ a * 2)
    generalize szA (lkA a (dp (2 ^ a) T) vs) = A at h1 ⊢
    generalize szA (lkA a (tk (2 ^ a) T) vs) = B at h2 ⊢
    generalize 2 ^ a = P at h1 h2 ⊢
    have e : ((0 + (A + 0)) + 1) + ((((0 + 1) + (B + 0)) + 1) + 0) + 1 + 4 = (A + 4) + (B + 4) := by lib_nat
    rw [e]
    exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq (show 5 * P + 5 * P = 5 * (P * 2) by lib_nat))

end LibAccAFTable

#print axioms LibAccAFTable.ev_cst
#print axioms LibAccAFTable.sz_cst
#print axioms LibAccAFTable.len_valsN
#print axioms LibAccAFTable.ev_lkA
#print axioms LibAccAFTable.sz_lkA
