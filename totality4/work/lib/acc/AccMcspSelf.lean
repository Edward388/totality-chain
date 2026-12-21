/-
  lib/acc/AccMcspSelf.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md): the search-to-decision reduction for
  MCSP by bitwise binary search over the formula enumeration. The decision queries are prefix questions
  "some formula among the first i of formsB n s agrees with T"; K queries (|formsB n s| ≤ 2^K) find a formula when
  mcspB n s T holds. Every query carries the whole truth table, so this reduction is not local (the gap MMW Theorem 1.1
  closes with short Sigma3 queries).
    bitS, bitS_spec       bitwise search: Q v = false, Q (v + 2^k) = true ⇒ the result r has Q r = false, Q (r + 1) = true
    bitQ, len_bitQ        the queried points, K of them
    takeL, nthO, take_all, pre_step, search_pre
                          prefix questions find an element passing p
    preQ, mcsp_self       search-MCSP from K prefix-decision queries
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMcspSearch

namespace LibAccMcspSelf
open LibAccMcsp LibAccMcspSearch

section Bits
variable (Q : Nat → Bool)

/-- bitwise search from the top bit k − 1 down. -/
def bitS : Nat → Nat → Nat
  | 0, v => v
  | k + 1, v => match Q (v + 2 ^ k) with
    | true => bitS k v
    | false => bitS k (v + 2 ^ k)

/-- the queried points. -/
def bitQ : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => (v + 2 ^ k) :: match Q (v + 2 ^ k) with
    | true => bitQ k v
    | false => bitQ k (v + 2 ^ k)

theorem len_bitQ : ∀ k v, (bitQ Q k v).length = k
  | 0, _ => rfl
  | k + 1, v => by
    show (match Q (v + 2 ^ k) with | true => bitQ Q k v | false => bitQ Q k (v + 2 ^ k)).length + 1 = k + 1
    cases Q (v + 2 ^ k) with
    | true => rw [len_bitQ k v]
    | false => rw [len_bitQ k (v + 2 ^ k)]

theorem bitS_spec : ∀ k v, Q v = false → Q (v + 2 ^ k) = true → Q (bitS Q k v) = false ∧ Q (bitS Q k v + 1) = true
  | 0, _, h0, h1 => ⟨h0, h1⟩
  | k + 1, v, h0, h1 => by
    have e : v + 2 ^ (k + 1) = (v + 2 ^ k) + 2 ^ k := by
      show v + 2 ^ k * 2 = (v + 2 ^ k) + 2 ^ k
      generalize 2 ^ k = P; lib_nat
    show Q (match Q (v + 2 ^ k) with | true => bitS Q k v | false => bitS Q k (v + 2 ^ k)) = false ∧
      Q ((match Q (v + 2 ^ k) with | true => bitS Q k v | false => bitS Q k (v + 2 ^ k)) + 1) = true
    cases hm : Q (v + 2 ^ k) with
    | true => exact bitS_spec k v h0 hm
    | false => rw [e] at h1; exact bitS_spec k (v + 2 ^ k) hm h1

end Bits

section Pre
variable {A : Type}

def takeL : Nat → List A → List A
  | 0, _ => []
  | _ + 1, [] => []
  | i + 1, a :: l => a :: takeL i l

def nthO : Nat → List A → Option A
  | _, [] => none
  | 0, a :: _ => some a
  | i + 1, _ :: l => nthO i l

theorem take_all : ∀ (i : Nat) (l : List A), l.length ≤ i → takeL i l = l
  | _, [], _ => by cases ‹Nat› <;> rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, a :: l, h => congrArg (a :: ·) (take_all i l (Nat.le_of_succ_le_succ h))

theorem pre_step (p : A → Bool) : ∀ (v : Nat) (l : List A), anyL p (takeL (v + 1) l) = true →
    anyL p (takeL v l) = false → ∃ a, nthO v l = some a ∧ p a = true
  | _, [], h, _ => Bool.noConfusion h
  | 0, a :: _, h, _ => by
    have h' : (p a || false) = true := h
    cases hp : p a with
    | true => exact ⟨a, rfl, hp⟩
    | false => rw [hp] at h'; exact Bool.noConfusion h'
  | v + 1, a :: l, h1, h0 => by
    have h1' : (p a || anyL p (takeL (v + 1) l)) = true := h1
    have h0' : (p a || anyL p (takeL v l)) = false := h0
    cases hp : p a with
    | true => rw [hp] at h0'; exact Bool.noConfusion h0'
    | false =>
      rw [hp] at h1' h0'
      exact pre_step p v l h1' h0'

/-- the prefix question. -/
def preQ (p : A → Bool) (l : List A) (i : Nat) : Bool := anyL p (takeL i l)

theorem search_pre (p : A → Bool) (l : List A) (K : Nat) (hK : l.length ≤ 2 ^ K) (hany : anyL p l = true) :
    ∃ a, nthO (bitS (preQ p l) K 0) l = some a ∧ p a = true := by
  have h0 : preQ p l 0 = false := rfl
  have h1 : preQ p l (0 + 2 ^ K) = true := by
    show anyL p (takeL (0 + 2 ^ K) l) = true
    rw [take_all _ l (Nat.le_trans hK (Nat.le_of_eq (Nat.zero_add _).symm))]; exact hany
  have hs := bitS_spec (preQ p l) K 0 h0 h1
  exact pre_step p _ l hs.2 hs.1

end Pre

/-- **Search-MCSP from K prefix-decision queries.** -/
theorem mcsp_self (n s K : Nat) (T : List Bool → Bool) (hK : (formsB n s).length ≤ 2 ^ K) (h : mcspB n s T = true) :
    ∃ f, nthO (bitS (preQ (agreeB n T) (formsB n s)) K 0) (formsB n s) = some f ∧
      ∀ a, Mem a (bitsL n) → evB a f = T a :=
  match search_pre (agreeB n T) (formsB n s) K hK h with
  | ⟨f, hf, ha⟩ => ⟨f, hf, fun a hm => eqB_iff _ _ (all_true _ _ ha a hm)⟩

end LibAccMcspSelf

#print axioms LibAccMcspSelf.len_bitQ
#print axioms LibAccMcspSelf.bitS_spec
#print axioms LibAccMcspSelf.take_all
#print axioms LibAccMcspSelf.pre_step
#print axioms LibAccMcspSelf.search_pre
#print axioms LibAccMcspSelf.mcsp_self
