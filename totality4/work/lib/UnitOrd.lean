/-
  lib/UnitOrd.lean — T46 shared library, cycle 672 (G507, G509): order bound for units of a finite ring, Pépin form.

    search      ∀ n, (∃ d, 0 < d ≤ n, x^d = 1) ∨ (∀ d, 0 < d → d ≤ n → x^d ≠ 1)   (DecidableEq, no classical logic)
    unit_ord    xy = 1, element list m (containing every element) ⇒ ∃ d, 0 < d ≤ |m|, x^d = 1   (pigeonhole)
    pepin       1 + 1 ≠ 0, x^{2^m} = −1 ⇒ x^{2^{m+1}} = 1, and if x^N = 1 (N > 0) then 2^{m+1} ≤ N
  Lean 4 core only, no axioms.
-/
import lib.Pow2Ord
import lib.GaussTwo
import lib.GaussTwo2
import lib.Distinct

namespace LibUnitOrd
open DetChain LibRing LibLucasDbl

variable {R : Type} (K : CRing R)

theorem search [DecidableEq R] (x : R) : ∀ n, (∃ d, 0 < d ∧ d ≤ n ∧ pw K x d = K.one) ∨ (∀ d, 0 < d → d ≤ n → pw K x d ≠ K.one)
  | 0 => Or.inr (fun d hd h0 _ => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hd h0))
  | n + 1 => by
    rcases search x n with ⟨d, h1, h2, h3⟩ | hno
    · exact Or.inl ⟨d, h1, Nat.le_succ_of_le h2, h3⟩
    · cases decEq (pw K x (n + 1)) K.one with
      | isTrue e => exact Or.inl ⟨n + 1, Nat.succ_pos n, Nat.le_refl _, e⟩
      | isFalse e =>
        refine Or.inr (fun d hd hdn => ?_)
        cases Nat.lt_or_ge d (n + 1) with
        | inl hl => exact hno d hd (Nat.le_of_lt_succ hl)
        | inr hg => rw [Nat.le_antisymm hdn hg]; exact e

theorem pw_unit (x y : R) (hxy : K.mul x y = K.one) (i : Nat) : K.mul (pw K x i) (pw K y i) = K.one := by
  rw [← mul_pw', hxy, LibFermat.pw_one]

/-- **Order bound for units (pigeonhole).** -/
theorem unit_ord [DecidableEq R] (x y : R) (hxy : K.mul x y = K.one) (m : List R) (hm : ∀ r, r ∈ m) :
    ∃ d, 0 < d ∧ d ≤ m.length ∧ pw K x d = K.one := by
  rcases search K x m.length with h | hno
  · exact h
  · exfalso
    have hinj : ∀ i j, i ∈ LibSum.rng (m.length + 1) → j ∈ LibSum.rng (m.length + 1) → pw K x i = pw K x j → i = j := by
      have key : ∀ i j, j < m.length + 1 → i < j → pw K x i = pw K x j → False := by
        intro i j hj hij he
        obtain ⟨c, hc⟩ := LibNatSub.le_ex (Nat.le_of_lt hij)
        subst hc
        have cpos : 0 < c := by
          cases c with
          | zero => exact absurd hij (Nat.lt_irrefl i)
          | succ c => exact Nat.succ_pos c
        have cle : c ≤ m.length := Nat.le_trans (Nat.le_add_left c i) (Nat.le_of_lt_succ hj)
        apply hno c cpos cle
        have e2 : K.mul (K.mul (pw K x i) (pw K y i)) (pw K x c) = K.mul (pw K x i) (pw K y i) := by
          have : K.mul (K.mul (pw K x i) (pw K y i)) (pw K x c) = K.mul (pw K y i) (K.mul (pw K x i) (pw K x c)) := by
            generalize pw K x i = a; generalize pw K y i = b; generalize pw K x c = d; lib_ring
          rw [this, ← pw_add' K, ← he]; generalize pw K x i = a; generalize pw K y i = b; lib_ring
        rw [pw_unit K x y hxy] at e2
        rw [← e2]; generalize pw K x c = d; lib_ring
      intro i j hi hj he
      cases Nat.lt_or_ge i j with
      | inl h => exact (key i j (LibBinom.mem_rng hj) h he).elim
      | inr h =>
        cases Nat.lt_or_ge j i with
        | inl h' => exact (key j i (LibBinom.mem_rng hi) h' he.symm).elim
        | inr h' => exact Nat.le_antisymm h' h
    have hp := LibDist.pigeon (fun i => pw K x i) (LibSum.rng (m.length + 1)) m (LibGaussTwo.dist_rng _) hinj (fun i _ => hm _)
    rw [LibGaussTwo2.len_rng'] at hp
    exact Nat.not_succ_le_self _ hp

/-- **Pépin form:** x^{2^m} = −1 ⇒ x^{2^{m+1}} = 1 and no smaller positive exponent works. -/
theorem pepin (h2 : K.add K.one K.one ≠ K.zero) (x : R) (m : Nat) (hx : pw K x (2 ^ m) = K.neg K.one) :
    pw K x (2 ^ (m + 1)) = K.one ∧ ∀ N, 0 < N → pw K x N = K.one → 2 ^ (m + 1) ≤ N := by
  refine ⟨?_, fun N hN h1 => ?_⟩
  · rw [Nat.pow_succ, Nat.mul_two, pw_add' K, hx]; lib_ring
  · obtain ⟨c, hc⟩ := LibPow2Ord.ord2 K h2 m x N hx h1
    subst hc
    cases c with
    | zero => exact absurd hN (Nat.lt_irrefl 0)
    | succ c => show 2 ^ (m + 1) ≤ 2 ^ (m + 1) * c + 2 ^ (m + 1); exact Nat.le_add_left _ _

end LibUnitOrd

#print axioms LibUnitOrd.search
#print axioms LibUnitOrd.unit_ord
#print axioms LibUnitOrd.pepin

#print axioms LibUnitOrd.pw_unit
