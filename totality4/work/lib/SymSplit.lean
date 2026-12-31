/-
  lib/SymSplit.lean — T46 shared library, cycle 728 (G618, G619): lexicographic indicator and splitting of symmetric double sums.

    lexI       b, b' < M ⇒ [aM + b < a'M + b'] = [a < a'] + [a = a'][b < b']   (ring-valued indicator functions)
    tri_ind    [a < a'] + [a' < a] + [a = a'] = 1
    sym_split  g(a,a') = g(a',a) ⇒ Σ_{a,a'} g = Σ_a g(a,a) + 2 Σ_{a,a'} [a < a'] g(a,a')
  Lean 4 core only, no axioms.
-/
import lib.CircPow

namespace LibSymSplit
open DetChain LibRing LibSum LibLegSum

variable {R : Type} (K : CRing R)

abbrev Ilt (a b : Nat) : R := indK (toSemi K) (decide (a < b))
abbrev Ieq (a b : Nat) : R := indK (toSemi K) (decide (a = b))

theorem lt_lex (M a b a' b' : Nat) (hb : b < M) (hb' : b' < M) :
    (a * M + b < a' * M + b') → (a < a' ∨ (a = a' ∧ b < b')) := by
  intro h
  cases Nat.lt_or_ge a a' with
  | inl h1 => exact Or.inl h1
  | inr h1 =>
    cases Nat.decEq a a' with
    | isTrue e =>
      subst e
      exact Or.inr ⟨rfl, Nat.lt_of_add_lt_add_left h⟩
    | isFalse e =>
      exfalso
      have h2 : a' + 1 ≤ a := Nat.lt_of_le_of_ne h1 (fun e' => e e'.symm)
      apply Nat.not_lt_of_le _ h
      calc a' * M + b' ≤ a' * M + M := Nat.add_le_add_left (Nat.le_of_lt hb') _
        _ = (a' + 1) * M := (Nat.succ_mul a' M).symm
        _ ≤ a * M := Nat.mul_le_mul h2 (Nat.le_refl M)
        _ ≤ a * M + b := Nat.le_add_right _ _

theorem lex_lt (M a b a' b' : Nat) (hb : b < M) : (a < a' ∨ (a = a' ∧ b < b')) → a * M + b < a' * M + b' := by
  intro h
  rcases h with h | ⟨rfl, h⟩
  · calc a * M + b < a * M + M := Nat.add_lt_add_left hb _
      _ = (a + 1) * M := (Nat.succ_mul a M).symm
      _ ≤ a' * M := Nat.mul_le_mul h (Nat.le_refl M)
      _ ≤ a' * M + b' := Nat.le_add_right _ _
  · exact Nat.add_lt_add_left h _

/-- **Lexicographic indicator.** -/
theorem lexI (M a b a' b' : Nat) (hb : b < M) (hb' : b' < M) :
    Ilt K (a * M + b) (a' * M + b') = K.add (Ilt K a a') (K.mul (Ieq K a a') (Ilt K b b')) := by
  cases Nat.lt_or_ge a a' with
  | inl h =>
    have hne : a ≠ a' := Nat.ne_of_lt h
    show indK (toSemi K) (decide _) = K.add (indK (toSemi K) (decide _)) (K.mul (indK (toSemi K) (decide _)) (indK (toSemi K) (decide _)))
    rw [decide_eq_true (lex_lt M a b a' b' hb (Or.inl h)), decide_eq_true h, decide_eq_false hne]
    show K.one = K.add K.one (K.mul K.zero _); generalize indK (toSemi K) (decide (b < b')) = x; lib_ring
  | inr h =>
    cases Nat.decEq a a' with
    | isTrue e =>
      subst e
      show indK (toSemi K) (decide _) = K.add (indK (toSemi K) (decide _)) (K.mul (indK (toSemi K) (decide _)) (indK (toSemi K) (decide _)))
      rw [decide_eq_false (Nat.lt_irrefl a), decide_eq_true rfl]
      cases Nat.lt_or_ge b b' with
      | inl hb2 =>
        rw [decide_eq_true (lex_lt M a b a b' hb (Or.inr ⟨rfl, hb2⟩)), decide_eq_true hb2]
        show K.one = K.add K.zero (K.mul K.one K.one); lib_ring
      | inr hb2 =>
        rw [decide_eq_false (fun hl => by
            rcases lt_lex M a b a b' hb hb' hl with h3 | ⟨_, h3⟩
            · exact Nat.lt_irrefl a h3
            · exact Nat.not_lt_of_le hb2 h3),
          decide_eq_false (Nat.not_lt_of_le hb2)]
        show K.zero = K.add K.zero (K.mul K.one K.zero); lib_ring
    | isFalse e =>
      have h' : a' < a := Nat.lt_of_le_of_ne h (fun e' => e e'.symm)
      show indK (toSemi K) (decide _) = K.add (indK (toSemi K) (decide _)) (K.mul (indK (toSemi K) (decide _)) (indK (toSemi K) (decide _)))
      rw [decide_eq_false (fun hl => by
          rcases lt_lex M a b a' b' hb hb' hl with h3 | ⟨h3, _⟩
          · exact Nat.lt_irrefl a (Nat.lt_trans h3 h')
          · exact e h3),
        decide_eq_false (Nat.not_lt_of_le h), decide_eq_false e]
      show K.zero = K.add K.zero (K.mul K.zero _); generalize indK (toSemi K) (decide (b < b')) = x; lib_ring

theorem tri_ind (a b : Nat) : K.add (K.add (Ilt K a b) (Ilt K b a)) (Ieq K a b) = K.one := by
  show K.add (K.add (indK (toSemi K) (decide _)) (indK (toSemi K) (decide _))) (indK (toSemi K) (decide _)) = K.one
  cases Nat.lt_or_ge a b with
  | inl h =>
    rw [decide_eq_true h, decide_eq_false (Nat.not_lt_of_le (Nat.le_of_lt h)), decide_eq_false (Nat.ne_of_lt h)]
    show K.add (K.add K.one K.zero) K.zero = K.one; lib_ring
  | inr h =>
    cases Nat.decEq a b with
    | isTrue e => subst e; rw [decide_eq_false (Nat.lt_irrefl a), decide_eq_true rfl]; show K.add (K.add K.zero K.zero) K.one = K.one; lib_ring
    | isFalse e =>
      have h' : b < a := Nat.lt_of_le_of_ne h (fun e' => e e'.symm)
      rw [decide_eq_false (Nat.not_lt_of_le h), decide_eq_true h', decide_eq_false e]
      show K.add (K.add K.zero K.one) K.zero = K.one; lib_ring

theorem diag_pick (g : Nat → Nat → R) (n a : Nat) (ha : a < n) :
    sum (toSemi K) (fun a' => K.mul (Ieq K a a') (g a a')) (rng n) = g a a := by
  rw [sum_ext (toSemi K) _ (fun a' => K.mul (indK (toSemi K) (decide (a' = a))) (g a a')) (fun a' => by
    cases Nat.decEq a a' with
    | isTrue e => subst e; rfl
    | isFalse e => show K.mul (indK (toSemi K) (decide (a = a'))) _ = _; rw [decide_eq_false e, decide_eq_false (fun h => e h.symm)]) _]
  exact LibCircPow.sum_pick K (fun a' => g a a') a n ha

/-- **Splitting of symmetric double sums.** -/
theorem sym_split (n : Nat) (g : Nat → Nat → R) (hg : ∀ a b, g a b = g b a) :
    sum (toSemi K) (fun a => sum (toSemi K) (fun b => g a b) (rng n)) (rng n)
      = K.add (sum (toSemi K) (fun a => g a a) (rng n))
          (K.add (sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (Ilt K a b) (g a b)) (rng n)) (rng n))
                 (sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (Ilt K a b) (g a b)) (rng n)) (rng n))) := by
  -- g = [a<b]g + [b<a]g + [a=b]g
  have pt : ∀ a b, g a b = K.add (K.add (K.mul (Ilt K a b) (g a b)) (K.mul (Ilt K b a) (g b a))) (K.mul (Ieq K a b) (g a b)) := by
    intro a b
    have t := tri_ind K a b
    rw [hg b a]
    calc g a b = K.mul (K.add (K.add (Ilt K a b) (Ilt K b a)) (Ieq K a b)) (g a b) := by rw [t]; lib_ring
      _ = _ := by generalize Ilt K a b = x; generalize Ilt K b a = y; generalize Ieq K a b = z; generalize g a b = w; lib_ring
  have S : ∀ (F G H : Nat → Nat → R), sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.add (K.add (F a b) (G a b)) (H a b)) (rng n)) (rng n)
      = K.add (K.add (sum (toSemi K) (fun a => sum (toSemi K) (fun b => F a b) (rng n)) (rng n)) (sum (toSemi K) (fun a => sum (toSemi K) (fun b => G a b) (rng n)) (rng n)))
          (sum (toSemi K) (fun a => sum (toSemi K) (fun b => H a b) (rng n)) (rng n)) := by
    intro F G H
    have add2 : ∀ (f g : Nat → R) (l : List Nat), sum (toSemi K) (fun x => K.add (f x) (g x)) l = K.add (sum (toSemi K) f l) (sum (toSemi K) g l) :=
      fun f g l => LibSum.sum_add (toSemi K) f g l
    rw [sum_ext (toSemi K) _ (fun a => K.add (K.add (sum (toSemi K) (fun b => F a b) (rng n)) (sum (toSemi K) (fun b => G a b) (rng n))) (sum (toSemi K) (fun b => H a b) (rng n)))
      (fun a => by rw [add2, add2]) _, add2, add2]
  rw [sum_ext (toSemi K) _ _ (fun a => sum_ext (toSemi K) _ _ (fun b => pt a b) _) _, S]
  -- the double sum of [b<a] g(b,a) = the previous one (swap summation order)
  have sw : sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (Ilt K b a) (g b a)) (rng n)) (rng n)
      = sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (Ilt K a b) (g a b)) (rng n)) (rng n) :=
    sum_swap (toSemi K) _ _ _
  have dg : sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (Ieq K a b) (g a b)) (rng n)) (rng n) = sum (toSemi K) (fun a => g a a) (rng n) :=
    sum_ext_mem (toSemi K) _ _ _ (fun a ha => diag_pick K g n a (LibBinom.mem_rng ha))
  rw [sw, dg]
  generalize sum (toSemi K) (fun a => g a a) (rng n) = d
  generalize sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (Ilt K a b) (g a b)) (rng n)) (rng n) = s1
  lib_ring

end LibSymSplit

#print axioms LibSymSplit.lexI
#print axioms LibSymSplit.sym_split

#print axioms LibSymSplit.lt_lex
#print axioms LibSymSplit.lex_lt
#print axioms LibSymSplit.tri_ind
#print axioms LibSymSplit.diag_pick
