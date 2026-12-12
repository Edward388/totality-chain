/-
  hodge/PairPeel.lean — T41 cycle 1367 (goal G807 — done): peeling a complementary pair off a balanced character,
  every m. If c is balanced of degree m, contains x with 0 < x < m and (after removing x) contains m − x, then
    pair_peel   c with x and m − x removed is balanced,
  since ⟨tx⟩ + ⟨t(m − x)⟩ = m for every unit t (PairsSplit.pair_mod). So a balanced character that contains a
  complementary pair splits as {x, m − x} ⊔ (balanced rest) — the reduction step behind every pair decomposition.
    all_filter_imp   an implication between two predicates, valid on the filtered elements, lifts to List.all

  Lean 4 core plus hodge/PairsSplit.
-/
import hodge.PairsSplit

namespace PairPeel
open Indecomp PairsSplit

theorem all_filter_imp (pr P Q : Nat → Bool) (h : ∀ t, pr t = true → P t = true → Q t = true) :
    ∀ l : List Nat, (l.filter pr).all P = true → (l.filter pr).all Q = true
  | [], _ => rfl
  | x :: l, hl => by
    cases hx : pr x with
    | false =>
      have e : (x :: l).filter pr = l.filter pr := by show (match pr x with | true => x :: l.filter pr | false => l.filter pr) = _; rw [hx]
      rw [e] at hl ⊢
      exact all_filter_imp pr P Q h l hl
    | true =>
      have e : (x :: l).filter pr = x :: l.filter pr := by show (match pr x with | true => x :: l.filter pr | false => l.filter pr) = _; rw [hx]
      rw [e] at hl ⊢
      have hl' : (P x && (l.filter pr).all P) = true := hl
      show (Q x && (l.filter pr).all Q) = true
      rw [h x hx (andL hl'), all_filter_imp pr P Q h l (andR hl')]
      rfl

theorem pair_peel (m' x : Nat) (c : List Nat) (hb : bal (m' + 1) c = true) (hx0 : 0 < x) (hxm : x < m' + 1)
    (h1 : c.contains x = true) (h2 : (c.erase x).contains (m' + 1 - x) = true) :
    bal (m' + 1) ((c.erase x).erase (m' + 1 - x)) = true := by
  have hb' : ((List.range (m' + 1)).filter (fun t => Nat.beq (Nat.gcd t (m' + 1)) 1)).all
      (fun t => Nat.beq (tsum (m' + 1) t c + tsum (m' + 1) t c) (c.length * (m' + 1))) = true := hb
  show ((List.range (m' + 1)).filter (fun t => Nat.beq (Nat.gcd t (m' + 1)) 1)).all
    (fun t => Nat.beq (tsum (m' + 1) t ((c.erase x).erase (m' + 1 - x)) + tsum (m' + 1) t ((c.erase x).erase (m' + 1 - x)))
      (((c.erase x).erase (m' + 1 - x)).length * (m' + 1))) = true
  refine all_filter_imp _ _ _ ?_ _ hb'
  intro t ht hP
  have hg : Nat.gcd t (m' + 1) = 1 := Nat.eq_of_beq_eq_true ht
  have hc : tsum (m' + 1) t c + tsum (m' + 1) t c = c.length * (m' + 1) := Nat.eq_of_beq_eq_true hP
  have pm := pair_mod m' t x hg hx0 hxm
  rw [tsum_erase (m' + 1) t x c h1, tsum_erase (m' + 1) t (m' + 1 - x) (c.erase x) h2,
    ← len_erase x c h1, ← len_erase (m' + 1 - x) (c.erase x) h2] at hc
  show Nat.beq (tsum (m' + 1) t ((c.erase x).erase (m' + 1 - x)) + tsum (m' + 1) t ((c.erase x).erase (m' + 1 - x)))
    (((c.erase x).erase (m' + 1 - x)).length * (m' + 1)) = true
  generalize tsum (m' + 1) t ((c.erase x).erase (m' + 1 - x)) = R at hc ⊢
  generalize ((c.erase x).erase (m' + 1 - x)).length = L at hc ⊢
  generalize (t * x) % (m' + 1) = A at pm hc
  generalize (t * (m' + 1 - x)) % (m' + 1) = B at pm hc
  have e1 : A + (B + R) + (A + (B + R)) = ((m' + 1) + (m' + 1)) + (R + R) := by
    rw [show A + (B + R) + (A + (B + R)) = (A + B) + (A + B) + (R + R) by lib_nat, pm]
  have e2 : (L + 1 + 1) * (m' + 1) = ((m' + 1) + (m' + 1)) + L * (m' + 1) := by lib_nat
  rw [e1, e2] at hc
  rw [BalAppend.add_cancel _ _ _ hc]
  exact FamBal.beq_refl' _

end PairPeel

#print axioms PairPeel.all_filter_imp
#print axioms PairPeel.pair_peel
