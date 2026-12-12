/-
  hodge/ComplBal.lean — T41 cycle 1434 (goal G825 — done): complex conjugation preserves balance. For m = m' + 1,
  a unit t and entries in (0, m):
    tsum_compl    T_t(m − c) + T_t(c) = |c|·m          (PairsSplit.pair_mod entrywise)
    filter_all_imp  (filter pr l).all P ⇒ (filter pr l).all Q  when pr t ∧ P t ⇒ Q t
    compl_bal     c balanced ⇒ m − c = (m − c_i)_i balanced
  (T + T_c = T_c + T_c gives T = T_c). The conjugate of a Hodge character is a Hodge character.

  Lean 4 core plus hodge/PairsSplit, hodge/BalAppend (add_cancel), hodge/Pullback (len_map).
-/
import hodge.PairsSplit
import hodge.BalAppend
import hodge.Pullback

namespace ComplBal
open Indecomp PairsSplit

theorem tsum_compl (m' t : Nat) (hg : Nat.gcd t (m' + 1) = 1) : ∀ c : List Nat, c.all (inR (m' + 1)) = true →
    tsum (m' + 1) t (c.map (fun x => m' + 1 - x)) + tsum (m' + 1) t c = c.length * (m' + 1)
  | [], _ => by show 0 + 0 = 0 * (m' + 1); rw [Nat.zero_mul]
  | x :: c, hr => by
    have hr' : (inR (m' + 1) x && c.all (inR (m' + 1))) = true := hr
    have hx0 : 0 < x := Nat.le_of_ble_eq_true (andL (andL hr'))
    have hxm : x < m' + 1 := Nat.le_of_ble_eq_true (andR (andL hr'))
    have pm := pair_mod m' t x hg hx0 hxm
    have ih := tsum_compl m' t hg c (andR hr')
    show ((t * (m' + 1 - x)) % (m' + 1) + tsum (m' + 1) t (c.map (fun x => m' + 1 - x)))
      + ((t * x) % (m' + 1) + tsum (m' + 1) t c) = (c.length + 1) * (m' + 1)
    generalize (t * x) % (m' + 1) = A at pm ⊢
    generalize (t * (m' + 1 - x)) % (m' + 1) = B at pm ⊢
    generalize tsum (m' + 1) t (c.map (fun x => m' + 1 - x)) = M at ih ⊢
    generalize tsum (m' + 1) t c = C at ih ⊢
    rw [show B + M + (A + C) = (M + C) + (A + B) by lib_nat, ih, pm]
    lib_nat

theorem filter_all_imp (pr P Q : Nat → Bool) (h : ∀ t, pr t = true → P t = true → Q t = true) :
    ∀ l : List Nat, (l.filter pr).all P = true → (l.filter pr).all Q = true
  | [], _ => rfl
  | x :: l, hl => by
    cases hx : pr x with
    | false =>
      have e : (x :: l).filter pr = l.filter pr := by
        show (match pr x with | true => x :: l.filter pr | false => l.filter pr) = _; rw [hx]
      rw [e] at hl ⊢
      exact filter_all_imp pr P Q h l hl
    | true =>
      have e : (x :: l).filter pr = x :: l.filter pr := by
        show (match pr x with | true => x :: l.filter pr | false => l.filter pr) = _; rw [hx]
      rw [e] at hl ⊢
      have hl' : (P x && (l.filter pr).all P) = true := hl
      show (Q x && (l.filter pr).all Q) = true
      rw [h x hx (andL hl'), filter_all_imp pr P Q h l (andR hl')]
      rfl

theorem compl_bal (m' : Nat) (c : List Nat) (hr : c.all (inR (m' + 1)) = true) (hb : bal (m' + 1) c = true) :
    bal (m' + 1) (c.map (fun x => m' + 1 - x)) = true := by
  have hb' : ((List.range (m' + 1)).filter (fun t => Nat.beq (Nat.gcd t (m' + 1)) 1)).all
      (fun t => Nat.beq (tsum (m' + 1) t c + tsum (m' + 1) t c) (c.length * (m' + 1))) = true := hb
  show ((List.range (m' + 1)).filter (fun t => Nat.beq (Nat.gcd t (m' + 1)) 1)).all
    (fun t => Nat.beq (tsum (m' + 1) t (c.map (fun x => m' + 1 - x)) + tsum (m' + 1) t (c.map (fun x => m' + 1 - x)))
      ((c.map (fun x => m' + 1 - x)).length * (m' + 1))) = true
  refine filter_all_imp _ _ _ ?_ _ hb'
  intro t ht hP
  have hg : Nat.gcd t (m' + 1) = 1 := Nat.eq_of_beq_eq_true ht
  have hc : tsum (m' + 1) t c + tsum (m' + 1) t c = c.length * (m' + 1) := Nat.eq_of_beq_eq_true hP
  have tc := tsum_compl m' t hg c hr
  rw [Pullback.len_map]
  generalize tsum (m' + 1) t (c.map (fun x => m' + 1 - x)) = M at tc ⊢
  generalize tsum (m' + 1) t c = C at tc hc
  have e : C + M = C + C := by rw [Nat.add_comm C M, tc, hc]
  have e2 := BalAppend.add_cancel _ _ _ e
  rw [e2, hc]
  exact FamBal.beq_refl' _

end ComplBal

#print axioms ComplBal.tsum_compl
#print axioms ComplBal.filter_all_imp
#print axioms ComplBal.compl_bal
