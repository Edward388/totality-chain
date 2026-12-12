/-
  hodge/HalfGeneral.lean — T41 cycle 242 (goal G4, step 2): m/2 splits off a balanced character for every even m
  whose units are odd.

  Lean 4 core plus hodge/ModHand (mod_lt', add_mul_mod'), hodge/Indecomp (bal, tsum). For m = h + h, h > 0:
    isOdd, odd_form    structural parity; isOdd t ⇒ t = 2s + 1
    half_mul           t odd ⇒ t·h mod m = h
    half_bal           (units m).all isOdd ⇒ [h] is balanced
    rest_bal           (units m).all isOdd ⇒ (h :: rest balanced ⇒ rest balanced)
  The hypothesis (units m).all isOdd is true for every even m (a unit is prime to 2) — checked here by rfl for every
  even m ≤ 100 (units_odd_100); for symbolic m it needs gcd lemmas, which in core depend on Quot.sound.
-/
import hodge.ModHand
import hodge.Indecomp

namespace HalfGeneral
open Indecomp ModHand

def isOdd : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isOdd n

theorem odd_form : ∀ t, isOdd t = true → ∃ s, t = 2 * s + 1
  | 0, h => Bool.noConfusion h
  | 1, _ => ⟨0, rfl⟩
  | n + 2, h => by
    have ⟨s, hs⟩ := odd_form n h
    exact ⟨s + 1, by rw [hs, Nat.mul_succ]⟩

theorem all_imp {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, l.all p = true → l.all q = true
  | [], _ => rfl
  | x :: l, hp => by
    have hp' : (p x && l.all p) = true := hp
    cases hpx : p x with
    | false => rw [hpx] at hp'; exact Bool.noConfusion hp'
    | true =>
      rw [hpx] at hp'
      show (q x && l.all q) = true
      rw [h x hpx, all_imp p q h l hp']; rfl

theorem beq_self (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem add_right_cancel' (a b : Nat) : ∀ c, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_right_cancel' a b c (Nat.succ.inj h)

theorem half_mul (h t : Nat) (hh : 0 < h) (ht : isOdd t = true) : t * h % (h + h) = h := by
  have ⟨s, hs⟩ := odd_form t ht
  have e : t * h = h + s * (h + h) := by
    rw [hs, Nat.mul_comm (2 * s + 1) h, Nat.left_distrib, Nat.mul_one, Nat.two_mul, Nat.left_distrib,
      Nat.left_distrib s h h, Nat.mul_comm h s]
    exact Nat.add_comm _ _
  rw [e, add_mul_mod' h (h + h) (Nat.lt_of_lt_of_le hh (Nat.le_add_right h h)) s]
  exact mod_lt' h (h + h) (Nat.lt_add_of_pos_right hh)

/-- **[h] is balanced in m = h + h.** -/
theorem half_bal (h : Nat) (hh : 0 < h) (hu : (FermatPrime.units (h + h)).all isOdd = true) :
    bal (h + h) [h] = true := by
  unfold bal
  apply all_imp _ _ _ _ hu
  intro t ht
  show Nat.beq (t * h % (h + h) + 0 + (t * h % (h + h) + 0)) (1 * (h + h)) = true
  rw [half_mul h t hh ht, Nat.add_zero, Nat.one_mul]
  exact beq_self _

/-- **The rest of a balanced character containing h is balanced.** -/
theorem rest_bal (h : Nat) (hh : 0 < h) (hu : (FermatPrime.units (h + h)).all isOdd = true) (rest : List Nat)
    (hb : bal (h + h) (h :: rest) = true) : bal (h + h) rest = true := by
  unfold bal at hb ⊢
  -- pair each unit's two facts: odd and balanced for h :: rest
  have both : (FermatPrime.units (h + h)).all
      (fun t => isOdd t && Nat.beq (tsum (h + h) t (h :: rest) + tsum (h + h) t (h :: rest))
        ((h :: rest).length * (h + h))) = true := by
    have z : ∀ l : List Nat, l.all isOdd = true →
        l.all (fun t => Nat.beq (tsum (h + h) t (h :: rest) + tsum (h + h) t (h :: rest)) ((h :: rest).length * (h + h))) = true →
        l.all (fun t => isOdd t && Nat.beq (tsum (h + h) t (h :: rest) + tsum (h + h) t (h :: rest))
          ((h :: rest).length * (h + h))) = true := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons x l ih =>
        intro h1 h2
        have h1' : (isOdd x && l.all isOdd) = true := h1
        have h2' : (Nat.beq (tsum (h + h) x (h :: rest) + tsum (h + h) x (h :: rest)) ((h :: rest).length * (h + h))
          && l.all _) = true := h2
        cases a : isOdd x <;> cases b : Nat.beq (tsum (h + h) x (h :: rest) + tsum (h + h) x (h :: rest))
          ((h :: rest).length * (h + h)) <;> rw [a] at h1' <;> rw [b] at h2'
        · exact Bool.noConfusion h1'
        · exact Bool.noConfusion h1'
        · exact Bool.noConfusion h2'
        · show ((isOdd x && Nat.beq (tsum (h + h) x (h :: rest) + tsum (h + h) x (h :: rest))
            ((h :: rest).length * (h + h))) && l.all _) = true
          rw [a, b, ih h1' h2']; rfl
    exact z _ hu hb
  apply all_imp _ _ _ _ both
  intro t hboth
  have hboth' : (isOdd t && Nat.beq (tsum (h + h) t (h :: rest) + tsum (h + h) t (h :: rest))
      ((h :: rest).length * (h + h))) = true := hboth
  cases a : isOdd t with
  | false => rw [a] at hboth'; exact Bool.noConfusion hboth'
  | true =>
    rw [a] at hboth'
    have e := Nat.eq_of_beq_eq_true hboth'
    have e2 : tsum (h + h) t (h :: rest) = h + tsum (h + h) t rest := by
      show t * h % (h + h) + tsum (h + h) t rest = _
      rw [half_mul h t hh a]
    rw [e2] at e
    -- (h + S) + (h + S) = (len + 1)(h + h) = len (h + h) + (h + h)
    have e3 : (tsum (h + h) t rest + tsum (h + h) t rest) + (h + h) = rest.length * (h + h) + (h + h) := by
      calc (tsum (h + h) t rest + tsum (h + h) t rest) + (h + h)
          = (h + tsum (h + h) t rest) + (h + tsum (h + h) t rest) := by
            rw [Nat.add_comm (tsum (h + h) t rest + tsum (h + h) t rest) (h + h), Nat.add_assoc, Nat.add_assoc,
              Nat.add_left_comm h (tsum (h + h) t rest)]
        _ = (rest.length + 1) * (h + h) := e
        _ = rest.length * (h + h) + (h + h) := Nat.succ_mul _ _
    rw [add_right_cancel' _ _ _ e3]
    exact beq_self _

theorem units_odd_100 : (List.range 51).all (fun h => Nat.beq h 0 || (FermatPrime.units (h + h)).all isOdd) = true := rfl

end HalfGeneral

#print axioms HalfGeneral.odd_form
#print axioms HalfGeneral.all_imp
#print axioms HalfGeneral.beq_self
#print axioms HalfGeneral.add_right_cancel'
#print axioms HalfGeneral.half_mul
#print axioms HalfGeneral.half_bal
#print axioms HalfGeneral.rest_bal
#print axioms HalfGeneral.units_odd_100
