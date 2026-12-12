/-
  hodge/HalfIff.lean — T41 cycle 700 (goal G413): the m/2 split is an equivalence, for every even m.

  Lean 4 core plus hodge/GcdHand (units_odd, rest_bal_even), hodge/HalfGeneral (half_mul), lib/Semi (lib_nat).
  For m = h + h, h > 0, and any list B:
    all_and        l.all p ∧ l.all q ⇒ l.all (p && q)
    half_cons_bal  B balanced ⇒ h :: B balanced
    half_iff       h :: B balanced ⇔ B balanced
  So a character through m/2 is Hodge exactly when the rest (of odd length for length-6 characters) is balanced:
  the ODD rule of hodge_reach_odd.py (goal G153) adds no new Hodge characters and misses none.
-/
import hodge.GcdHand
import lib.Semi

namespace HalfIff
open Indecomp HalfGeneral GcdHand

theorem all_and {α : Type} (p q : α → Bool) :
    ∀ l : List α, l.all p = true → l.all q = true → l.all (fun x => p x && q x) = true
  | [], _, _ => rfl
  | x :: l, h1, h2 => by
    have h1' : (p x && l.all p) = true := h1
    have h2' : (q x && l.all q) = true := h2
    cases a : p x <;> cases b : q x <;> rw [a] at h1' <;> rw [b] at h2'
    · exact Bool.noConfusion h1'
    · exact Bool.noConfusion h1'
    · exact Bool.noConfusion h2'
    · show ((p x && q x) && l.all _) = true
      rw [a, b, all_and p q l h1' h2']; rfl

theorem half_cons_bal (h : Nat) (hh : 0 < h) (B : List Nat) (hb : bal (h + h) B = true) :
    bal (h + h) (h :: B) = true := by
  unfold bal at hb ⊢
  have both := all_and _ _ _ (units_odd h) hb
  apply all_imp _ _ _ _ both
  intro t hboth
  have hb' : (isOdd t && Nat.beq (tsum (h + h) t B + tsum (h + h) t B) (B.length * (h + h))) = true := hboth
  cases a : isOdd t with
  | false => rw [a] at hb'; exact Bool.noConfusion hb'
  | true =>
    rw [a] at hb'
    have e := Nat.eq_of_beq_eq_true hb'
    show Nat.beq (t * h % (h + h) + tsum (h + h) t B + (t * h % (h + h) + tsum (h + h) t B))
      ((B.length + 1) * (h + h)) = true
    rw [half_mul h t hh a]
    have e2 : h + tsum (h + h) t B + (h + tsum (h + h) t B)
        = (tsum (h + h) t B + tsum (h + h) t B) + (h + h) := by lib_nat
    have e3 : (B.length + 1) * (h + h) = B.length * (h + h) + (h + h) := by lib_nat
    rw [e2, e3, e]
    exact beq_self _

theorem half_iff (h : Nat) (hh : 0 < h) (B : List Nat) :
    bal (h + h) (h :: B) = true ↔ bal (h + h) B = true :=
  ⟨rest_bal_even h hh B, half_cons_bal h hh B⟩

end HalfIff

#print axioms HalfIff.all_and
#print axioms HalfIff.half_cons_bal
#print axioms HalfIff.half_iff
