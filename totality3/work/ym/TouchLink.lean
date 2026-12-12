/-
  ym/TouchLink — T45, G17a: two plaquettes that contain a common link of the link list touch:
  memL l LL, linkIn l p, linkIn l q ⇒ touch (vec LL p) (vec LL q) = true. Lean 4 core only, no axioms.
-/
import ym.ZdDegree

namespace TouchLink

open YMChain Closure Factor ZdLinks ZdDegree

theorem touch_cons_tail (a b : Nat) (x y : List Nat) (h : touch x y = true) : touch (a :: x) (b :: y) = true := by
  show ((nzb a && nzb b) || touch x y) = true
  rw [h]; cases (nzb a && nzb b) <;> rfl

theorem touch_vec : ∀ (LL : List Lk) (l : Lk) (p q : Pq), memL l LL → linkIn l p = true → linkIn l q = true →
    touch (vec LL p) (vec LL q) = true
  | [], _, _, _, hm, _, _ => False.elim hm
  | l' :: LL, l, p, q, hm, hp, hq => by
    cases hm with
    | inl e =>
      subst e
      show ((nzb (if linkIn l p = true then 1 else 0) && nzb (if linkIn l q = true then 1 else 0)) || touch (vec LL p) (vec LL q)) = true
      rw [hp, hq]; rfl
    | inr hm' =>
      exact touch_cons_tail _ _ _ _ (touch_vec LL l p q hm' hp hq)

end TouchLink

#print axioms TouchLink.touch_vec
