/-
  ym/NeighborTouch — T45, G17d-1: neighbouring plaquettes of Z^d touch (share a link of the link list).
    shift_a   (x, a, b) and (x + e_a, a, b) share (x + e_a, b)
    shift_b   (x, a, b) and (x + e_b, a, b) share (x + e_b, a)
    plane     (x, a, b) and (x, a, c) share (x, a)
  Lean 4 core only, no axioms.
-/
import ym.TouchLink

namespace NeighborTouch

open YMChain Closure Factor ZdLinks ZdDegree TouchLink

theorem linkIn_1 (x : List Nat) (a b : Nat) : linkIn (x, a) (x, a, b) = true := decide_eq_true (Or.inl rfl)
theorem linkIn_2 (x : List Nat) (a b : Nat) : linkIn (shf x a, b) (x, a, b) = true := decide_eq_true (Or.inr (Or.inl rfl))
theorem linkIn_3 (x : List Nat) (a b : Nat) : linkIn (shf x b, a) (x, a, b) = true := decide_eq_true (Or.inr (Or.inr (Or.inl rfl)))
theorem linkIn_4 (x : List Nat) (a b : Nat) : linkIn (x, b) (x, a, b) = true := decide_eq_true (Or.inr (Or.inr (Or.inr rfl)))

theorem shift_a (LL : List Lk) (x : List Nat) (a b : Nat) (hm : memL (shf x a, b) LL) :
    touch (vec LL (x, a, b)) (vec LL (shf x a, a, b)) = true :=
  touch_vec LL _ _ _ hm (linkIn_2 x a b) (linkIn_4 (shf x a) a b)

theorem shift_b (LL : List Lk) (x : List Nat) (a b : Nat) (hm : memL (shf x b, a) LL) :
    touch (vec LL (x, a, b)) (vec LL (shf x b, a, b)) = true :=
  touch_vec LL _ _ _ hm (linkIn_3 x a b) (linkIn_1 (shf x b) a b)

theorem plane (LL : List Lk) (x : List Nat) (a b c : Nat) (hm : memL (x, a) LL) :
    touch (vec LL (x, a, b)) (vec LL (x, a, c)) = true :=
  touch_vec LL _ _ _ hm (linkIn_1 x a b) (linkIn_1 x a c)

end NeighborTouch

#print axioms NeighborTouch.shift_a
#print axioms NeighborTouch.shift_b
#print axioms NeighborTouch.plane
