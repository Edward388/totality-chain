/-
  ym/AltSum — T45, G44 route 7 (discrete, no analysis): alternating sums of monotone sequences.
  For a nonincreasing nonnegative list g₀ ≥ g₁ ≥ … ≥ 0:  0 ≤ g₀ − g₁ + g₂ − … ≤ g₀.
  (Used to compare integer and half-integer Gaussian sums: their difference is an alternating sum on the half grid.)
  Lean 4 core only, no axioms.
-/
import ym.UFlow

namespace AltSum

open YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- g₀ − g₁ + g₂ − … -/
def altS : List R → R
  | [] => K.zero
  | x :: r => K.add x (K.neg (altS r))

/-- nonincreasing and nonnegative -/
def Dec : List R → Prop
  | [] => True
  | [x] => O.le K.zero x
  | x :: y :: r => O.le y x ∧ Dec (y :: r)

def hd : List R → R
  | [] => K.zero
  | x :: _ => x

theorem le_sub (a b : R) (h : O.le b a) : O.le K.zero (K.add a (K.neg b)) := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg b))
  rw [show K.add b (K.neg b) = K.zero by lib_ring] at this; exact this

theorem sub_le (a b : R) (h : O.le K.zero b) : O.le (K.add a (K.neg b)) a := by
  have := O.add_le_add _ _ _ _ (O.le_refl (K.add a (K.neg b))) h
  rw [DetChain.add_zero', show K.add (K.add a (K.neg b)) b = a by lib_ring] at this; exact this

/-- **alternating sum of a nonincreasing nonnegative list lies in [0, g₀]** -/
theorem alt_dec : ∀ l : List R, Dec K O l → O.le K.zero (altS K l) ∧ O.le (altS K l) (hd K l)
  | [], _ => ⟨O.le_refl _, O.le_refl _⟩
  | [x], h => by
    show O.le K.zero (K.add x (K.neg K.zero)) ∧ O.le (K.add x (K.neg K.zero)) x
    rw [show K.add x (K.neg K.zero) = x by lib_ring]; exact ⟨h, O.le_refl _⟩
  | x :: y :: r, h => by
    have ih := alt_dec (y :: r) h.2
    have hy : O.le (altS K (y :: r)) x := O.le_trans _ _ _ ih.2 h.1
    exact ⟨le_sub K O x _ hy, sub_le K O x _ ih.1⟩

/-- forward differences g_k − g_{k+1} -/
def dL : List R → List R
  | [] => []
  | [_] => []
  | x :: y :: r => K.add x (K.neg y) :: dL (y :: r)

/-- boundary term (−1)^n g_n (last entry with sign) -/
def bnd : List R → R
  | [] => K.zero
  | [x] => x
  | _ :: y :: r => K.neg (bnd (y :: r))

/-- **summation by parts for alternating sums**: 2·alt(g) = g₀ + (−1)ⁿgₙ + alt(Δg) -/
theorem two_alt : ∀ (x : R) (r : List R), K.add (altS K (x :: r)) (altS K (x :: r))
    = K.add (K.add x (bnd K (x :: r))) (altS K (dL K (x :: r)))
  | x, [] => by show K.add (K.add x (K.neg K.zero)) (K.add x (K.neg K.zero)) = K.add (K.add x x) K.zero; lib_ring
  | x, y :: r => by
    have ih := two_alt y r
    show K.add (K.add x (K.neg (altS K (y :: r)))) (K.add x (K.neg (altS K (y :: r))))
      = K.add (K.add x (K.neg (bnd K (y :: r)))) (K.add (K.add x (K.neg y)) (K.neg (altS K (dL K (y :: r)))))
    have e : K.add (K.add x (K.neg (altS K (y :: r)))) (K.add x (K.neg (altS K (y :: r))))
        = K.add (K.add x x) (K.neg (K.add (altS K (y :: r)) (altS K (y :: r)))) := by lib_ring
    rw [e, ih]
    generalize altS K (dL K (y :: r)) = D; generalize bnd K (y :: r) = B
    lib_ring

end AltSum

#print axioms AltSum.alt_dec
#print axioms AltSum.two_alt
