/-
  lang/SCKlei — SC_MAP step S7, the linear-algebra core of Kleiman's "B(X) ∧ I(X) ⇒ D(X)".
  Let pair : V → V → R be the intersection pairing, S ⊆ V the algebraic classes and star : V → V the Hodge-Lefschetz
  involution *_L. If
      B(X):  star maps algebraic classes to algebraic classes,
      I(X):  Q(x, y) = pair x (star y) is definite on S,
  then every algebraic class that is numerically trivial (pair x z = 0 for all algebraic z) is 0, i.e.
  numerical equivalence = homological equivalence on algebraic classes (D(X)).                (num_trivial_zero)
  Lean 4 core plus lang/SCDef; proofs by hand, no axioms.
-/
import lang.SCDef

namespace SCKlei

open SCDef

/-- **B ∧ I ⇒ D (core)**: a numerically trivial algebraic class is zero. -/
theorem num_trivial_zero {V R : Type} (zeroV : V) (zero : R) (pos : R → Prop) (hpos0 : ¬ pos zero)
    (pair : V → V → R) (star : V → V) (S : V → Prop)
    (hB : ∀ y, S y → S (star y))
    (hI : Definite zeroV pos (fun x y => pair x (star y)) S)
    (x : V) (hx : S x) (hnum : ∀ z, S z → pair x z = zero) : x = zeroV :=
  nondeg zeroV zero pos hpos0 (fun x y => pair x (star y)) S hI x hx (fun y hy => hnum (star y) (hB y hy))

end SCKlei

#print axioms SCKlei.num_trivial_zero
