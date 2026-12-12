/-
  lang/SCDef — SC_MAP step S6 (the linear-algebra core of "Hodge index I(X) ⇒ homological = numerical equivalence").
  Let Q : V → V → R be a pairing with values in a set R with a positivity predicate pos, ¬ pos 0.
  Definiteness (constructive form): every x has pos (Q x x) or x = 0. Then
      Q x x = 0 ⇒ x = 0                                              (aniso)
      (∀ y, Q x y = 0) ⇒ x = 0                                       (nondeg: numerically trivial ⇒ zero)
  and for a decomposition b = p + f a into an orthogonal sum of two definite pieces (primitive part and the
  Lefschetz image, Q(p, f a') = 0 = Q(f a, p')), a numerically trivial b has p = 0 and f a = 0 (nondeg_sum).
  Applied to the primitive pieces with Q = (−1)^k ⟨L^(d−2k) ·, ·⟩ (Hodge index I(X), needs Mot) this gives
  hom = num on A^k.
  Lean 4 core only; proofs by hand, no axioms.
-/

namespace SCDef

section
variable {V R : Type} (zeroV : V) (zero : R) (pos : R → Prop)

/-- definiteness of Q on the set S: every x ∈ S has pos (Q x x) or x = 0. -/
def Definite (Q : V → V → R) (S : V → Prop) : Prop := ∀ x, S x → pos (Q x x) ∨ x = zeroV

/-- **anisotropy**: Q x x = 0 forces x = 0. -/
theorem aniso (hpos0 : ¬ pos zero) (Q : V → V → R) (S : V → Prop) (hQ : Definite zeroV pos Q S) (x : V) (hx : S x)
    (h0 : Q x x = zero) : x = zeroV :=
  match hQ x hx with
  | Or.inl hp => absurd (h0 ▸ hp : pos zero) hpos0
  | Or.inr h => h

/-- **nondegeneracy**: an element of S pairing to 0 with every element of S is 0. -/
theorem nondeg (hpos0 : ¬ pos zero) (Q : V → V → R) (S : V → Prop) (hQ : Definite zeroV pos Q S) (x : V) (hx : S x)
    (h : ∀ y, S y → Q x y = zero) : x = zeroV :=
  aniso zeroV zero pos hpos0 Q S hQ x hx (h x hx)

/-- **orthogonal sum of two definite pieces**: with b = p + q, p ∈ S₁, q ∈ S₂, Q bilinear in the second slot over
  the sum and Q(p, S₂) = 0 = Q(q, S₁), a b pairing to 0 with S₁ and S₂ has p = 0 and q = 0. -/
theorem nondeg_sum (hpos0 : ¬ pos zero) (add : V → V → V) (Q : V → V → R) (S1 S2 : V → Prop)
    (h1 : Definite zeroV pos Q S1) (h2 : Definite zeroV pos Q S2) (p q : V) (hp : S1 p) (hq : S2 q)
    (hsplit1 : ∀ y, S1 y → Q (add p q) y = Q p y)
    (hsplit2 : ∀ y, S2 y → Q (add p q) y = Q q y)
    (hb : ∀ y, (S1 y ∨ S2 y) → Q (add p q) y = zero) : p = zeroV ∧ q = zeroV :=
  ⟨nondeg zeroV zero pos hpos0 Q S1 h1 p hp (fun y hy => (hsplit1 y hy).symm.trans (hb y (Or.inl hy))),
   nondeg zeroV zero pos hpos0 Q S2 h2 q hq (fun y hy => (hsplit2 y hy).symm.trans (hb y (Or.inr hy)))⟩

end

end SCDef

#print axioms SCDef.Definite
#print axioms SCDef.aniso
#print axioms SCDef.nondeg
#print axioms SCDef.nondeg_sum
