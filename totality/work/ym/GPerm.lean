/-
  ym/GPerm — T27, cycle 73: the surface sum does not depend on the order of the plaquettes.
    G_swap     G t n (x :: y :: l) = G t n (y :: x :: l)
    G_perm     P ~ P' (List.Perm) ⇒ G t n P = G t n P'
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaBox

namespace GPerm

open YMChain GKS StrongZ2

section Main
variable {R : Type} (K : DetChain.CRing R)

theorem G_swap (t : R) (n x y : List Nat) (l : List (List Nat)) : G K t n (x :: y :: l) = G K t n (y :: x :: l) := by
  show K.add (K.add (G K t n l) (K.mul t (G K t (zadd n y) l))) (K.mul t (K.add (G K t (zadd n x) l) (K.mul t (G K t (zadd (zadd n x) y) l)))) =
    K.add (K.add (G K t n l) (K.mul t (G K t (zadd n x) l))) (K.mul t (K.add (G K t (zadd n y) l) (K.mul t (G K t (zadd (zadd n y) x) l))))
  have e : zadd (zadd n x) y = zadd (zadd n y) x := by
    rw [S2cDec.zadd_assoc, S2cDec.zadd_assoc, S2cDec.zadd_comm x y]
  rw [e]
  generalize G K t n l = a
  generalize G K t (zadd n y) l = b
  generalize G K t (zadd n x) l = c
  generalize G K t (zadd (zadd n y) x) l = d
  rw [K.distrib, K.distrib, ← K.add_assoc, ← K.add_assoc, K.add_assoc a, K.add_comm (K.mul t b), ← K.add_assoc a]

/-- **G is invariant under permutations of the plaquette list.** -/
theorem G_perm (t : R) : ∀ (P P' : List (List Nat)), P.Perm P' → ∀ n, G K t n P = G K t n P' := by
  intro P P' h
  induction h with
  | nil => intro n; rfl
  | cons x _ ih =>
    intro n
    show K.add (G K t n _) (K.mul t (G K t (zadd n x) _)) = K.add (G K t n _) (K.mul t (G K t (zadd n x) _))
    rw [ih n, ih (zadd n x)]
  | swap x y l => intro n; exact G_swap K t n y x l
  | trans _ _ ih1 ih2 => intro n; rw [ih1 n, ih2 n]

end Main

end GPerm

#print axioms GPerm.G_swap
#print axioms GPerm.G_perm
