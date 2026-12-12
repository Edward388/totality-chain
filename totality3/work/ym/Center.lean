/-
  ym/Center — T45, cycle 94 (Lad2-inst step 1): center symmetry kills odd integrands.

  For a finite gauge group with a central element z (SU(2) and 2I: z = −1), shifting one link variable by z is a
  bijection of the group. An integrand F that changes sign under this shift (F(c[l := z g]) = −F(c[l := g])) has
    odd_mean     mean zero along the link l
    odd_vanish   total sum zero over all configurations
  In the strong-coupling expansion every plaquette factor splits into a center-even and a center-odd part; a term in
  which some link is touched by an odd number of center-odd factors (the fundamental Wilson loop counts as odd)
  vanishes. So the odd plaquettes O of a nonzero term satisfy ∂O = W (mod 2), and RectLoop.rect_area gives |O| ≥ RT:
  the area of the double cover is the area of the loop (Lad2-inst).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.RectLoop

namespace Center

open YMChain LinkFactor FiniteRecChain Indep MeanZero

variable {R : Type} (K : DetChain.CRing R) {G : Type} [DecidableEq G]

theorem sumK_neg' {A : Type} (f : A → R) : ∀ l : List A, sumK K (fun a => K.neg (f a)) l = K.neg (sumK K f l)
  | [] => DetChain.neg_unique K _ _ (K.zero_add K.zero)
  | a :: l => by
    show K.add (K.neg (f a)) (sumK K (fun a => K.neg (f a)) l) = K.neg (K.add (f a) (sumK K f l))
    rw [sumK_neg' f l]
    apply DetChain.neg_unique
    rw [DetChain.add_mid4, DetChain.add_neg', DetChain.add_neg', K.zero_add]

/-- In an ordered ring, x = −x forces x = 0. -/
theorem neg_self_zero (O : ORing K) (x : R) (h : x = K.neg x) : x = K.zero := by
  cases O.le_total K.zero x with
  | inl hx =>
    have a := O.add_le_add _ _ _ _ hx (O.le_refl (K.neg x))
    rw [K.zero_add, K.add_neg, ← h] at a
    exact O.le_antisymm _ _ a hx
  | inr hx =>
    have a := O.add_le_add _ _ _ _ hx (O.le_refl (K.neg x))
    rw [K.zero_add, K.add_neg, ← h] at a
    exact O.le_antisymm _ _ hx a

/-- **Odd integrands have mean zero along the link.** -/
theorem odd_mean (O : ORing K) (els : List G) (hc : Complete K els) (zm zi : G → G) (h1 : ∀ g, zi (zm g) = g) (h2 : ∀ g, zm (zi g) = g)
    (F : List G → R) (l : Nat) (hodd : ∀ c g, F (setG c l (zm g)) = K.neg (F (setG c l g))) (c : List G) :
    sumK K (fun g => F (setG c l g)) els = K.zero := by
  apply neg_self_zero K O
  have r := reindex K els hc zm zi h1 h2 (fun g => F (setG c l g))
  exact r.symm.trans ((sumK_ext K _ _ (fun g => hodd c g) els).trans (sumK_neg' K _ els))

/-- **Odd integrands sum to zero.** -/
theorem odd_vanish (O : ORing K) (els : List G) (hc : Complete K els) (zm zi : G → G) (h1 : ∀ g, zi (zm g) = g)
    (h2 : ∀ g, zm (zi g) = g) (L l : Nat) (hl : l < L)
    (F : List G → R) (hodd : ∀ c g, F (setG c l (zm g)) = K.neg (F (setG c l g))) :
    sumK K F (cfgs els L) = K.zero := by
  have sc := single_cover K els L l [] F (fun _ => K.one) hl rfl (fun _ _ _ => rfl)
    (odd_mean K O els hc zm zi h1 h2 F l hodd)
  rw [← sc]
  exact sumK_ext K _ _ (fun c => by rw [K.mul_comm, K.one_mul]) _

end Center

#print axioms Center.neg_self_zero
#print axioms Center.odd_mean
#print axioms Center.odd_vanish
