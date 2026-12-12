/-
  lib/PtDivUnique.lean — T46 shared library: the quotient and remainder of division by a monic polynomial
  in the polynomial ring Pt K of lib/PolyCRing are unique, over any commutative ring with 1 ≠ 0 and decidable
  equality (no domain hypothesis: the top coefficient of Q g is the top coefficient of Q since g is monic):
    len_monic            g monic of degree d  ⇒  g has length d + 1
    small_mul_monic      Q g of degree < d with g monic of degree d  ⇒  Q = 0
    div_unique           q1 g + r1 = q2 g + r2, r1 r2 of degree < d  ⇒  q1 = q2 ∧ r1 = r2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDivMonic

namespace LibPtDivUnique
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPtDeg LibPtRootBound
  LibPtDivMonic

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem len_monic (h10 : K.one ≠ K.zero) (g : Pt K) (d : Nat) (hg1 : cf K g.1 d = K.one)
    (hg0 : ∀ j, d < j → cf K g.1 j = K.zero) : g.1.length = d + 1 :=
  len_of_top K g.1 g.2 d (by rw [hg1]; exact h10) hg0

theorem small_mul_monic (h10 : K.one ≠ K.zero) (g : Pt K) (d : Nat) (hg1 : cf K g.1 d = K.one)
    (hg0 : ∀ j, d < j → cf K g.1 j = K.zero) (Q : Pt K) (hs : Small K d ((polyR K).mul Q g)) :
    Q = (polyR K).zero := by
  cases hQ : Q.1 with
  | nil => exact Subtype.ext hQ
  | cons c t =>
    have hl : Q.1.length = t.length + 1 := by rw [hQ]; rfl
    have htop := cf_mul_top K Q g t.length d hl (len_monic K h10 g d hg1 hg0)
    rw [hg1, hs (d + t.length) (Nat.le_add_right d t.length)] at htop
    exact absurd ((show cf K Q.1 t.length = K.mul (cf K Q.1 t.length) K.one by lib_ring).trans htop.symm)
      (top_of_trim K Q.1 t.length Q.2 hl)

/-- **Uniqueness of quotient and remainder.** -/
theorem div_unique (h10 : K.one ≠ K.zero) (g : Pt K) (d : Nat) (hg1 : cf K g.1 d = K.one)
    (hg0 : ∀ j, d < j → cf K g.1 j = K.zero) (q1 r1 q2 r2 : Pt K) (h1 : Small K d r1) (h2 : Small K d r2)
    (e : (polyR K).add ((polyR K).mul q1 g) r1 = (polyR K).add ((polyR K).mul q2 g) r2) : q1 = q2 ∧ r1 = r2 := by
  have eQ : (polyR K).mul ((polyR K).add q1 ((polyR K).neg q2)) g = (polyR K).add r2 ((polyR K).neg r1) := by
    have t1 : (polyR K).mul ((polyR K).add q1 ((polyR K).neg q2)) g
        = (polyR K).add ((polyR K).add ((polyR K).add ((polyR K).mul q1 g) r1) ((polyR K).neg r1))
            ((polyR K).neg ((polyR K).mul q2 g)) := by lib_ring
    rw [t1, e]; lib_ring
  have hs : Small K d ((polyR K).mul ((polyR K).add q1 ((polyR K).neg q2)) g) := fun j hj => by
    rw [eQ, cf_addT, cf_negT, h1 j hj, h2 j hj]; lib_ring
  have hQ := small_mul_monic K h10 g d hg1 hg0 _ hs
  have hq : q1 = q2 := by
    have t2 : q1 = (polyR K).add ((polyR K).add q1 ((polyR K).neg q2)) q2 := by lib_ring
    rw [t2, hQ]; lib_ring
  refine ⟨hq, ?_⟩
  rw [hq] at e
  have t3 : r1 = (polyR K).add ((polyR K).add ((polyR K).mul q2 g) r1) ((polyR K).neg ((polyR K).mul q2 g)) := by lib_ring
  rw [t3, e]; lib_ring

end LibPtDivUnique

#print axioms LibPtDivUnique.len_monic
#print axioms LibPtDivUnique.small_mul_monic
#print axioms LibPtDivUnique.div_unique
