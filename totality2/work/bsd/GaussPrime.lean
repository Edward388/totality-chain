/-
  bsd/GaussPrime.lean — T39 goal BB-1q-3 (toward unique factorization in Z[i] by primary primes): the prime property
  of irreducible Gaussian integers. A Gaussian integer p is irreducible (GIrr) when each divisor of p is a unit or
  is divisible by p. Then p | a b gives p | a or p | b (gauss_euclid): with g = x p + y a a common divisor of p and a
  (bsd/GaussEuclid.gauss_bezout), either g is a unit, g v = 1, and b = p (x v b + c y v) for a b = p c, or p | g | a.
    GIrr          irreducible: every divisor is a unit or divisible by p
    id1, id2      the ring identities of the unit case
    id3           1 b = b
    id4           (p e) f = p (e f)
    gauss_euclid  GIrr p, p | a b give p | a or p | b
  Lean 4 core plus bsd/GaussEuclid. Proofs by hand.
-/
import bsd.GaussEuclid

namespace GaussPrime
open LibInt EulerMatch GaussEuclid

/-- **Irreducible: every divisor of p is a unit or divisible by p.** -/
def GIrr (p : Int × Int) : Prop := ∀ d, GDvd d p → (∃ v, gmul d v = (1, 0)) ∨ GDvd p d

theorem id1 (p x v b c y : Int × Int) :
    gmul p (gadd (gmul x (gmul v b)) (gmul c (gmul y v))) =
      gadd (gmul (gmul (gmul x p) v) b) (gmul (gmul y v) (gmul p c)) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨x1, x2⟩ := x
  obtain ⟨v1, v2⟩ := v
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  obtain ⟨y1, y2⟩ := y
  show ((p1 * ((x1 * (v1 * b1 - v2 * b2) - x2 * (v1 * b2 + v2 * b1)) + (c1 * (y1 * v1 - y2 * v2) - c2 * (y1 * v2 + y2 * v1))) - p2 * ((x1 * (v1 * b2 + v2 * b1) + x2 * (v1 * b1 - v2 * b2)) + (c1 * (y1 * v2 + y2 * v1) + c2 * (y1 * v1 - y2 * v2)))), (p1 * ((x1 * (v1 * b2 + v2 * b1) + x2 * (v1 * b1 - v2 * b2)) + (c1 * (y1 * v2 + y2 * v1) + c2 * (y1 * v1 - y2 * v2))) + p2 * ((x1 * (v1 * b1 - v2 * b2) - x2 * (v1 * b2 + v2 * b1)) + (c1 * (y1 * v1 - y2 * v2) - c2 * (y1 * v2 + y2 * v1))))) = (((((x1 * p1 - x2 * p2) * v1 - (x1 * p2 + x2 * p1) * v2) * b1 - ((x1 * p1 - x2 * p2) * v2 + (x1 * p2 + x2 * p1) * v1) * b2) + ((y1 * v1 - y2 * v2) * (p1 * c1 - p2 * c2) - (y1 * v2 + y2 * v1) * (p1 * c2 + p2 * c1))), ((((x1 * p1 - x2 * p2) * v1 - (x1 * p2 + x2 * p1) * v2) * b2 + ((x1 * p1 - x2 * p2) * v2 + (x1 * p2 + x2 * p1) * v1) * b1) + ((y1 * v1 - y2 * v2) * (p1 * c2 + p2 * c1) + (y1 * v2 + y2 * v1) * (p1 * c1 - p2 * c2))))
  exact pe _ _ _ _ (by lib_int) (by lib_int)

theorem id2 (x p v b y a : Int × Int) :
    gadd (gmul (gmul (gmul x p) v) b) (gmul (gmul y v) (gmul a b)) = gmul (gmul (gadd (gmul x p) (gmul y a)) v) b := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨p1, p2⟩ := p
  obtain ⟨v1, v2⟩ := v
  obtain ⟨b1, b2⟩ := b
  obtain ⟨y1, y2⟩ := y
  obtain ⟨a1, a2⟩ := a
  show (((((x1 * p1 - x2 * p2) * v1 - (x1 * p2 + x2 * p1) * v2) * b1 - ((x1 * p1 - x2 * p2) * v2 + (x1 * p2 + x2 * p1) * v1) * b2) + ((y1 * v1 - y2 * v2) * (a1 * b1 - a2 * b2) - (y1 * v2 + y2 * v1) * (a1 * b2 + a2 * b1))), ((((x1 * p1 - x2 * p2) * v1 - (x1 * p2 + x2 * p1) * v2) * b2 + ((x1 * p1 - x2 * p2) * v2 + (x1 * p2 + x2 * p1) * v1) * b1) + ((y1 * v1 - y2 * v2) * (a1 * b2 + a2 * b1) + (y1 * v2 + y2 * v1) * (a1 * b1 - a2 * b2)))) = (((((x1 * p1 - x2 * p2) + (y1 * a1 - y2 * a2)) * v1 - ((x1 * p2 + x2 * p1) + (y1 * a2 + y2 * a1)) * v2) * b1 - (((x1 * p1 - x2 * p2) + (y1 * a1 - y2 * a2)) * v2 + ((x1 * p2 + x2 * p1) + (y1 * a2 + y2 * a1)) * v1) * b2), ((((x1 * p1 - x2 * p2) + (y1 * a1 - y2 * a2)) * v1 - ((x1 * p2 + x2 * p1) + (y1 * a2 + y2 * a1)) * v2) * b2 + (((x1 * p1 - x2 * p2) + (y1 * a1 - y2 * a2)) * v2 + ((x1 * p2 + x2 * p1) + (y1 * a2 + y2 * a1)) * v1) * b1))
  exact pe _ _ _ _ (by lib_int) (by lib_int)

theorem id3 (b : Int × Int) : gmul (1, 0) b = b := by
  obtain ⟨b1, b2⟩ := b
  show ((1 * b1 - 0 * b2), (1 * b2 + 0 * b1)) = (b1, b2)
  exact pe _ _ _ _ (by lib_int) (by lib_int)

theorem id4 (p e f : Int × Int) : gmul (gmul p e) f = gmul p (gmul e f) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  show (((p1 * e1 - p2 * e2) * f1 - (p1 * e2 + p2 * e1) * f2), ((p1 * e1 - p2 * e2) * f2 + (p1 * e2 + p2 * e1) * f1)) = ((p1 * (e1 * f1 - e2 * f2) - p2 * (e1 * f2 + e2 * f1)), (p1 * (e1 * f2 + e2 * f1) + p2 * (e1 * f1 - e2 * f2)))
  exact pe _ _ _ _ (by lib_int) (by lib_int)

/-- **Euclid's lemma in Z[i]: an irreducible p dividing a b divides a or b.** -/
theorem gauss_euclid (p a b : Int × Int) (hp : GIrr p) (h : GDvd p (gmul a b)) : GDvd p a ∨ GDvd p b := by
  obtain ⟨g, x, y, hg, hgp, hga⟩ := gauss_bezout p a
  cases hp g hgp with
  | inl hu =>
    obtain ⟨v, hv⟩ := hu
    obtain ⟨c, hc⟩ := h
    refine Or.inr ⟨gadd (gmul x (gmul v b)) (gmul c (gmul y v)), ?_⟩
    apply Eq.symm
    rw [id1, ← hc, id2, ← hg, hv, id3]
  | inr hpg =>
    obtain ⟨e, he⟩ := hpg
    obtain ⟨f, hf⟩ := hga
    refine Or.inl ⟨gmul e f, ?_⟩
    rw [hf, he]
    exact id4 p e f

end GaussPrime

#print axioms GaussPrime.GIrr
#print axioms GaussPrime.id1
#print axioms GaussPrime.id2
#print axioms GaussPrime.id3
#print axioms GaussPrime.id4
#print axioms GaussPrime.gauss_euclid
