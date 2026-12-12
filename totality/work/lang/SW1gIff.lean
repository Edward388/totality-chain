/-
  lang/SW1gIff — T51 / G4 (b1) at all n, (sw1a′) assembly: **for N g ≠ 0 and k = m ḡ, the lattice O(g, h) + O(0, k) is
  j-stable iff h = −c̄ ḡ for some c with N c + 1 ≡ 0 (mod m)** (SW1g gives the witnesses, SW1gConv the converse).
    Stable   the four j-stability witness relations of JStabRel.rels
    h_eq     −h̄ = c g ⇒ h = −c̄ ḡ
    fwd, bwd, stable_iff
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.SW1gConv
import lang.JStabRel

namespace SW1gIff

open Euc11 (cj)

local notation "𝕆" => Ring11.ring11 LibInt.intR

def Stable (g h k : Int × Int) : Prop :=
  ∃ c e c' f : Int × Int, (𝕆).neg (cj h) = (𝕆).mul c g ∧ cj g = (𝕆).add ((𝕆).mul c h) ((𝕆).mul e k) ∧
    (𝕆).neg (cj k) = (𝕆).mul c' g ∧ (𝕆).zero = (𝕆).add ((𝕆).mul c' h) ((𝕆).mul f k)

theorem h_eq (h c g : Int × Int) (w : (𝕆).neg (cj h) = (𝕆).mul c g) : h = SW1g.h c g := by
  have e1 : cj h = (𝕆).neg ((𝕆).mul c g) := JStabRel.neg_inv _ _ w
  calc h = cj (cj h) := (JStabRel.cj_cj h).symm
    _ = cj ((𝕆).neg ((𝕆).mul c g)) := by rw [e1]
    _ = (𝕆).neg ((𝕆).mul (cj c) (cj g)) := by rw [JStabRel.cj_neg, JStabRel.cj_mul]
    _ = SW1g.h c g := rfl

theorem fwd (g1 g2 m : Int) (h : Int × Int) (hg : g1 * g1 + g1 * g2 + 3 * (g2 * g2) ≠ 0)
    (s : Stable (g1, g2) h (SW1g.k (g1, g2) m)) :
    ∃ c1 c2 t : Int, h = SW1g.h (c1, c2) (g1, g2) ∧ c1 * c1 + c1 * c2 + 3 * (c2 * c2) + 1 = m * t := by
  match s with
  | ⟨(c1, c2), (e1, e2), _, _, w1, w2, _, _⟩ =>
    have hh := h_eq h (c1, c2) (g1, g2) w1
    rw [hh] at w2
    exact ⟨c1, c2, e1, hh, (SW1gConv.conv c1 c2 g1 g2 e1 e2 m hg w2).1⟩

theorem bwd (c1 c2 g1 g2 m t : Int) (ht : c1 * c1 + c1 * c2 + 3 * (c2 * c2) + 1 = m * t) :
    Stable (g1, g2) (SW1g.h (c1, c2) (g1, g2)) (SW1g.k (g1, g2) m) :=
  ⟨(c1, c2), (t, 0), (-m, 0), (𝕆).neg (cj (c1, c2)), SW1g.w1a c1 c2 g1 g2 m t, SW1g.w1b c1 c2 g1 g2 m t ht,
    SW1g.w2a c1 c2 g1 g2 m t, SW1g.w2b c1 c2 g1 g2 m t⟩

theorem stable_iff (g1 g2 m : Int) (h : Int × Int) (hg : g1 * g1 + g1 * g2 + 3 * (g2 * g2) ≠ 0) :
    Stable (g1, g2) h (SW1g.k (g1, g2) m) ↔
      ∃ c1 c2 t : Int, h = SW1g.h (c1, c2) (g1, g2) ∧ c1 * c1 + c1 * c2 + 3 * (c2 * c2) + 1 = m * t :=
  ⟨fwd g1 g2 m h hg, fun ⟨c1, c2, t, hh, ht⟩ => by rw [hh]; exact bwd c1 c2 g1 g2 m t ht⟩

end SW1gIff

#print axioms SW1gIff.h_eq
#print axioms SW1gIff.fwd
#print axioms SW1gIff.bwd
#print axioms SW1gIff.stable_iff
