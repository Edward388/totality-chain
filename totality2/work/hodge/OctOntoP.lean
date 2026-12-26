/-
  hodge/OctOntoP.lean — HODGE goal HC-T1c-e5 (the onto clause of IsTriang for P^1 = the octahedron): every point
  z of P^1 (PtX 1 []: two Cauchy coordinates, one of them away from 0) is, for every e > 0, within angle e in the
  limit of σ_s(t) for some simplex s of the octahedron and t in the simplex (hodge/OctOntoA.onto_pair after
  reading z = [z0, z1] off PtX).
    pair_of     PtX 1 [] z  ⇒  z = [z0, z1] with both Cauchy and one nonzero
    oct_onto    the statement
  Lean 4 core plus hodge/OctOntoA. Proofs by hand.
-/
import hodge.OctOntoA

namespace OctOntoP
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox

/-- **A point of P^1 is a nonzero Cauchy pair.** -/
theorem pair_of (z : List CR) (hz : PtX 1 [] z) :
    ∃ z0 z1, z = [z0, z1] ∧ CauchyC z0 ∧ CauchyC z1 ∧ (NeZeroC z0 ∨ NeZeroC z1) := by
  obtain ⟨hl, hc, ⟨c, hcm, hcn⟩, _⟩ := hz
  match z, hl, hc, hcm with
  | [], hl, _, _ => exact Nat.noConfusion hl
  | [_], hl, _, _ => exact Nat.noConfusion (Nat.succ.inj hl)
  | _ :: _ :: _ :: _, hl, _, _ =>
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hl))
  | [z0, z1], _, hc, hcm =>
    refine ⟨z0, z1, rfl, hc z0 (List.Mem.head _), hc z1 (List.Mem.tail _ (List.Mem.head _)), ?_⟩
    cases hcm with
    | head => exact Or.inl hcn
    | tail _ h =>
      cases h with
      | head => exact Or.inr hcn
      | tail _ h2 => exact nomatch h2

/-- **The onto clause for the octahedron.** -/
theorem oct_onto (z : List CR) (hz : PtX 1 [] z) (e : Q) (he : PosQ e) :
    ∃ s t, s ∈ octK ∧ InSimplex (octSig s).d t ∧ AngleLe z ((octSig s).map t) e := by
  obtain ⟨z0, z1, hzz, h0, h1, hnz⟩ := pair_of z hz
  rw [hzz]
  exact OctOntoA.onto_pair z0 z1 h0 h1 hnz e he

end OctOntoP

#print axioms OctOntoP.pair_of
#print axioms OctOntoP.oct_onto
