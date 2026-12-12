/-
  T106 (b), slice N4d(xi). found/NFOrbSeg — in the classical point, the
  orbit bound (found/NFOrbit) reduces to labelling orbits inside one
  segment of μ: if the lower tangles of all levels are labelled by elements
  {x < m} so that equal labels mean same level and same orbit of the
  S-fixing allowable permutations, then the orbit bound holds for S (the
  power set of the segment is coded into μ, found/NFPow).  In particular
  it holds when the labels form a small set.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFOrbit
import found.NFPow

namespace Found

namespace NFOS

open CP WO Card NFP NFPO NFB NFS NFL NFA NFT NFU NFO NFPw

variable (K : Classical') {P : ParamsO} {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β)

/-- orbit labels in a segment of μ -/
def SegLabels (S : Addr (P := P) α → Prop) : Prop :=
  ∃ m, ∃ r : ∀ β (h : P.ltΛ β α), (L β h).T → {x // P.ltμ x m},
    (∀ β h t β' h' t', r β h t = r β' h' t' → β = β') ∧ (∀ β h t t', r β h t = r β h t' → Orb L S β h t t')

theorem orbit_of_seg (S : Addr (P := P) α → Prop) (h : SegLabels L S) : OrbitBound L S :=
  match h with
  | ⟨m, r, disj, refl⟩ => match pow_seg P {x // P.ltμ x m} m (fun x => x) (fun _ _ e => e) with
    | ⟨c, hc⟩ => ⟨{x // P.ltμ x m}, r, disj, refl, c, hc⟩

/-- labels in a small type also suffice -/
def SmallLabels (S : Addr (P := P) α → Prop) : Prop :=
  ∃ R : Type, Small P R ∧ ∃ r : ∀ β (h : P.ltΛ β α), (L β h).T → R,
    (∀ β h t β' h' t', r β h t = r β' h' t' → β = β') ∧ (∀ β h t t', r β h t = r β h t' → Orb L S β h t t')

include K in
theorem orbit_of_small (S : Addr (P := P) α → Prop) (h : SmallLabels L S) : OrbitBound L S :=
  match h with
  | ⟨R, hR, r, disj, refl⟩ => match pow_small K P R hR with
    | ⟨c, hc⟩ => ⟨R, r, disj, refl, c, hc⟩

end NFOS

end Found

#print axioms Found.NFOS.orbit_of_seg
#print axioms Found.NFOS.orbit_of_small
