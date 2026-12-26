/-
  hodge/PointAlg.lean — HODGE cell HB-0 (degree 0 of HodgeConjR5): a point datum Z (complex [[0]], top [([0], +)], the
  simplex of [0] of dimension 0) meets the last five clauses of AlgCycle5 N eqs 0 Z: top simplices in the complex of
  length 1, every vertex covered, the orientation clause with c = 1 (hodge/PointOrient) and the cycle condition
  (hodge/PointCycle). So AlgCycle5 for a point reduces to its first three clauses: the equations contain eqs, have
  Cauchy coefficients and are homogeneous, and the datum triangulates the point variety.
    pt_tail   the five clauses
    pt_alg    AlgCycle5 N eqs 0 Z from the first three clauses
  Lean 4 core plus hodge/PointOrient, hodge/PointCycle. Proofs by hand.
-/
import hodge.PointOrient
import hodge.PointCycle

namespace PointAlg
open Open.HodgeF LibRat Open.RQ

/-- **The last five clauses of AlgCycle5 for a point.** -/
theorem pt_tail (N : Nat) (Z : ZData) (hK : Z.TZ.K = [[0]]) (ht : Z.top = [(([0] : Simp), true)])
    (hd : (Z.TZ.sig [0]).d = 0) :
    (∀ e, e ∈ Z.top → e.1 ∈ Z.TZ.K ∧ e.1.length = 2 * 0 + 1) ∧
    (∀ s, s ∈ Z.TZ.K → s.length = 2 * 0 + 1 → ∃ b, (s, b) ∈ Z.top) ∧
    (∀ s, s ∈ Z.TZ.K → ∃ e, e ∈ Z.top ∧ ∀ v, v ∈ s → v ∈ e.1) ∧
    (∀ e, e ∈ Z.top → ∃ c, PosQ c ∧ ∃ K0, ∀ k, K0 ≤ k → ∃ K, ∀ n, K ≤ n →
      leQ c (let w := (gmul (uM 0) (intNet (Z.TZ.sig e.1) (volForm N 0) k n)).1; if e.2 then w else negQ w)) ∧
    IsCycleN Z.TZ.K (2 * 0) (Z.top.map (fun e => (e.1, if e.2 then oneQ else negQ oneQ))) := by
  rw [hK, ht]
  refine ⟨fun e he => ?_, fun s hs _ => ?_, fun s hs => ?_, fun e he => ?_, ?_⟩
  · rw [PointCycle.mem_single he]
    exact ⟨List.Mem.head _, rfl⟩
  · rw [PointCycle.mem_single hs]
    exact ⟨true, List.Mem.head _⟩
  · rw [PointCycle.mem_single hs]
    exact ⟨(([0] : Simp), true), List.Mem.head _, fun v hv => hv⟩
  · rw [PointCycle.mem_single he]
    refine ⟨oneQ, TriangWLPO.pos1, 0, fun k _ => ⟨0, fun n _ => ?_⟩⟩
    show leQ oneQ (gmul (uM 0) (intNet (Z.TZ.sig [0]) (volForm N 0) k n)).1
    exact PointOrient.orient0_le N _ hd k n
  · show IsCycleN [[0]] 0 [(([0] : Simp), oneQ)]
    exact PointCycle.cycle_pt

/-- **AlgCycle5 for a point from its first three clauses.** -/
theorem pt_alg (N : Nat) (eqs : List CPoly) (Z : ZData) (h1 : ∀ f, f ∈ eqs → f ∈ Z.eqsZ)
    (h2 : ∀ f, f ∈ Z.eqsZ → (∀ c, c ∈ f → CauchyC c.1) ∧ ∃ d, HomogC f d) (h3 : IsTriangS N Z.eqsZ Z.TZ)
    (hK : Z.TZ.K = [[0]]) (ht : Z.top = [(([0] : Simp), true)]) (hd : (Z.TZ.sig [0]).d = 0) :
    AlgCycle5 N eqs 0 Z :=
  ⟨h1, h2, h3, pt_tail N Z hK ht hd⟩

end PointAlg

#print axioms PointAlg.pt_tail
#print axioms PointAlg.pt_alg
