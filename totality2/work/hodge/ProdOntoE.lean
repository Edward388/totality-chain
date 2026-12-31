/-
  hodge/ProdOntoE.lean — HODGE goal HC-T1d-2c-7c4 (the onto clause of the product triangulation, all charts): a
  point z = (z0, z1, z2, z3) of C^4 with Cauchy coordinates, one of them bounded away from 0, on the quadric
  z2 z1 = z0 z3 (in the limit) makes angle at most 4 (e1 + e1) with a value of the product map at a simplex of
  prodK (onto_all). The nonzero coordinate picks the chart: hodge/ProdOntoC.onto_c0 and
  hodge/ProdOntoD.onto_c1, onto_c2, onto_c3.
    onto_all
  Lean 4 core plus hodge/ProdOntoD. Proofs by hand.
-/
import hodge.ProdOntoD

namespace ProdOntoE
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap StairC StairGrp StairWt ProdOct ProdMap SegreP ProdHit

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The onto clause of the product triangulation: every chart.** -/
theorem onto_all (z0 z1 z2 z3 : CR) (c0 : CauchyC z0) (c1 : CauchyC z1) (c2 : CauchyC z2) (c3 : CauchyC z3)
    (hnz : ∃ c, c ∈ [z0, z1, z2, z3] ∧ NeZeroC c)
    (hq : EqC (fun n => gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) zeroC) (e1 : Q) (pe1 : PosQ e1) :
    ∃ (cc : Simp) (u : List Q), cc ∈ prodK ∧ allNN u ∧ ratPos.nn (A ratR.one (N (sumL u))) ∧
      AngleLe [z0, z1, z2, z3] (prodSig cc u) (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (addQ e1 e1)) := by
  obtain ⟨c, hm, ε, pε, N0, h0⟩ := hnz
  cases hm with
  | head => exact ProdOntoC.onto_c0 z0 z1 z2 z3 c0 c1 c2 ε pε N0 h0 hq e1 pe1
  | tail _ h1 =>
    cases h1 with
    | head => exact ProdOntoD.onto_c1 z0 z1 z2 z3 c0 c1 c2 c3 ε pε N0 h0 hq e1 pe1
    | tail _ h2 =>
      cases h2 with
      | head => exact ProdOntoD.onto_c2 z0 z1 z2 z3 c0 c1 c2 c3 ε pε N0 h0 hq e1 pe1
      | tail _ h3 =>
        cases h3 with
        | head => exact ProdOntoD.onto_c3 z0 z1 z2 z3 c0 c1 c2 c3 ε pε N0 h0 hq e1 pe1
        | tail _ h4 => cases h4

end ProdOntoE

#print axioms ProdOntoE.onto_all
