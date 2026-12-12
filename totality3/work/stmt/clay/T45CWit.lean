/-
  stmt/clay/T45CWit — non-vacuity of the T45C statement (stmt/clay/YMClay): SU(2) in the form of stmt/clay/GaugeGrp
  is a compact simple gauge group (IsGaugeGrp: group, smooth, simple Lie algebra, connected) and the S3 moment
  functional haarSU2 of T45 is a Haar integral of it (HaarOK).  So the quantifier "for every G" of T45C ranges over a
  non-empty class containing the T45 case.  Lean 4 core only, no axioms.
-/
import stmt.clay.SU2Rot
import stmt.clay.HaarOKSU2
import stmt.clay.YMClay

namespace Open.YangMillsC.T45CWit

open LibRat Open.YangMills Open.YangMillsC

/-- **SU(2) is a gauge group of T45C with a Haar integral** -/
theorem su2_gauge_haar : IsGaugeGrp SU2 ∧ HaarOK SU2 haarSU2 :=
  ⟨SU2Rot.su2_witness.1, HaarOKSU2.haar_ok⟩

/-- the hypotheses of T45C are satisfiable: some G is a gauge group with a Haar integral -/
theorem t45c_nonvacuous : ∃ G : GG, IsGaugeGrp G ∧ ∃ h : MP → Q, HaarOK G h :=
  ⟨SU2, su2_gauge_haar.1, haarSU2, su2_gauge_haar.2⟩

end Open.YangMillsC.T45CWit

#print axioms Open.YangMillsC.T45CWit.su2_gauge_haar
#print axioms Open.YangMillsC.T45CWit.t45c_nonvacuous
