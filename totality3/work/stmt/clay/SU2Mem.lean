/-
  stmt/clay/SU2Mem — T45C-b, first pieces: SU(2) in the gauge-group form of stmt/clay/GaugeGrp.
  su2_one: every equation of SU2 (unitarity and det = 1) vanishes at the identity matrix (kernel evaluation).
  Lean 4 core only, no axioms.
-/
import stmt.clay.GaugeGrp

namespace Open.YangMillsC.SU2Mem

open LibRat Open.YangMills Open.YangMillsC

/-- a property of every member of a list, from the conjunction AllL -/
theorem allL_mem {α : Type} (P : α → Prop) : ∀ l : List α, AllL P l → ∀ x, x ∈ l → P x
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h0, _⟩, _, .head _ => h0
  | _ :: l, ⟨_, h1⟩, x, .tail _ h => allL_mem P l h1 x h

/-- the identity matrix satisfies every equation of SU(2) -/
theorem su2_one : ∀ f, f ∈ SU2.all →
    evP (fun v => (evP (fun _ => zeroQ) ((sMat SU2.N cmOne) v))) f = zeroQ :=
  allL_mem _ SU2.all ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

end Open.YangMillsC.SU2Mem

#print axioms Open.YangMillsC.SU2Mem.allL_mem
#print axioms Open.YangMillsC.SU2Mem.su2_one
