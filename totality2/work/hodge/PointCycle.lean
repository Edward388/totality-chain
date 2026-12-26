/-
  hodge/PointCycle.lean — HODGE cell HB-0 (degree 0 of HodgeConjR5): the one-vertex complex [[0]] and its top chain.
    complex_pt    IsComplex [[0]]
    chain_pt      the signed top chain of a point with sign + is [([0], 1)]
    cycle_pt      IsCycleN [[0]] 0 [([0], 1)]: its boundary [([], 1)] has coefficient 0 on every nonempty simplex
  Lean 4 core plus stmt/hodgef/CycleN. Proofs by hand.
-/
import stmt.hodgef.CycleN

namespace PointCycle
open Open.HodgeF LibRat Open.RQ

theorem two_not_le_one (h : 2 ≤ 1) : False := Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)

theorem mem_single {α : Type} {a x : α} (h : x ∈ [a]) : x = a := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

theorem complex_pt : IsComplex [[0]] := by
  refine ⟨fun s hs => ?_, fun s hs i _ h2 => ?_⟩
  · rw [mem_single hs]
    exact ⟨(fun h => nomatch h), trivial⟩
  · rw [mem_single hs] at h2
    exact (two_not_le_one h2).elim

theorem chain_pt :
    ([(([0] : Simp), true)].map (fun e => (e.1, if e.2 then oneQ else negQ oneQ))) = [(([0] : Simp), oneQ)] := rfl

theorem bd_pt : bd [(([0] : Simp), oneQ)] = [(([] : Simp), oneQ)] := rfl

theorem cycle_pt : IsCycleN [[0]] 0 [(([0] : Simp), oneQ)] := by
  refine ⟨fun e he => ?_, fun s hs => ?_⟩
  · rw [mem_single he]
    exact ⟨List.Mem.head _, rfl⟩
  · rw [bd_pt]
    show (if ([] : Simp) = s then addQ zeroQ oneQ else zeroQ) = zeroQ
    split
    · rename_i h
      exact (hs h.symm).elim
    · rfl

end PointCycle

#print axioms PointCycle.two_not_le_one
#print axioms PointCycle.mem_single
#print axioms PointCycle.complex_pt
#print axioms PointCycle.chain_pt
#print axioms PointCycle.bd_pt
#print axioms PointCycle.cycle_pt
