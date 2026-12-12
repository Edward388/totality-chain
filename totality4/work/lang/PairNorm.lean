/-
  lang/PairNorm — T49 (O3') (ii'): **the product of the pairs σ_a α · σ_b α is the norm product** of NormEval.
  For a list of entries (σ_(a_i) α, σ_(b_i) α, ·, ·) and inverse data (c_i, a_i), (c'_i, b_i):
    flat     [(c_1, a_1), (c'_1, b_1), (c_2, a_2), …]
    pp_nrm   NpPow.Pp (entries) = NormEval.nrm α (flat)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.NpPow
import lang.NormEval

namespace PairNorm

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing

variable (m : Nat) (α : V Int (m + 1))

/-- entries from (a, b, c, c', i, j): (σ_a α, σ_b α, i, j). -/
def ents : List ((Zp m × Zp m) × (Zp m × Zp m) × Nat × Nat) → List (V Int (m + 1) × V Int (m + 1) × Nat × Nat)
  | [] => []
  | q :: qs => (CycGal.gsig LibInt.intR m q.1.2 α, CycGal.gsig LibInt.intR m q.2.1.2 α, q.2.2.1, q.2.2.2) :: ents qs

def flat : List ((Zp m × Zp m) × (Zp m × Zp m) × Nat × Nat) → List (Zp m × Zp m)
  | [] => []
  | q :: qs => q.1 :: q.2.1 :: flat qs

theorem pp_nrm : ∀ qs, NpPow.Pp (gring LibInt.intR m) (ents m α qs) = NormEval.nrm m α (flat m qs)
  | [] => rfl
  | q :: qs => by
    show (gring LibInt.intR m).mul
        ((gring LibInt.intR m).mul (CycGal.gsig LibInt.intR m q.1.2 α) (CycGal.gsig LibInt.intR m q.2.1.2 α))
        (NpPow.Pp (gring LibInt.intR m) (ents m α qs))
      = (gring LibInt.intR m).mul (CycGal.gsig LibInt.intR m q.1.2 α)
        ((gring LibInt.intR m).mul (CycGal.gsig LibInt.intR m q.2.1.2 α) (NormEval.nrm m α (flat m qs)))
    rw [pp_nrm qs]
    generalize CycGal.gsig LibInt.intR m q.1.2 α = X
    generalize CycGal.gsig LibInt.intR m q.2.1.2 α = Y
    generalize NormEval.nrm m α (flat m qs) = Z
    lib_ring

end PairNorm

#print axioms PairNorm.pp_nrm
