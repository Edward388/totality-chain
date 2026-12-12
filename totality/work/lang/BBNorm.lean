/-
  lang/BBNorm — T49 (O3') (ii'): **B·σ_(−1)(B) = N^k** with N = NormEval.nrm α over the pairs (d, −d).
    conv      (d, a, b) ↦ ((iv d, d), (iv(−d), −d), a, b)   (iv: any choice of first components, e.g. inverses)
    ents_eq   StickBB.ents α qs = PairNorm.ents α (conv qs)
    bb_norm   B·σ_(−1)(B) = (NormEval.nrm α (flat (conv qs)))^k
  With k = ℓ − 2, the pairs over d = 1..(ℓ−1)/2 and N(α) = p: B B̄ = p^(ℓ−2).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.StickBB
import lang.PairNorm

namespace BBNorm

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing

variable (m : Nat) (α : V Int (m + 1)) (iv : Zp m → Zp m)

def conv : List (Zp m × Nat × Nat) → List ((Zp m × Zp m) × (Zp m × Zp m) × Nat × Nat)
  | [] => []
  | q :: qs => ((iv q.1, q.1), (iv ((ring m).mul (StickBB.e m) q.1), (ring m).mul (StickBB.e m) q.1), q.2.1, q.2.2)
      :: conv qs

theorem ents_eq : ∀ qs, StickBB.ents m α qs = PairNorm.ents m α (conv m iv qs)
  | [] => rfl
  | q :: qs => by
    exact congrArg (List.cons _) (ents_eq qs)

/-- **B·σ_(−1)(B) = N^k**. -/
theorem bb_norm (k : Nat) (qs : List (Zp m × Nat × Nat)) (hs : StickBB.Sums m k qs) :
    (gring LibInt.intR m).mul (AbsPair.Bp (gring LibInt.intR m) (StickBB.ents m α qs))
        (StickBB.J m (AbsPair.Bp (gring LibInt.intR m) (StickBB.ents m α qs)))
      = Frobenius.pw (gring LibInt.intR m) (NormEval.nrm m α (PairNorm.flat m (conv m iv qs))) k := by
  rw [StickBB.bb m α k qs hs, NpPow.np_pow, ents_eq m α iv qs, PairNorm.pp_nrm]

end BBNorm

#print axioms BBNorm.ents_eq
#print axioms BBNorm.bb_norm
