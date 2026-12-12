/-
  lang/Sym2Count — T43, cycle 133: the Sym² (GL3) local factor of the CM form of y² = x³ − x at every odd prime, from point
  counts over 𝔽_p and 𝔽_{p²}.

  With a_p = −S(𝔽_p), A = a(𝔽_{p²}) = −S(𝔽_{p²}) and d = p, the Sym² Satake polynomial cLift(a_p, p) (Sym2Local) is
      1 − (A + p) X + p (A + p) X² − p³ X³ = (1 − pX)(1 − A X + p² X²),
  i.e. L_p(Sym² E, s) = ζ_p(s − 1) · L(E/𝔽_{p²}, 2s) locally: the GL3 lift at p is read off from #E(𝔽_p) and #E(𝔽_{p²})
  (EveryPrime: A = a_p² − 2p).
    sym2_count   the three coefficients

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.EveryPrime
import lang.Sym2Local

namespace Sym2Count

open FTAChain ZMod YMChain FiniteRecChain LibInt

theorem sym2_count (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1)) (n : Zp (2 * k + 1 + 1))
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) :
    Sym2Local.cLift LibInt.intR (-sumK LibInt.intR (fun x => QChar.chi k (CMInert.cub (ring (2 * k + 1 + 1)) x)) (ConicSum.L k)) (Int.ofNat (2 * k + 1 + 1 + 1)) 1 = -((-sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq k hpr n hn) (FinSign.f (Fq2Inst.ffq k hpr n hn) x)) (Fq2Inst.ffq k hpr n hn).els) + Int.ofNat (2 * k + 1 + 1 + 1)) ∧
    Sym2Local.cLift LibInt.intR (-sumK LibInt.intR (fun x => QChar.chi k (CMInert.cub (ring (2 * k + 1 + 1)) x)) (ConicSum.L k)) (Int.ofNat (2 * k + 1 + 1 + 1)) 2 = Int.ofNat (2 * k + 1 + 1 + 1) * ((-sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq k hpr n hn) (FinSign.f (Fq2Inst.ffq k hpr n hn) x)) (Fq2Inst.ffq k hpr n hn).els) + Int.ofNat (2 * k + 1 + 1 + 1)) ∧
    Sym2Local.cLift LibInt.intR (-sumK LibInt.intR (fun x => QChar.chi k (CMInert.cub (ring (2 * k + 1 + 1)) x)) (ConicSum.L k)) (Int.ofNat (2 * k + 1 + 1 + 1)) 3 = -(Int.ofNat (2 * k + 1 + 1 + 1) * Int.ofNat (2 * k + 1 + 1 + 1) * Int.ofNat (2 * k + 1 + 1 + 1)) := by
  have h := EveryPrime.every_prime k hpr n hn
  generalize sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq k hpr n hn) (FinSign.f (Fq2Inst.ffq k hpr n hn) x)) (Fq2Inst.ffq k hpr n hn).els = T2 at h ⊢
  generalize sumK LibInt.intR (fun x => QChar.chi k (CMInert.cub (ring (2 * k + 1 + 1)) x)) (ConicSum.L k) = T1 at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · show -((-T1) * (-T1) + -(Int.ofNat (2 * k + 1 + 1 + 1))) = _
    rw [h]; lib_int
  · show Int.ofNat (2 * k + 1 + 1 + 1) * ((-T1) * (-T1) + -(Int.ofNat (2 * k + 1 + 1 + 1))) = _
    rw [h]; lib_int
  · show -(Int.ofNat (2 * k + 1 + 1 + 1) * Int.ofNat (2 * k + 1 + 1 + 1) * Int.ofNat (2 * k + 1 + 1 + 1)) = _
    rfl

end Sym2Count

#print axioms Sym2Count.sym2_count
