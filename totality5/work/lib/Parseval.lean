/-
  lib/Parseval.lean — T46 shared library, cycle 367 (G43): Parseval for the finite Fourier transform (bilinear).

  Integral domain L, ζ of order N, ζζ' = 1,  f̂(j) = Σ_{k<N} f(k)(ζ^j)^k,  ǧ(j) = Σ_{m<N} g(m)(ζ'^j)^m:
    parseval      Σ_{j<N} f̂(j) ǧ(j) = N Σ_{k<N} f(k) g(k)
  Lean 4 core only, no axioms.
-/
import lib.LagrangeId

namespace LibParseval
open DetChain LibRing LibSum LibSemi LibLegSum LibOrd LibFinFourier

variable {L : Type} (K : CRing L) (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L}
  (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

def hat (z : L) (f : Nat → L) (N j : Nat) : L := sum (toSemi K) (fun k => K.mul (f k) (pw K (pw K z j) k)) (rng N)

include hK h10 hz hzz in
/-- **Σ_j f̂(j) ǧ(j) = N Σ_k f(k) g(k).** -/
theorem parseval (f g : Nat → L) :
    sum (toSemi K) (fun j => K.mul (hat K ζ f N j) (hat K ζ' g N j)) (rng N)
      = K.mul (castN K N) (sum (toSemi K) (fun k => K.mul (f k) (g k)) (rng N)) := by
  -- rewrite the inner part as a double sum over k, m
  have e1 : ∀ j, K.mul (hat K ζ f N j) (hat K ζ' g N j)
      = sum (toSemi K) (fun k => sum (toSemi K) (fun m =>
          K.mul (K.mul (f k) (g m)) (pw K (K.mul (pw K ζ k) (pw K ζ' m)) j)) (rng N)) (rng N) := by
    intro j
    unfold hat
    refine Eq.trans (sum_mul (toSemi K) _ _ _) ?_
    apply sum_ext (toSemi K); intro k
    refine Eq.trans (mul_sum (toSemi K) _ _ _) ?_
    apply sum_ext (toSemi K); intro m
    show K.mul (K.mul (f k) (pw K (pw K ζ j) k)) (K.mul (g m) (pw K (pw K ζ' j) m)) = _
    rw [LibCentralBinom2.pw_mul, LibCharFF.pw_swap K ζ j k, LibCharFF.pw_swap K ζ' j m]; lib_ring
  rw [sum_ext (toSemi K) _ _ e1, sum_swap (toSemi K)]
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  apply sum_ext_mem (toSemi K); intro k hk
  rw [sum_swap (toSemi K)]
  rw [sum_ext_mem (toSemi K) _ (fun m => K.mul (indK (toSemi K) (decide (m = k))) (K.mul (castN K N) (K.mul (f k) (g m)))) (rng N)
    (fun m hm => by
      refine Eq.trans (mul_sum (toSemi K) _ _ _).symm ?_
      rw [orth K hK h10 hz hzz (LibBinom.mem_rng hk) (LibBinom.mem_rng hm)]
      cases Nat.decEq m k with
      | isTrue e => rw [e, decide_eq_true rfl]; show K.mul _ (K.mul K.one _) = K.mul K.one _; lib_ring
      | isFalse e => rw [decide_eq_false e, decide_eq_false (fun h => e h.symm)]; show K.mul _ (K.mul K.zero _) = K.mul K.zero _; lib_ring)]
  exact LibDetKernel.pick_rng K N k (LibBinom.mem_rng hk) (fun m => K.mul (castN K N) (K.mul (f k) (g m)))

end LibParseval

#print axioms LibParseval.parseval
