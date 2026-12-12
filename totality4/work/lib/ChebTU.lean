/-
  lib/ChebTU.lean — T46 shared library: two more identities between Chebyshev polynomials of the first and
  second kind, coefficientwise, over any commutative ring:
    two_T        2 T_(k+2) ≡ U_(k+2) - U_k
    usum_last    Σ_(k ≤ N) U_(d+2k) ≡ Σ_(k < N) U_(d+2k) + U_(d+2N)
    tu_double    2 T_(n+1) U_n ≡ U_(2n+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebCG
import lib.ChebDer

namespace LibChebTU
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibChebPoly LibChebU LibChebCG
  LibChebDer

variable {R : Type} (K : CRing R)

/-- **2 T_(k+2) ≡ U_(k+2) − U_k.** -/
theorem two_T (k : Nat) : CEq K (mulC K (two K) (chT K (k + 2))) (addP K (chU K (k + 2)) (mulC K (K.neg K.one) (chU K k))) :=
  fun j => by
    rw [cf_mulC, cf_addP, cf_mulC]
    cases j with
    | zero => rw [tu_cf0 K (k + 1), cf_U2_zero]; unfold two; lib_ring
    | succ j =>
      rw [tu_cfs K (k + 1) j, cf_U2_succ]; unfold two; lib_ring

theorem usum_last : ∀ (N d : Nat), CEq K (usum K d (N + 1)) (addP K (usum K d N) (chU K (d + 2 * N)))
  | 0, d => fun j => by
    show cf K (addP K (chU K d) []) j = cf K (addP K [] (chU K (d + 2 * 0))) j
    rw [cf_addP, cf_addP, show d + 2 * 0 = d by lib_nat]
    show K.add (cf K (chU K d) j) K.zero = K.add K.zero (cf K (chU K d) j); lib_ring
  | N + 1, d => fun j => by
    rw [cf_usum, usum_last N (d + 2) j, cf_addP, cf_addP, cf_usum, show d + 2 + 2 * N = d + 2 * (N + 1) by lib_nat]
    show K.add (cf K (chU K d) j) (K.add (cf K (usum K (d + 2) N) j) (cf K (chU K (d + 2 * (N + 1))) j))
      = K.add (K.add (cf K (chU K d) j) (cf K (usum K (d + 2) N) j)) (cf K (chU K (d + 2 * (N + 1))) j)
    lib_ring

/-- **2 T_(n+1) U_n ≡ U_(2n+1).** -/
theorem tu_double : ∀ n : Nat, CEq K (mulC K (two K) (mulP K (chT K (n + 1)) (chU K n))) (chU K (2 * n + 1))
  | 0 => fun j => by
    rw [cf_mulC]
    show K.mul (two K) (cf K (mulP K [K.zero, K.one] [K.one]) j) = cf K [K.zero, two K] j
    rcases j with _ | _ | j
    · rw [cf_mul_x0]; show K.mul (two K) K.zero = K.zero; lib_ring
    · rw [cf_mul_xs]; show K.mul (two K) K.one = two K; lib_ring
    · rw [cf_mul_xs]; show K.mul (two K) K.zero = K.zero; lib_ring
  | n + 1 => fun j => by
    rw [cf_mulC, ← cf_mulP_mulC,
      cf_mulP_congr K _ (addP K (chU K (n + 2)) (mulC K (K.neg K.one) (chU K n))) (chU K (n + 1)) (chU K (n + 1))
        (two_T K n) (fun _ => rfl) j,
      cf_mulP_addP_l, cf_mulP_mulC, LibResMulFirstAll.cf_mulP_comm K (chU K (n + 2)),
      show n + 2 = n + 1 + 1 from rfl, cg_sum K (n + 1) 1 j, show n + 1 = n + 1 from rfl, cg_sum K n 1 j,
      usum_last K (n + 1) 1 j, cf_addP, show 1 + 2 * (n + 1) = 2 * (n + 1) + 1 by lib_nat]
    lib_ring

theorem demo_tu : (List.range 8).map (cf LibInt.intR (LibPoly.mulC LibInt.intR 2 (mulP LibInt.intR (chT LibInt.intR 4) (chU LibInt.intR 3))))
    = (List.range 8).map (cf LibInt.intR (chU LibInt.intR 7)) := by decide

end LibChebTU

#print axioms LibChebTU.two_T
#print axioms LibChebTU.usum_last
#print axioms LibChebTU.tu_double
#print axioms LibChebTU.demo_tu
