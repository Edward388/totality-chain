/-
  lib/RootRec.lean — T46 shared library, cycle 423 (G89): recurrence for power sums of roots (without matrices).

  any commutative ring, r_0, …, r_{N−1} all roots of p(x) = x^{n+1} + Σ_{k≤n} c_k x^k (not necessarily distinct):
    one_root    p(r) = 0 ⇒ r^{m+n+1} + Σ_k c_k r^{m+k} = 0
    root_rec    P_{m+n+1} + Σ_{k≤n} c_k P_{m+k} = 0,   P_j = Σ_{i<N} r_i^j
  (PowSumRec.psum_rec is the tr C^k version; for distinct roots RootNewton.ptr_roots shows both give the same sequence.)
  Lean 4 core only, no axioms.
-/
import lib.RootNewton

namespace LibRootRec
open DetChain LibRing LibSum LibSemi LibLegSum

variable {R : Type} (K : CRing R) (c : Nat → R) (n : Nat)

theorem one_root (x : R)
    (hx : K.add (pw K x (n + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K x l)) (rng (n + 1))) = K.zero) (m : Nat) :
    K.add (pw K x (m + n + 1)) (sum (toSemi K) (fun k => K.mul (c k) (pw K x (m + k))) (rng (n + 1))) = K.zero := by
  have e1 : pw K x (m + n + 1) = K.mul (pw K x m) (pw K x (n + 1)) := LibFinFourier.pw_add_r K x m (n + 1)
  have e2 : sum (toSemi K) (fun k => K.mul (c k) (pw K x (m + k))) (rng (n + 1))
      = K.mul (pw K x m) (sum (toSemi K) (fun l => K.mul (c l) (pw K x l)) (rng (n + 1))) := by
    refine Eq.trans ?_ (mul_sum (toSemi K) (pw K x m) _ (rng (n + 1))).symm
    exact sum_ext (toSemi K) _ _ (fun k => by
      rw [LibFinFourier.pw_add_r K x m k]
      show K.mul (c k) (K.mul (pw K x m) (pw K x k)) = K.mul (pw K x m) (K.mul (c k) (pw K x k)); lib_ring) _
  rw [e1, e2, show K.add (K.mul (pw K x m) (pw K x (n + 1))) (K.mul (pw K x m) (sum (toSemi K) (fun l => K.mul (c l) (pw K x l)) (rng (n + 1))))
      = K.mul (pw K x m) (K.add (pw K x (n + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K x l)) (rng (n + 1)))) by lib_ring, hx]
  lib_ring

/-- **P_{m+n+1} + Σ_k c_k P_{m+k} = 0.** -/
theorem root_rec (N : Nat) (r : Nat → R)
    (hroot : ∀ i, i < N → K.add (pw K (r i) (n + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K (r i) l)) (rng (n + 1))) = K.zero)
    (m : Nat) :
    K.add (sum (toSemi K) (fun i => pw K (r i) (m + n + 1)) (rng N))
      (sum (toSemi K) (fun k => K.mul (c k) (sum (toSemi K) (fun i => pw K (r i) (m + k)) (rng N))) (rng (n + 1))) = K.zero := by
  have hs : sum (toSemi K) (fun k => K.mul (c k) (sum (toSemi K) (fun i => pw K (r i) (m + k)) (rng N))) (rng (n + 1))
      = sum (toSemi K) (fun i => sum (toSemi K) (fun k => K.mul (c k) (pw K (r i) (m + k))) (rng (n + 1))) (rng N) := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun k => sum (toSemi K) (fun i => K.mul (c k) (pw K (r i) (m + k))) (rng N))
      (fun k => mul_sum (toSemi K) _ _ _) _) ?_
    exact sum_swap (toSemi K) _ _ _
  rw [hs]
  refine Eq.trans (sum_add (toSemi K) _ _ _).symm ?_
  refine Eq.trans (sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng N) (fun i hi =>
    one_root K c n (r i) (hroot i (LibBinom.mem_rng hi)) m)) ?_
  exact sum_zero (toSemi K) _

end LibRootRec

#print axioms LibRootRec.one_root
#print axioms LibRootRec.root_rec
