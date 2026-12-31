/-
  lib/RootNewton.lean — T46 shared library, cycle 422 (G87): Newton identities for power sums of roots.

  field, r_0, …, r_n distinct roots of p (p(x) = x^{n+1} + Σ c_i x^i), P_k = Σ_{i≤n} r_i^k:
    ptr_roots     tr C^k (column-wise) = P_k
    vieta_cn      Σ_i r_i = −c_n
    root_newton   n = d + e:  P_{e+1} + Σ_{r<e} c_{d+r+1} P_{r+1} + (e+1) c_d = 0
  (RootPsum.tr_roots + PowTrace.ptr_trace + NewtonGen.newton.)
  Lean 4 core only, no axioms.
-/
import lib.RootProd

namespace LibRootNewton
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion

variable {R : Type} (K : CRing R) (c : Nat → R) (n : Nat) (r : Nat → R)
  (hroot : ∀ i, i < n + 1 → K.add (pw K (r i) (n + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K (r i) l)) (rng (n + 1))) = K.zero)
  (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
  (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j)

include hroot hK h10 hinv hdist in
theorem ptr_roots (k : Nat) : LibPowSumRec.ptr K c n k = sum (toSemi K) (fun i => pw K (r i) k) (rng (n + 1)) := by
  rw [LibPowTrace.ptr_trace]; exact LibRootPsum.tr_roots K c n r hroot hK h10 hinv hdist k

include hroot hK h10 hinv hdist in
/-- **Σ_i r_i = −c_n.** -/
theorem vieta_cn : sum (toSemi K) (fun i => r i) (rng (n + 1)) = K.neg (c n) := by
  rw [← LibPsum2.ptr_one K c n, ptr_roots K c n r hroot hK h10 hinv hdist 1]
  exact sum_ext (toSemi K) _ _ (fun i => by show r i = K.mul K.one (r i); lib_ring) _

/-- **Newton identities for roots** (n = d + e). -/
theorem root_newton (d e : Nat) (r : Nat → R)
    (hroot : ∀ i, i < d + e + 1 → K.add (pw K (r i) (d + e + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K (r i) l)) (rng (d + e + 1))) = K.zero)
    (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (hdist : ∀ i j, i < d + e + 1 → j < d + e + 1 → i ≠ j → r i ≠ r j) :
    K.add (K.add (sum (toSemi K) (fun i => pw K (r i) (e + 1)) (rng (d + e + 1)))
      (sum (toSemi K) (fun s => K.mul (c (d + (s + 1))) (sum (toSemi K) (fun i => pw K (r i) (s + 1)) (rng (d + e + 1)))) (rng e)))
      (K.mul (castN K (e + 1)) (c d)) = K.zero := by
  have h := LibNewtonGen.newton K c d e
  rw [ptr_roots K c (d + e) r hroot hK h10 hinv hdist,
    sum_ext (toSemi K) (fun s => K.mul (c (d + (s + 1))) (LibPowSumRec.ptr K c (d + e) (s + 1)))
      (fun s => K.mul (c (d + (s + 1))) (sum (toSemi K) (fun i => pw K (r i) (s + 1)) (rng (d + e + 1))))
      (fun s => by rw [ptr_roots K c (d + e) r hroot hK h10 hinv hdist])] at h
  exact h

end LibRootNewton

#print axioms LibRootNewton.vieta_cn
#print axioms LibRootNewton.root_newton

#print axioms LibRootNewton.ptr_roots
