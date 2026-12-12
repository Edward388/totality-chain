/-
  lib/Sym2Satake.lean — T46 shared library, cycle 454 (G118): power sums of the symmetric-square Satake polynomial.

  any commutative ring, A 2×2 (t = tr A, d = det A, u = t² − d), 3×3 companion matrix coefficients c₂ = −u, c₁ = d u, c₀ = −d³
  (x³ + c₂x² + c₁x + c₀ = reversed 1 − ux + dux² − d³x³ = Sym2Euler):
    p1 / p2 / p3   tr C^k (column-wise, PowSumRec.ptr) via Newton: p₁ = u, p₂ = u² − 2du, p₃ = u³ − 3du² + 3d³
    match_k        tr C^k = tr (Sym²A)^k for k = 1, 2, 3
  (NewtonGen.newton (n = 2) + Sym2.tr_s2 / tr_s2_pow + Trace2.tr_pow.)
  Lean 4 core only, no axioms.
-/
import lib.EulerSum

namespace LibSym2Satake
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPowSumRec

variable {R : Type} (K : CRing R) (c : Nat → R) (u d : R)
  (h2 : c 2 = K.neg u) (h1 : c 1 = K.mul d u) (h0 : c 0 = K.neg (K.mul (K.mul d d) d))

include h2 in
theorem p1 : ptr K c 2 1 = u := by
  have h := LibNewtonGen.newton K c 2 0
  have h' : K.add (K.add (ptr K c 2 1) K.zero) (K.mul (K.add K.one K.zero) (c 2)) = K.zero := h
  rw [h2] at h'
  rw [show ptr K c 2 1 = K.add (K.add (K.add (ptr K c 2 1) K.zero) (K.mul (K.add K.one K.zero) (K.neg u))) u by lib_ring, h']
  lib_ring

include h2 h1 in
theorem p2 : ptr K c 2 2 = K.add (K.mul u u) (K.neg (K.mul (K.add K.one K.one) (K.mul d u))) := by
  have h := LibNewtonGen.newton K c 1 1
  have h' : K.add (K.add (ptr K c 2 2) (K.add (K.mul (c 2) (ptr K c 2 1)) K.zero)) (K.mul (K.add K.one (K.add K.one K.zero)) (c 1)) = K.zero := h
  rw [h2, h1, p1 K c u h2] at h'
  rw [show ptr K c 2 2 = K.add (K.add (K.add (ptr K c 2 2) (K.add (K.mul (K.neg u) u) K.zero)) (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul d u)))
      (K.neg (K.add (K.add (K.mul (K.neg u) u) K.zero) (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul d u)))) by lib_ring, h']
  lib_ring

include h2 h1 h0 in
theorem p3 : ptr K c 2 3
    = K.add (K.add (K.mul (K.mul u u) u) (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul d (K.mul u u)))))
        (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul d d) d)) := by
  have h := LibNewtonGen.newton K c 0 2
  have h' : K.add (K.add (ptr K c 2 3) (K.add (K.mul (c 1) (ptr K c 2 1)) (K.add (K.mul (c 2) (ptr K c 2 2)) K.zero)))
      (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (c 0)) = K.zero := h
  rw [h2, h1, h0, p1 K c u h2, p2 K c u d h2 h1] at h'
  generalize ptr K c 2 3 = P at h' ⊢
  have e : P = K.add (K.add (K.add P (K.add (K.mul (K.mul d u) u) (K.add (K.mul (K.neg u)
      (K.add (K.mul u u) (K.neg (K.mul (K.add K.one K.one) (K.mul d u))))) K.zero)))
      (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.neg (K.mul (K.mul d d) d))))
      (K.neg (K.add (K.add (K.mul (K.mul d u) u) (K.add (K.mul (K.neg u)
      (K.add (K.mul u u) (K.neg (K.mul (K.add K.one K.one) (K.mul d u))))) K.zero))
      (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.neg (K.mul (K.mul d d) d))))) := by lib_ring
  rw [e, h']; lib_ring

/-- **tr C^k = tr (Sym²A)^k for k = 1, 2, 3** (c are the Sym² Satake coefficients). -/
theorem match_k (A : Nat → Nat → R) (c : Nat → R)
    (h2 : c 2 = K.neg (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))
    (h1 : c 1 = K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))
      (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))
    (h0 : c 0 = K.neg (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))
      (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))
    (k : Nat) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    ptr K c 2 k = trace (toSemi K) 3 (mpow (toSemi K) 3 (LibSym2.s2 K A) k) := by
  generalize ht : K.add (A 0 0) (A 1 1) = t at h2 h1 h0
  generalize hdd : K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))) = d at h2 h1 h0
  have hdet : det K 2 A = d := by rw [det_two]; exact hdd
  cases k with
  | zero => exact absurd hk1 (Nat.not_succ_le_zero 0)
  | succ k' =>
    rw [LibSym2.tr_s2_pow, LibTrace2.tr_pow, hdet, ht, hdd]
    cases k' with
    | zero =>
      rw [p1 K c _ h2]; show _ = K.add (K.mul t t) (K.neg (K.mul K.one d)); lib_ring
    | succ k'' =>
      cases k'' with
      | zero =>
        rw [p2 K c _ d h2 h1]
        show _ = K.add (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))
          (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul (K.mul K.one d) d))
        lib_ring
      | succ k3 =>
        cases k3 with
        | zero =>
          rw [p3 K c _ d h2 h1 h0]
          show _ = K.add (K.mul (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))
            (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t))))
            (K.neg (K.mul (K.mul (K.mul K.one d) d) d))
          lib_ring
        | succ k4 => exact absurd hk3 (fun h => Nat.not_succ_le_zero k4
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))

end LibSym2Satake

#print axioms LibSym2Satake.p1
#print axioms LibSym2Satake.p2
#print axioms LibSym2Satake.p3
#print axioms LibSym2Satake.match_k
