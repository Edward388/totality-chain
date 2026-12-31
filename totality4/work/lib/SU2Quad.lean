/-
  lib/SU2Quad.lean — T46 shared library: the level-k S-matrix weights s_0(j)^2 at the points t_j = q^j + q'^j form
  an exact (Gauss-type) quadrature for the SU(2) Haar moments up to degree 2k + 1.
  Setting: domain, q q' = 1, q a primitive N-th root of unity, N = 2k + 4 (as in lib/SU2VerlindeGen).
    quad_exact     m ≤ 2k + 1 -> Σ_(j<N) s_0(j)^2 t_j^m = −2N Bf(m, 0)        (Bf(2i, 0) = Catalan numbers)
    quad_defect    Σ_(j<N) s_0(j)^2 t_j^(2k+2) − 2N = −2N Bf(2k + 2, 0)        (first degree where it fails, by exactly one)
    quad_odd       Σ_(j<N) s_0(j)^2 t_j^(2i+1) = 0
    quad_two       k ≥ 1 -> Σ_(j<N) s_0(j)^2 t_j^2 = −2N
    quad_poly      M ≤ 2k + 2 -> Σ_j s_0(j)^2 Σ_(i<M) c_i t_j^i = −2N Σ_(i<M) c_i Bf(i, 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2WalkSpec
import lib.SU2WalkReflect

namespace LibSU2Quad
open DetChain LibRing LibCharOrth LibSU2SMatrix LibSU2VerlindeInv LibSU2Walks LibSU2WalkProps LibSU2WalkSpec
  LibSU2WalkReflect LibSatoTateExp

variable {R : Type} (K : CRing R)

theorem W_eq_Bf0 (k m : Nat) (hm : m ≤ k + k + 1) : W k m 0 = Bf m 0 := by
  have h := walk_reflect0 k m (Nat.le_succ_of_le hm)
  rw [Bf_far m (k + k + 2) (Nat.lt_succ_of_le hm)] at h
  exact h

/-- **Exact quadrature: Σ_(j<N) s_0(j)^2 t_j^m = −2N Bf(m, 0) for m ≤ 2k + 1.** -/
theorem quad_exact (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (m : Nat) (hm : m ≤ k + k + 1) :
    sS K (fun j => K.mul (sv K q q' 0 j) (K.mul (sv K q q' 0 j) (pw K (tp K q q' j) m))) N
      = K.mul (castN K (Bf m 0)) (K.neg (K.add (castN K N) (castN K N))) := by
  rw [closed_walks K hK q q' hq N k hNk hP hN m, W_eq_Bf0 k m hm]

/-- **The defect at degree 2k + 2.** -/
theorem quad_defect (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) :
    K.add (sS K (fun j => K.mul (sv K q q' 0 j) (K.mul (sv K q q' 0 j) (pw K (tp K q q' j) (k + k + 2)))) N)
        (K.neg (K.add (castN K N) (castN K N)))
      = K.mul (castN K (Bf (k + k + 2) 0)) (K.neg (K.add (castN K N) (castN K N))) := by
  rw [closed_walks K hK q q' hq N k hNk hP hN, ← walk_top k]
  show _ = K.mul (K.add K.one (castN K (W k (k + k + 2) 0))) _
  generalize castN K (W k (k + k + 2) 0) = w; generalize K.neg (K.add (castN K N) (castN K N)) = c; lib_ring

/-- **Odd moments vanish.** -/
theorem quad_odd (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (i : Nat) :
    sS K (fun j => K.mul (sv K q q' 0 j) (K.mul (sv K q q' 0 j) (pw K (tp K q q' j) (2 * i + 1)))) N = K.zero := by
  rw [closed_walks K hK q q' hq N k hNk hP hN, W_parity k (2 * i + 1) 0 i rfl]
  show K.mul K.zero _ = K.zero
  generalize K.neg (K.add (castN K N) (castN K N)) = c; lib_ring

/-- **Second moment: Σ_(j<N) s_0(j)^2 t_j^2 = −2N for k ≥ 1.** -/
theorem quad_two (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + 1 + (k + 1) + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) :
    sS K (fun j => K.mul (sv K q q' 0 j) (K.mul (sv K q q' 0 j) (pw K (tp K q q' j) 2))) N
      = K.neg (K.add (castN K N) (castN K N)) := by
  rw [quad_exact K hK q q' hq N (k + 1) hNk hP hN 2
    (by rw [show k + 1 + (k + 1) + 1 = 2 + (k + k + 1) by lib_nat]; exact Nat.le_add_right 2 _)]
  show K.mul (K.add K.one K.zero) _ = _
  generalize K.neg (K.add (castN K N) (castN K N)) = c; lib_ring

theorem sS_mul_right (a : R) (f : Nat → R) (N : Nat) : sS K (fun j => K.mul (f j) a) N = K.mul (sS K f N) a := by
  rw [sS_congr K _ (fun j => K.mul a (f j)) (fun j => by generalize f j = x; lib_ring) N, sS_mul_left]
  generalize sS K f N = S; lib_ring

/-- **Polynomials of degree < 2k + 2 are integrated exactly.** -/
theorem quad_poly (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (c : Nat → R) (M : Nat) (hM : M ≤ k + k + 2) :
    sS K (fun j => K.mul (sv K q q' 0 j) (K.mul (sv K q q' 0 j) (sS K (fun i => K.mul (c i) (pw K (tp K q q' j) i)) M))) N
      = K.mul (sS K (fun i => K.mul (c i) (castN K (Bf i 0))) M) (K.neg (K.add (castN K N) (castN K N))) := by
  rw [sS_congr K _ (fun j => sS K (fun i => K.mul (c i) (K.mul (sv K q q' 0 j) (K.mul (sv K q q' 0 j) (pw K (tp K q q' j) i)))) M)
      (fun j => by
        rw [← sS_mul_left, ← sS_mul_left]
        exact sS_congr K _ _ (fun i => by
          generalize sv K q q' 0 j = u; generalize c i = x; generalize pw K (tp K q q' j) i = y; lib_ring) M) N,
    sS_swap,
    sS_congr_lt K _ (fun i => K.mul (K.mul (c i) (castN K (Bf i 0))) (K.neg (K.add (castN K N) (castN K N)))) M
      (fun i hi => by
        rw [sS_mul_left, quad_exact K hK q q' hq N k hNk hP hN i (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi hM))]
        generalize c i = x; generalize castN K (Bf i 0) = b; generalize K.neg (K.add (castN K N) (castN K N)) = d; lib_ring),
    sS_mul_right]

end LibSU2Quad

#print axioms LibSU2Quad.W_eq_Bf0
#print axioms LibSU2Quad.quad_exact
#print axioms LibSU2Quad.quad_defect
#print axioms LibSU2Quad.quad_odd
#print axioms LibSU2Quad.quad_two
#print axioms LibSU2Quad.quad_poly

#print axioms LibSU2Quad.sS_mul_right
