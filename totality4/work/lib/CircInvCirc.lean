/-
  lib/CircInvCirc.lean — T46 shared library, cycle 406 (G77): the inverse of a circulant matrix is circulant.

  field, ζ of order N, ζζ' = 1, Nν = 1, μ any sequence:
    dinv μ m       ν Σ_{j<N} μ_j ζ'^{jm}                  (inverse DFT)
    dinv_per       dinv has period N
    lam_dinv       k < N ⇒ λ_k(dinv μ) = μ_k
    circ_one       all λ_k(e) = 1 ⇒ Circ(e) = I
    circ_inv_circ  λ_k(c) μ_k = 1 (all k < N) ⇒ Circ(c) · Circ(dinv μ) = I
  Lean 4 core only, no axioms.
-/
import lib.ContRight

namespace LibCircInvCirc
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd LibDet LibDFTMatrix LibCircDiag LibCircDet LibFourierConv

variable {L : Type} (K : CRing L)

def dinv (ζ' ν : L) (N : Nat) (μ : Nat → L) (m : Nat) : L :=
  K.mul ν (sum (toSemi K) (fun j => K.mul (μ j) (pw K (pw K ζ' j) m)) (rng N))

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hz hzz in
theorem zeta'_N : pw K ζ' N = K.one := by
  have hzN : pw K ζ N = K.one := (LibCharFF.pw_eq' K ζ N).symm.trans hz.2.1
  have : K.mul (pw K ζ N) (pw K ζ' N) = K.one := by
    rw [← LibCentralBinom2.pw_mul, hzz, LibFinFourier.pw_one]
  rw [hzN] at this; rw [← this]; lib_ring

include hz hzz in
theorem dinv_per (ν : L) (μ : Nat → L) (m : Nat) : dinv K ζ' ν N μ (m + N) = dinv K ζ' ν N μ m := by
  unfold dinv
  apply congrArg (K.mul ν)
  exact sum_ext (toSemi K) _ _ (fun j => by
    rw [LibFinFourier.pw_add_r K (pw K ζ' j) m N, swap_pw K ζ' j N, zeta'_N K hz hzz, LibFinFourier.pw_one]; lib_ring) _

include hK h10 hz hzz in
theorem lam_dinv (ν : L) (hν : K.mul (castN K N) ν = K.one) (μ : Nat → L) {k : Nat} (hk : k < N) :
    lam K (dinv K ζ' ν N μ) ζ N k = μ k := by
  unfold lam dinv
  have step1 : ∀ m, K.mul (K.mul ν (sum (toSemi K) (fun j => K.mul (μ j) (pw K (pw K ζ' j) m)) (rng N))) (pw K (pw K ζ k) m)
      = sum (toSemi K) (fun j => K.mul (K.mul ν (μ j)) (pw K (K.mul (pw K ζ k) (pw K ζ' j)) m)) (rng N) := by
    intro m
    have e1 : K.mul (sum (toSemi K) (fun j => K.mul (μ j) (pw K (pw K ζ' j) m)) (rng N)) (pw K (pw K ζ k) m)
        = sum (toSemi K) (fun j => K.mul (K.mul (μ j) (pw K (pw K ζ' j) m)) (pw K (pw K ζ k) m)) (rng N) :=
      sum_mul (toSemi K) _ _ _
    have e2 : K.mul ν (sum (toSemi K) (fun j => K.mul (K.mul (μ j) (pw K (pw K ζ' j) m)) (pw K (pw K ζ k) m)) (rng N))
        = sum (toSemi K) (fun j => K.mul ν (K.mul (K.mul (μ j) (pw K (pw K ζ' j) m)) (pw K (pw K ζ k) m))) (rng N) :=
      mul_sum (toSemi K) _ _ _
    rw [show K.mul (K.mul ν (sum (toSemi K) (fun j => K.mul (μ j) (pw K (pw K ζ' j) m)) (rng N))) (pw K (pw K ζ k) m)
        = K.mul ν (K.mul (sum (toSemi K) (fun j => K.mul (μ j) (pw K (pw K ζ' j) m)) (rng N)) (pw K (pw K ζ k) m)) by lib_ring,
      e1, e2]
    exact sum_ext (toSemi K) _ _ (fun j => by rw [LibCentralBinom2.pw_mul]; lib_ring) _
  rw [sum_ext (toSemi K) _ _ step1, sum_swap (toSemi K)]
  rw [sum_ext_mem (toSemi K) _ (fun j => K.mul (indK (toSemi K) (decide (j = k))) (K.mul (K.mul ν (castN K N)) (μ j))) (rng N)
    (fun j hj => by
      have e3 : sum (toSemi K) (fun m => K.mul (K.mul ν (μ j)) (pw K (K.mul (pw K ζ k) (pw K ζ' j)) m)) (rng N)
          = K.mul (K.mul ν (μ j)) (sum (toSemi K) (fun m => pw K (K.mul (pw K ζ k) (pw K ζ' j)) m) (rng N)) :=
        (mul_sum (toSemi K) _ _ _).symm
      rw [e3, LibFinFourier.orth K hK h10 hz hzz hk (LibBinom.mem_rng hj),
        LibGS.decide_congr (p := k = j) (q := j = k) Eq.symm Eq.symm]
      lib_ring)]
  rw [LibDetKernel.pick_rng K N k hk, show K.mul ν (castN K N) = K.one by rw [K.mul_comm]; exact hν]
  lib_ring

include hK h10 hz hzz in
/-- **All λ_k(e) = 1 ⇒ Circ(e) = I.** -/
theorem circ_one (hinv : ∀ x : L, x ≠ K.zero → ∃ y, K.mul x y = K.one) (e : Nat → L) (he : ∀ m, e (m + N) = e m)
    (h1 : ∀ k, k < N → lam K e ζ N k = K.one) (i k : Nat) (hi : i < N) (hk : k < N) :
    circ e N i k = idM K i k :=
  LibCircMul.cancel_F K hK h10 hz hzz hinv _ _ (fun i k hi hk => by
    rw [circ_F K hz e he hi, h1 k hk]
    refine Eq.trans ?_ (mmul_ident_l (toSemi K) N (dft K ζ) hi k).symm
    lib_ring) i k hi hk

include hK h10 hz hzz in
/-- **Circ(c) · Circ(dinv μ) = I** (λ_k(c) μ_k = 1). -/
theorem circ_inv_circ (hinv : ∀ x : L, x ≠ K.zero → ∃ y, K.mul x y = K.one) (ν : L) (hν : K.mul (castN K N) ν = K.one)
    (c μ : Nat → L) (hc : ∀ m, c (m + N) = c m) (hμ : ∀ k, k < N → K.mul (lam K c ζ N k) (μ k) = K.one)
    (i k : Nat) (hi : i < N) (hk : k < N) :
    mmul (toSemi K) N (circ c N) (circ (dinv K ζ' ν N μ) N) i k = idM K i k := by
  have hd := dinv_per K hz hzz ν μ
  rw [LibCircMul.circ_mul K hK h10 hz hzz hinv c _ hc hd i k hi hk]
  exact circ_one K hK h10 hz hzz hinv _ (LibCircMul.conv_per K N c _ hd) (fun k hk => by
    rw [LibCircMul.lam_conv K hz c _ hd k, lam_dinv K hK h10 hz hzz ν hν μ hk, hμ k hk]) i k hi hk

end LibCircInvCirc

#print axioms LibCircInvCirc.dinv_per
#print axioms LibCircInvCirc.lam_dinv
#print axioms LibCircInvCirc.circ_one
#print axioms LibCircInvCirc.circ_inv_circ

#print axioms LibCircInvCirc.zeta'_N
