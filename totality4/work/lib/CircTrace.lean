/-
  lib/CircTrace.lean — T46 shared library, cycle 415 (G85): traces of powers of circulant matrices.

  Field, ζ of order N, ζζ' = 1, c of period N:
    tr_circ      tr Circ(e) = N e_0 = Σ_{j<N} λ_j(e)       (e of period N)
    cp c k       c^{∗(k+1)} (convolution power: cp 0 = c, cp (k+1) = cp k ∗ c)
    mpow_circ    (Circ(c)^{k+1})_{ij} = Circ(cp c k)_{ij}     (i, j < N)
    lam_cp       λ_j(cp c k) = λ_j(c)^{k+1}
    tr_circ_pow  tr Circ(c)^{k+1} = Σ_{j<N} λ_j(c)^{k+1}
  Lean 4 core only, no axioms.
-/
import lib.Psum2

namespace LibCircTrace
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd LibDet LibDFTMatrix LibCircDiag LibCircDet LibFourierConv

variable {L : Type} (K : CRing L)

def cp (N : Nat) (c : Nat → L) : Nat → Nat → L
  | 0 => c
  | k + 1 => conv K N (cp N c k) c

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hK h10 hz hzz in
/-- **tr Circ(e) = Σ_j λ_j(e).** -/
theorem tr_circ (e : Nat → L) (he : ∀ m, e (m + N) = e m) :
    trace (toSemi K) N (circ e N) = sum (toSemi K) (fun j => lam K e ζ N j) (rng N) := by
  have hN : 0 < N := hz.1
  have lhs : trace (toSemi K) N (circ e N) = K.mul (castN K N) (e 0) := by
    show sum (toSemi K) (fun i => e (i + (N - i))) (rng N) = _
    rw [sum_ext_mem (toSemi K) _ (fun _ => e 0) (rng N) (fun i hi => by
      rw [LibNatSub.add_sub_of_le (Nat.le_of_lt (LibBinom.mem_rng hi))]
      have := he 0; rw [Nat.zero_add] at this; exact this)]
    exact LibNewtonGen.sum_const K (e 0) N
  rw [lhs]
  unfold lam
  rw [sum_swap (toSemi K)]
  rw [sum_ext_mem (toSemi K) _ (fun l => K.mul (indK (toSemi K) (decide (l = 0))) (K.mul (castN K N) (e l))) (rng N)
    (fun l hl => by
      have e1 : sum (toSemi K) (fun j => K.mul (e l) (pw K (pw K ζ j) l)) (rng N)
          = K.mul (e l) (sum (toSemi K) (fun j => pw K (K.mul (pw K ζ l) (pw K ζ' 0)) j) (rng N)) := by
        refine Eq.trans ?_ (mul_sum (toSemi K) (e l) _ (rng N)).symm
        exact sum_ext (toSemi K) _ _ (fun j => by
          rw [swap_pw K ζ j l, show K.mul (pw K ζ l) (pw K ζ' 0) = pw K ζ l by show K.mul _ K.one = _; lib_ring]; rfl) _
      rw [e1, LibFinFourier.orth K hK h10 hz hzz (LibBinom.mem_rng hl) hN]
      lib_ring)]
  rw [LibDetKernel.pick_rng K N 0 hN]

theorem cp_per (c : Nat → L) (hc : ∀ m, c (m + N) = c m) : ∀ k m, cp K N c k (m + N) = cp K N c k m
  | 0, m => hc m
  | k + 1, m => LibCircMul.conv_per K N (cp K N c k) c hc m

include hz in
theorem lam_cp (c : Nat → L) (hc : ∀ m, c (m + N) = c m) (j : Nat) :
    ∀ k, lam K (cp K N c k) ζ N j = pw K (lam K c ζ N j) (k + 1)
  | 0 => by show lam K c ζ N j = K.mul K.one (lam K c ζ N j); lib_ring
  | k + 1 => by
    show lam K (conv K N (cp K N c k) c) ζ N j = K.mul (pw K (lam K c ζ N j) (k + 1)) (lam K c ζ N j)
    rw [LibCircMul.lam_conv K hz (cp K N c k) c hc j, lam_cp c hc j k]

include hK h10 hz hzz in
theorem mpow_circ (hinv : ∀ x : L, x ≠ K.zero → ∃ y, K.mul x y = K.one) (c : Nat → L) (hc : ∀ m, c (m + N) = c m) :
    ∀ k i j, i < N → j < N → mpow (toSemi K) N (circ c N) (k + 1) i j = circ (cp K N c k) N i j
  | 0, i, j, hi, _ => mmul_ident_l (toSemi K) N (circ c N) hi j
  | k + 1, i, j, hi, hj => by
    show mmul (toSemi K) N (mpow (toSemi K) N (circ c N) (k + 1)) (circ c N) i j = _
    rw [LibAdj.mmul_congr_l K N _ (circ (cp K N c k) N) (circ c N) i j (fun l hl => mpow_circ hinv c hc k i l hi hl)]
    exact LibCircMul.circ_mul K hK h10 hz hzz hinv (cp K N c k) c (cp_per K c hc k) hc i j hi hj

include hK h10 hz hzz in
/-- **tr Circ(c)^{k+1} = Σ_j λ_j(c)^{k+1}.** -/
theorem tr_circ_pow (hinv : ∀ x : L, x ≠ K.zero → ∃ y, K.mul x y = K.one) (c : Nat → L) (hc : ∀ m, c (m + N) = c m)
    (k : Nat) :
    trace (toSemi K) N (mpow (toSemi K) N (circ c N) (k + 1)) = sum (toSemi K) (fun j => pw K (lam K c ζ N j) (k + 1)) (rng N) := by
  have e1 : trace (toSemi K) N (mpow (toSemi K) N (circ c N) (k + 1)) = trace (toSemi K) N (circ (cp K N c k) N) :=
    sum_ext_mem (toSemi K) _ _ (rng N) (fun i hi =>
      mpow_circ K hK h10 hz hzz hinv c hc k i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi))
  rw [e1, tr_circ K hK h10 hz hzz _ (cp_per K c hc k)]
  exact sum_ext (toSemi K) _ _ (fun j => lam_cp K hz c hc j k) _

end LibCircTrace

#print axioms LibCircTrace.tr_circ
#print axioms LibCircTrace.lam_cp
#print axioms LibCircTrace.mpow_circ
#print axioms LibCircTrace.tr_circ_pow

#print axioms LibCircTrace.cp_per
