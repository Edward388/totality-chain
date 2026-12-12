/-
  lib/CircMul.lean — T46 shared library, cycle 401 (G72): product of circulant matrices = circulant of the convolution.

  field (nonzero elements invertible), ζ of order N, ζζ' = 1, c, d of period N:
    conv_per     c ∗ d also has period N
    lam_conv     λ_k(c ∗ d) = λ_k(c) λ_k(d)                    (FourierConv.conv_thm, w = ζ^k)
    prod_F       (Circ(c) Circ(d) F)_{ik} = λ_k(c) λ_k(d) F_{ik}
    cancel_F     X F = Y F (i, k < N) ⇒ X = Y                   (F has a right inverse via adj, det F ≠ 0)
    circ_mul     Circ(c) · Circ(d) = Circ(c ∗ d)               (i, k < N)
  Lean 4 core only, no axioms.
-/
import lib.CircInv

namespace LibCircMul
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd LibDet LibDFTMatrix LibCircDiag LibCircDet LibFourierConv

variable {L : Type} (K : CRing L)

theorem conv_per (N : Nat) (c d : Nat → L) (hd : ∀ m, d (m + N) = d m) (m : Nat) :
    conv K N c d (m + N) = conv K N c d m :=
  sum_ext (toSemi K) _ _ (fun k => by
    show K.mul (c k) (d (m + N + (N - k))) = K.mul (c k) (d (m + (N - k)))
    rw [show m + N + (N - k) = (m + (N - k)) + N by lib_nat, hd]) _

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hz in
theorem lam_conv (c d : Nat → L) (hd : ∀ m, d (m + N) = d m) (k : Nat) :
    lam K (conv K N c d) ζ N k = K.mul (lam K c ζ N k) (lam K d ζ N k) := by
  have hzN : pw K ζ N = K.one := (LibCharFF.pw_eq' K ζ N).symm.trans hz.2.1
  have hw : pw K (pw K ζ k) N = K.one := by rw [swap_pw, hzN, LibFinFourier.pw_one]
  exact conv_thm K N (pw K ζ k) hw c d hd

include hz in
theorem prod_F (c d : Nat → L) (hc : ∀ m, c (m + N) = c m) (hd : ∀ m, d (m + N) = d m) {i k : Nat} (hi : i < N) :
    mmul (toSemi K) N (mmul (toSemi K) N (circ c N) (circ d N)) (dft K ζ) i k
      = K.mul (K.mul (lam K c ζ N k) (lam K d ζ N k)) (dft K ζ i k) := by
  refine Eq.trans (mmul_assoc (toSemi K) N (circ c N) (circ d N) (dft K ζ) i k) ?_
  refine Eq.trans (LibAdj.mmul_congr_r K N (circ c N) _ (fun l k => K.mul (lam K d ζ N k) (dft K ζ l k)) i k
    (fun l hl => circ_F K hz d hd hl)) ?_
  have e : mmul (toSemi K) N (circ c N) (fun l k => K.mul (lam K d ζ N k) (dft K ζ l k)) i k
      = K.mul (lam K d ζ N k) (mmul (toSemi K) N (circ c N) (dft K ζ) i k) := by
    show sum (toSemi K) (fun l => K.mul (circ c N i l) (K.mul (lam K d ζ N k) (dft K ζ l k))) (rng N) = _
    refine Eq.trans ?_ (mul_sum (toSemi K) (lam K d ζ N k) (fun l => K.mul (circ c N i l) (dft K ζ l k)) (rng N)).symm
    exact sum_ext (toSemi K) _ _ (fun l => by show K.mul _ (K.mul _ _) = K.mul _ (K.mul _ _); lib_ring) _
  rw [e, circ_F K hz c hc hi]; lib_ring

include hK h10 hz hzz in
theorem cancel_F (hinv : ∀ x : L, x ≠ K.zero → ∃ y, K.mul x y = K.one) (X Y : Nat → Nat → L)
    (h : ∀ i k, i < N → k < N → mmul (toSemi K) N X (dft K ζ) i k = mmul (toSemi K) N Y (dft K ζ) i k)
    (i k : Nat) (hi : i < N) (hk : k < N) : X i k = Y i k := by
  have ⟨d', hd'⟩ := hinv _ (LibDFTVand.dft_ne K hK h10 hz hzz)
  let G : Nat → Nat → L := fun j k => K.mul d' (LibAdj.adj K N (dft K ζ) j k)
  have hG : ∀ j, j < N → mmul (toSemi K) N (dft K ζ) G j k = idM K j k :=
    fun j hj => LibAdj.inv_right K N (dft K ζ) d' hd' j k hj hk
  have side : ∀ Z : Nat → Nat → L, Z i k = mmul (toSemi K) N (mmul (toSemi K) N Z (dft K ζ)) G i k := by
    intro Z
    refine Eq.trans (mmul_ident_r (toSemi K) N Z i hk).symm ?_
    refine Eq.trans (LibAdj.mmul_congr_r K N Z _ _ i k (fun j hj => (hG j hj).symm)) ?_
    exact (mmul_assoc (toSemi K) N Z (dft K ζ) G i k).symm
  rw [side X, side Y]
  exact LibAdj.mmul_congr_l K N _ _ G i k (fun j hj => h i j hi hj)

include hK h10 hz hzz in
/-- **Circ(c) · Circ(d) = Circ(c ∗ d).** -/
theorem circ_mul (hinv : ∀ x : L, x ≠ K.zero → ∃ y, K.mul x y = K.one) (c d : Nat → L)
    (hc : ∀ m, c (m + N) = c m) (hd : ∀ m, d (m + N) = d m) (i k : Nat) (hi : i < N) (hk : k < N) :
    mmul (toSemi K) N (circ c N) (circ d N) i k = circ (conv K N c d) N i k :=
  cancel_F K hK h10 hz hzz hinv _ _ (fun i k hi _ => by
    rw [prod_F K hz c d hc hd hi, circ_F K hz (conv K N c d) (conv_per K N c d hd) hi, lam_conv K hz c d hd]) i k hi hk

end LibCircMul

#print axioms LibCircMul.conv_per
#print axioms LibCircMul.lam_conv
#print axioms LibCircMul.prod_F
#print axioms LibCircMul.cancel_F
#print axioms LibCircMul.circ_mul
