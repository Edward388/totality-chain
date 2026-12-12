/-
  lib/CircInv.lean — T46 shared library, cycle 399 (G71): invertibility of circulant matrices.

  Integral domain, ζ of order N, ζζ' = 1, c of period N, λ_k = Σ_l c_l ζ^{kl}:
    prod_ne       ∀ k < N, f k ≠ 0 ⇒ Π_{k<N} f k ≠ 0
    prod_ne_inv   Π_{k<N} f k ≠ 0 ⇒ ∀ k < N, f k ≠ 0
    circ_det_ne   det Circ(c) ≠ 0 ⇔ ∀ k < N, λ_k ≠ 0
    circ_inv      over a field (nonzero elements have inverses), all λ_k ≠ 0 ⇒ there is B with Circ(c) · B = I
  (CircDet.det_circ + Adjugate.inv_right.)
  Lean 4 core only, no axioms.
-/
import lib.Continuant

namespace LibCircInv
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd LibDet LibDFTMatrix LibCircDiag LibCircDet

variable {L : Type} (K : CRing L) (hK : NoZD K) (h10 : K.one ≠ K.zero)

include hK h10 in
theorem prod_ne : ∀ (N : Nat) (f : Nat → L), (∀ k, k < N → f k ≠ K.zero) → prodN K f N ≠ K.zero
  | 0, _, _ => h10
  | N + 1, f, h => LibNoZD.mul_ne K hK (h 0 (Nat.zero_lt_succ N))
      (prod_ne N (fun k => f (k + 1)) (fun k hk => h (k + 1) (Nat.succ_lt_succ hk)))

theorem prod_ne_inv : ∀ (N : Nat) (f : Nat → L), prodN K f N ≠ K.zero → ∀ k, k < N → f k ≠ K.zero
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | N + 1, f, h, k, hk => by
    have h' : K.mul (f 0) (prodN K (fun k => f (k + 1)) N) ≠ K.zero := h
    cases k with
    | zero => exact fun e => h' (by rw [e]; lib_ring)
    | succ k' =>
      exact prod_ne_inv N (fun k => f (k + 1)) (fun e => h' (by rw [e]; lib_ring)) k' (Nat.lt_of_succ_lt_succ hk)

variable {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hK h10 hz hzz in
/-- **det Circ(c) ≠ 0 ⇔ all λ_k ≠ 0.** -/
theorem circ_det_ne (c : Nat → L) (hc : ∀ m, c (m + N) = c m) :
    det K N (circ c N) ≠ K.zero ↔ ∀ k, k < N → lam K c ζ N k ≠ K.zero := by
  rw [det_circ K hK h10 hz hzz c hc]
  exact ⟨prod_ne_inv K N _, prod_ne K hK h10 N _⟩

include hK h10 hz hzz in
/-- **Over a field, all λ_k ≠ 0 ⇒ Circ(c) has a right inverse.** -/
theorem circ_inv (hinv : ∀ x : L, x ≠ K.zero → ∃ y, K.mul x y = K.one) (c : Nat → L) (hc : ∀ m, c (m + N) = c m)
    (hl : ∀ k, k < N → lam K c ζ N k ≠ K.zero) :
    ∃ B : Nat → Nat → L, ∀ i k, i < N → k < N → mmul (toSemi K) N (circ c N) B i k = idM K i k := by
  have ⟨d', hd'⟩ := hinv _ ((circ_det_ne K hK h10 hz hzz c hc).2 hl)
  exact ⟨fun j k => K.mul d' (LibAdj.adj K N (circ c N) j k),
    fun i k hi hk => LibAdj.inv_right K N (circ c N) d' hd' i k hi hk⟩

end LibCircInv

#print axioms LibCircInv.prod_ne
#print axioms LibCircInv.prod_ne_inv
#print axioms LibCircInv.circ_det_ne
#print axioms LibCircInv.circ_inv
