/-
  lib/CircDet.lean — T46 shared library, cycle 393 (G66): circulant determinant = product of eigenvalues.

  Integral domain, ζ of order N, ζζ' = 1, c of period N, λ_k = Σ_l c_l ζ^{kl}:
    prodN f N     Π_{k<N} f k
    diag_ext      equal diagonals ⇒ equal diagProd
    det_diag      det (λ_k [i = k]) = Π λ_k
    circ_F_eq     Circ F = F · diag(λ)  (entrywise, rows j < N)
    det_circ      det Circ(c) = Π_{k<N} λ_k
  (From det(Circ F) = det F · Π λ, cancel det F via DFTVand.dft_ne; N may be 0 in the field.)
  Lean 4 core only, no axioms.
-/
import lib.DFTVand

namespace LibCircDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd LibDet LibDFTMatrix LibCircDiag

variable {L : Type} (K : CRing L)

def prodN (f : Nat → L) : Nat → L
  | 0 => K.one
  | N + 1 => K.mul (f 0) (prodN (fun k => f (k + 1)) N)

theorem diag_ext : ∀ (N : Nat) (A B : Nat → Nat → L), (∀ i, i < N → A i i = B i i) → diagProd K A N = diagProd K B N
  | 0, _, _, _ => rfl
  | N + 1, A, B, h => by
    show K.mul (A 0 0) (diagProd K (fun i k => A (i + 1) (k + 1)) N) = K.mul (B 0 0) (diagProd K (fun i k => B (i + 1) (k + 1)) N)
    rw [h 0 (Nat.zero_lt_succ N), diag_ext N (fun i k => A (i + 1) (k + 1)) (fun i k => B (i + 1) (k + 1))
      (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem diag_fun : ∀ (N : Nat) (f : Nat → L), diagProd K (fun i _ => f i) N = prodN K f N
  | 0, _ => rfl
  | N + 1, f => by
    show K.mul (f 0) (diagProd K (fun i _ => f (i + 1)) N) = K.mul (f 0) (prodN K (fun k => f (k + 1)) N)
    rw [diag_fun N (fun k => f (k + 1))]

def dg (f : Nat → L) : Nat → Nat → L := fun i k => K.mul (f k) (idM K i k)

theorem det_diag (N : Nat) (f : Nat → L) : det K N (dg K f) = prodN K f N := by
  rw [LibDetUpper.det_upper K N _ (fun i j hji _ => by
    show K.mul (f j) (indK (toSemi K) (decide (i = j))) = K.zero
    rw [decide_eq_false (fun (e : i = j) => by subst e; exact Nat.lt_irrefl _ hji)]; show K.mul (f j) K.zero = K.zero; lib_ring)]
  rw [diag_ext K N _ (fun i _ => f i) (fun i _ => by
    show K.mul (f i) (indK (toSemi K) (decide (i = i))) = f i
    rw [decide_eq_true rfl]; show K.mul (f i) K.one = f i; lib_ring)]
  exact diag_fun K N f

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hz in
theorem circ_F_eq (c : Nat → L) (hc : ∀ m, c (m + N) = c m) {j k : Nat} (hj : j < N) (hk : k < N) :
    mmul (toSemi K) N (circ c N) (dft K ζ) j k = mmul (toSemi K) N (dft K ζ) (dg K (lam K c ζ N)) j k := by
  rw [circ_F K hz c hc hj]
  show _ = sum (toSemi K) (fun i => K.mul (dft K ζ j i) (K.mul (lam K c ζ N k) (indK (toSemi K) (decide (i = k))))) (rng N)
  rw [sum_ext (toSemi K) _ (fun i => K.mul (indK (toSemi K) (decide (i = k))) (K.mul (lam K c ζ N k) (dft K ζ j i)))
    (fun i => by lib_ring), LibDetKernel.pick_rng K N k hk]

include hK h10 hz hzz in
/-- **det Circ(c) = Π_{k<N} λ_k.** -/
theorem det_circ (c : Nat → L) (hc : ∀ m, c (m + N) = c m) :
    det K N (circ c N) = prodN K (lam K c ζ N) N := by
  have e1 : K.mul (det K N (circ c N)) (det K N (dft K ζ)) = K.mul (det K N (dft K ζ)) (prodN K (lam K c ζ N) N) := by
    rw [← LibDetMul.det_mul, ← det_diag K N (lam K c ζ N), ← LibDetMul.det_mul]
    exact det_ext K N _ _ (fun j k hj hk => circ_F_eq K hz c hc hj hk)
  rw [K.mul_comm] at e1
  exact LibNoZD.mul_cancel K hK _ _ _ (LibDFTVand.dft_ne K hK h10 hz hzz) e1

end LibCircDet

#print axioms LibCircDet.diag_ext
#print axioms LibCircDet.det_diag
#print axioms LibCircDet.circ_F_eq
#print axioms LibCircDet.det_circ

#print axioms LibCircDet.diag_fun
