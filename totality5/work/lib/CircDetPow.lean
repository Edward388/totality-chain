/-
  lib/CircDetPow.lean — T46 shared library, cycle 424 (G91): determinant of powers of a circulant matrix.

    det_mpow       det (A^k) = (det A)^k                          (any commutative ring, DetMul)
    det_circ_pow   field, ζ of order N: det Circ(c)^{k+1} = Π_j λ_j^{k+1}   (CircTrace.mpow_circ + CircDet.det_circ)
    prod_pow       Π_j λ_j^{k+1} = (Π_j λ_j)^{k+1}                (so the two forms agree)
  Lean 4 core only, no axioms.
-/
import lib.RootRec

namespace LibCircDetPow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd LibDet LibDFTMatrix LibCircDiag LibCircDet LibCircTrace

variable {L : Type} (K : CRing L)

theorem det_mpow (n : Nat) (A : Nat → Nat → L) : ∀ k, det K n (mpow (toSemi K) n A k) = pw K (det K n A) k
  | 0 => det_ident K n
  | k + 1 => by
    show det K n (mmul (toSemi K) n (mpow (toSemi K) n A k) A) = K.mul (pw K (det K n A) k) (det K n A)
    refine Eq.trans (LibDetMul.det_mul K n (mpow (toSemi K) n A k) A) ?_
    rw [det_mpow n A k]

theorem prod_pow (k : Nat) : ∀ (N : Nat) (f : Nat → L), prodN K (fun j => pw K (f j) k) N = pw K (prodN K f N) k
  | 0, _ => (LibFinFourier.pw_one K k).symm
  | N + 1, f => by
    show K.mul (pw K (f 0) k) (prodN K (fun j => pw K (f (j + 1)) k) N) = pw K (K.mul (f 0) (prodN K (fun j => f (j + 1)) N)) k
    rw [prod_pow k N (fun j => f (j + 1)), LibCentralBinom2.pw_mul]

theorem prod_ext : ∀ (N : Nat) (f g : Nat → L), (∀ j, j < N → f j = g j) → prodN K f N = prodN K g N
  | 0, _, _, _ => rfl
  | N + 1, f, g, h => by
    show K.mul (f 0) (prodN K (fun j => f (j + 1)) N) = K.mul (g 0) (prodN K (fun j => g (j + 1)) N)
    rw [h 0 (Nat.zero_lt_succ N), prod_ext N (fun j => f (j + 1)) (fun j => g (j + 1)) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hK h10 hz hzz in
/-- **det Circ(c)^{k+1} = Π_j λ_j^{k+1}.** -/
theorem det_circ_pow (hinv : ∀ x : L, x ≠ K.zero → ∃ y, K.mul x y = K.one) (c : Nat → L) (hc : ∀ m, c (m + N) = c m) (k : Nat) :
    det K N (mpow (toSemi K) N (circ c N) (k + 1)) = prodN K (fun j => pw K (lam K c ζ N j) (k + 1)) N := by
  rw [det_ext K N _ (circ (cp K N c k) N) (fun i j hi hj => mpow_circ K hK h10 hz hzz hinv c hc k i j hi hj),
    det_circ K hK h10 hz hzz (cp K N c k) (cp_per K c hc k)]
  exact prod_ext K N _ _ (fun j _ => lam_cp K hz c hc j k)

end LibCircDetPow

#print axioms LibCircDetPow.det_mpow
#print axioms LibCircDetPow.prod_pow
#print axioms LibCircDetPow.prod_ext
#print axioms LibCircDetPow.det_circ_pow
