/-
  lib/NormConst.lean — T46 shared library: norms of constants, scalar multiples, powers and linear polynomials
  (agent1 Trager norms; completes NormMul).
    mmul_zero_r     A · 0 = 0
    evM_const       c(M) = c I
    norm_const      det c(M) = c^n
    norm_scal       det (c g)(M) = c^n det g(M)
    powP, evM_one   g^k by repeated mulP; 1(M) = I
    norm_pow        det (g^k)(M) = (det g(M))^k
    norm_lin        det (x − a)(M) = (−1)^n det(a I − M)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormMul
import lib.DetScale

namespace LibNormConst
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPoly LibDetTrick LibDetEigOps LibNormMul

variable {R : Type} (K : CRing R) (n : Nat)

theorem mmul_zero_r (A : Nat → Nat → R) (i k : Nat) : mmul (toSemi K) n A (fun _ _ => K.zero) i k = K.zero :=
  (sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by show K.mul (A i j) K.zero = K.zero; lib_ring) _).trans
    (sum_zero (toSemi K) _)

/-- **c(M) = c I.** -/
theorem evM_const (M : Nat → Nat → R) (c : R) (i k : Nat) : evM K n M [c] i k = K.mul c (idM K i k) := by
  show K.add (K.mul c (idM K i k)) (mmul (toSemi K) n M (fun _ _ => K.zero) i k) = _
  rw [mmul_zero_r]; lib_ring

/-- **det c(M) = c^n.** -/
theorem norm_const (M : Nat → Nat → R) (c : R) : det K n (evM K n M [c]) = pw K c n := by
  rw [det_ext K n _ (fun i k => K.mul c (idM K i k)) (fun i k _ _ => evM_const K n M c i k), LibDetScale.det_smul,
    det_ident]
  lib_ring

/-- **det (c g)(M) = c^n det g(M).** -/
theorem norm_scal (M : Nat → Nat → R) (c : R) (g : List R) :
    det K n (evM K n M (mulC K c g)) = K.mul (pw K c n) (det K n (evM K n M g)) := by
  rw [det_ext K n _ (fun i k => K.mul c (evM K n M g i k)) (fun i k _ _ => evM_mulC K n M c g i k), LibDetScale.det_smul]

def powP (g : List R) : Nat → List R
  | 0 => [K.one]
  | k + 1 => mulP K (powP g k) g

/-- **det (g^k)(M) = (det g(M))^k.** -/
theorem norm_pow (M : Nat → Nat → R) (g : List R) : ∀ k, det K n (evM K n M (powP K g k)) = pw K (det K n (evM K n M g)) k
  | 0 => by
    show det K n (evM K n M [K.one]) = K.one
    rw [norm_const]; exact LibFermat.pw_one K n
  | k + 1 => by
    show det K n (evM K n M (mulP K (powP K g k) g)) = K.mul (pw K (det K n (evM K n M g)) k) (det K n (evM K n M g))
    rw [norm_mul, norm_pow M g k]

/-- **det (x − a)(M) = (−1)^n det(a I − M).** -/
theorem norm_lin (M : Nat → Nat → R) (a : R) :
    det K n (evM K n M [K.neg a, K.one]) = K.mul (pw K (K.neg K.one) n) (det K n (shiftM K a M)) := by
  rw [← LibDetScale.det_smul]
  refine det_ext K n _ _ (fun i k _ hk => ?_)
  show K.add (K.mul (K.neg a) (idM K i k)) (mmul (toSemi K) n M (evM K n M [K.one]) i k)
    = K.mul (K.neg K.one) (K.add (K.mul a (idM K i k)) (K.neg (M i k)))
  rw [LibAdj.mmul_congr_r K n M (evM K n M [K.one]) (fun x y => K.mul K.one (idM K x y)) i k (fun j _ => evM_const K n M K.one j k),
    mmul_scal_r K n]
  have e : mmul (toSemi K) n M (idM K) i k = M i k := LibMat.mmul_ident_r (toSemi K) n M i hk
  rw [e]
  lib_ring

end LibNormConst

#print axioms LibNormConst.mmul_zero_r
#print axioms LibNormConst.evM_const
#print axioms LibNormConst.norm_const
#print axioms LibNormConst.norm_scal
#print axioms LibNormConst.norm_pow
#print axioms LibNormConst.norm_lin
