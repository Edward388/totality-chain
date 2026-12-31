/-
  lib/NewtonTriAll.lean — T46 shared library, cycle 713 (G593): Newton's identities for triangular matrices (any k, n).

    lst n d        [d 0, d 1, …, d (n−1)] (recursion on the first element)
    esym_bridge    TriCoefAll.esym n k d = LibNewton.esym (lst n d) k
    psum_bridge    Σ_{i<n} d_i^j = LibNewton.psum (lst n d) j
    newton_tri     T upper triangular: k·c_k(T) = Σ_{i=1}^{k} (−1)^{i−1} tr(T^i) c_{k−i}(T)   (LibNewton.cv, qs form)
  Lean 4 core only, no axioms.
-/
import lib.DsumZero
import lib.Newton
import lib.TriEuler

namespace LibNewtonTriAll
open DetChain LibRing LibSum LibTriCoefAll LibEsymRec

variable {R : Type} (K : CRing R)

def lst (n : Nat) (d : Nat → R) : List R := match n with
  | 0 => []
  | n + 1 => d 0 :: lst n (fun i => d (i + 1))

theorem esym_bridge : ∀ (n k : Nat) (d : Nat → R), esym K n k d = LibNewton.esym K (lst n d) k
  | 0, 0, d => esym_zero K 0 d
  | 0, k + 1, d => esym_empty K k d
  | n + 1, 0, d => esym_zero K (n + 1) d
  | n + 1, k + 1, d => by
    rw [esym_succ, esym_bridge n (k + 1), esym_bridge n k]; rfl

theorem psum_bridge (j : Nat) : ∀ (n : Nat) (d : Nat → R), sum (toSemi K) (fun i => pw K (d i) j) (rng n) = LibNewton.psum K (lst n d) j
  | 0, _ => rfl
  | n + 1, d => by
    rw [LibDetKernel.sum_split0 K n]
    show _ = K.add (pw K (d 0) j) (LibNewton.psum K (lst n (fun i => d (i + 1))) j)
    rw [← psum_bridge j n (fun i => d (i + 1))]

/-- q_i = (−1)^{i−1} tr(T^i) (q₀ = 0). -/
def qT (n : Nat) (T : Nat → Nat → R) : Nat → R
  | 0 => K.zero
  | i + 1 => K.mul (LibDet.sg K i) (LibMat.trace (toSemi K) n (LibMat.mpow (toSemi K) n T (i + 1)))

/-- **Newton's identities for triangular matrices (any k, n):** Σ_{i+j=k} q_i c_j = k·c_k. -/
theorem newton_tri (k n : Nat) (T : Nat → Nat → R) (hT : ∀ s t, t < s → T s t = K.zero) :
    LibNewton.cv K (qT K n T) (fun j => LibCharPolyC.c K j n T) k = K.mul (castN K k) (LibCharPolyC.c K k n T) := by
  let L := lst n (fun s => T s s)
  rw [LibNewton.cv_ext K k _ (LibNewton.qs K L) _ (LibNewton.esym K L) (fun i => by
      cases i with
      | zero => rfl
      | succ i =>
        show K.mul (LibDet.sg K i) (LibMat.trace (toSemi K) n (LibMat.mpow (toSemi K) n T (i + 1))) = K.mul (LibDet.sg K i) (LibNewton.psum K L (i + 1))
        rw [LibTriEuler.tri_psum K T (i + 1) n (fun a b hab _ => hT a b hab), psum_bridge])
    (fun j => by rw [c_upper K j n T hT, esym_bridge]),
    LibNewton.newton, c_upper K k n T hT, esym_bridge]

end LibNewtonTriAll

#print axioms LibNewtonTriAll.esym_bridge
#print axioms LibNewtonTriAll.newton_tri

#print axioms LibNewtonTriAll.psum_bridge
