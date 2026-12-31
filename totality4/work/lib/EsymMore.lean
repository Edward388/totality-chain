/-
  lib/EsymMore.lean — T46 shared library, cycle 708 (G582–G584): scaling and binomial coefficients of e_k, and c_k(I).

    esym_congr    d = d' (pointwise) ⇒ e_k(d) = e_k(d')
    esym_scale    e_k(λd) = λ^k e_k(d)
    esym_ones     e_k(1, …, 1) = C(n, k)
    c_ident       c_k(I_n) = C(n, k);  c_scal: c_k(λI_n) = λ^k C(n, k)
  Lean 4 core only, no axioms.
-/
import lib.EsymRec
import lib.Binom

namespace LibEsymMore
open DetChain LibRing LibPrincMinor LibDegSubsets LibTriCoefAll LibEsymRec

variable {R : Type} (K : CRing R)

theorem prod_congr (d d' : Nat → R) (h : ∀ i, d i = d' i) : ∀ l, prodL K d l = prodL K d' l
  | [] => rfl
  | a :: l => by show K.mul (d a) (prodL K d l) = K.mul (d' a) (prodL K d' l); rw [h a, prod_congr d d' h l]

theorem esym_congr (n k : Nat) (d d' : Nat → R) (h : ∀ i, d i = d' i) : esym K n k d = esym K n k d' :=
  SG_congr K n k _ _ (fun f => prod_congr K d d' h _)

/-- **e_k(λd) = λ^k e_k(d).** -/
theorem esym_scale (l : R) : ∀ (n k : Nat) (d : Nat → R), esym K n k (fun i => K.mul l (d i)) = K.mul (pw K l k) (esym K n k d)
  | n, 0, d => by rw [esym_zero, esym_zero]; show K.one = K.mul K.one K.one; lib_ring
  | 0, k + 1, d => by rw [esym_empty, esym_empty]; generalize pw K l (k + 1) = p; lib_ring
  | n + 1, k + 1, d => by
    rw [esym_succ, esym_succ]
    rw [esym_scale l n (k + 1) (fun i => d (i + 1)), esym_scale l n k (fun i => d (i + 1))]
    rw [show pw K l (k + 1) = K.mul (pw K l k) l from rfl]
    generalize pw K l k = p; generalize esym K n (k + 1) (fun i => d (i + 1)) = a; generalize esym K n k (fun i => d (i + 1)) = b
    generalize d 0 = x; lib_ring

/-- **e_k(1, …, 1) = C(n, k).** -/
theorem esym_ones : ∀ (n k : Nat), esym K n k (fun _ => K.one) = castN K (LibBinom.C n k)
  | n, 0 => by
    rw [esym_zero]
    cases n with
    | zero => show K.one = K.add K.one K.zero; lib_ring
    | succ n => show K.one = K.add K.one K.zero; lib_ring
  | 0, k + 1 => by rw [esym_empty]; rfl
  | n + 1, k + 1 => by
    rw [esym_succ, esym_ones n (k + 1), esym_ones n k]
    show _ = castN K (LibBinom.C n k + LibBinom.C n (k + 1))
    rw [LibBinom.castN_add]
    generalize castN K (LibBinom.C n k) = a; generalize castN K (LibBinom.C n (k + 1)) = b; lib_ring

/-- **c_k(I_n) = C(n, k).** -/
theorem c_ident (k n : Nat) : LibCharPolyC.c K k n (LibDet.idM K) = castN K (LibBinom.C n k) := by
  rw [c_diag K k n _ (fun s t h => idM_ne K h)]
  rw [esym_congr K n k _ (fun _ => K.one) (fun i => idM_eq K i), esym_ones]

/-- **c_k(λI_n) = λ^k C(n, k).** -/
theorem c_scal (k n : Nat) (l : R) : LibCharPolyC.c K k n (LibScaleTp.sc K l (LibDet.idM K)) = K.mul (pw K l k) (castN K (LibBinom.C n k)) := by
  rw [LibCoefMinorsCor.c_sc_all, c_ident]

end LibEsymMore

#print axioms LibEsymMore.esym_scale
#print axioms LibEsymMore.esym_ones
#print axioms LibEsymMore.c_ident
#print axioms LibEsymMore.c_scal

#print axioms LibEsymMore.prod_congr
#print axioms LibEsymMore.esym_congr
