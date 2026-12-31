/-
  lib/DsumZero.lean — T46 shared library, cycle 712 (G590): zero blocks and scalar blocks.

    rconv_delta   g = (1, 0, 0, …) ⇒ f ∗ g = f
    c_zero_mat    c₀(0) = 1, c_{k+1}(0) = 0
    c_dsum_zero   c_k(A ⊕ 0_m) = c_k(A)
    c_dsum_scal   c_k(A ⊕ λI_m) = Σ_{a+b=k} c_a(A) λ^b C(m, b)
  Lean 4 core only, no axioms.
-/
import lib.DsumDk

namespace LibDsumZero
open DetChain LibRing LibDet LibEsymConv LibDsumDk

variable {R : Type} (K : CRing R)

theorem rconv_delta (g : Nat → R) (h0 : g 0 = K.one) (h1 : ∀ i, g (i + 1) = K.zero) : ∀ (k : Nat) (f : Nat → R), rconv K f g k = f k
  | 0, f => by show K.mul (f 0) (g 0) = f 0; rw [h0]; generalize f 0 = x; lib_ring
  | k + 1, f => by
    show K.add (K.mul (f 0) (g (k + 1))) (rconv K (fun i => f (i + 1)) g k) = f (k + 1)
    rw [h1 k, rconv_delta g h0 h1 k (fun i => f (i + 1))]; generalize f 0 = x; generalize f (k + 1) = y; lib_ring

def zm : Nat → Nat → R := fun _ _ => K.zero

theorem c_zero_mat0 (m : Nat) : LibCharPolyC.c K 0 m (zm K) = K.one := by
  rw [LibCoefMinors.c_minors, LibDegSubsets.SG_zero_deg K m _ (fun f g h => by unfold LibPrincMinor.PM; rw [LibPrincMinor.selL_congr m f g (fun i _ => h i)])]
  unfold LibPrincMinor.PM
  rw [LibEsymRec.sel_none]
  rfl

theorem c_zero_mat (k m : Nat) : LibCharPolyC.c K (k + 1) m (zm K) = K.zero := by
  have e : LibCharPolyC.c K (k + 1) m (zm K) = LibCharPolyC.c K (k + 1) m (LibScaleTp.sc K K.zero (zm K)) :=
    LibCharCoef.D_ext K m (k + 1) _ _ _ _ K.zero (fun _ _ _ _ => rfl) (fun _ _ _ _ => by show K.neg K.zero = K.neg (K.mul K.zero K.zero); lib_ring) |>
      fun h => by show K.mul _ _ = K.mul _ _; rw [h]
  rw [e, LibCoefMinorsCor.c_sc_all]
  show K.mul (K.mul (pw K K.zero k) K.zero) _ = K.zero
  generalize pw K K.zero k = p; generalize LibCharPolyC.c K (k + 1) m (zm K) = c; lib_ring

/-- **c_k(A ⊕ 0) = c_k(A).** -/
theorem c_dsum_zero (k n m : Nat) (A : Nat → Nat → R) : LibCharPolyC.c K k (n + m) (LibEulerSum.dsum K A (zm K) n) = LibCharPolyC.c K k n A := by
  rw [c_dsum_all, rconv_delta K _ (c_zero_mat0 K m) (fun i => c_zero_mat K i m)]

/-- **c_k(A ⊕ λI) = Σ_{a+b=k} c_a(A) λ^b C(m, b).** -/
theorem c_dsum_scal (k n m : Nat) (A : Nat → Nat → R) (l : R) :
    LibCharPolyC.c K k (n + m) (LibEulerSum.dsum K A (LibScaleTp.sc K l (idM K)) n)
      = rconv K (fun a => LibCharPolyC.c K a n A) (fun b => K.mul (pw K l b) (castN K (LibBinom.C m b))) k := by
  rw [c_dsum_all]
  exact rconv_extg K _ k _ _ (fun b => LibEsymMore.c_scal K b m l)

end LibDsumZero

#print axioms LibDsumZero.c_zero_mat
#print axioms LibDsumZero.c_dsum_zero
#print axioms LibDsumZero.c_dsum_scal

#print axioms LibDsumZero.rconv_delta
#print axioms LibDsumZero.c_zero_mat0
