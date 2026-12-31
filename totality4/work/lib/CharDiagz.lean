/-
  lib/CharDiagz.lean — T46 shared library, cycle 744 (G641): characteristic coefficients of a diagonalizable matrix = elementary symmetric functions of the eigenvalues.

    c_ext_all      equal entries within the size ⇒ equal c_k (any k)
    dg α           diagonal matrix diag(α)
    c_dg           c_k(diag α) = e_k(α₀, …, α_{n−1})
    c_diagz        PQ = I, PAQ = diag α (within size n) ⇒ c_k(A) = e_k(α)   (any n, k)
  Lean 4 core only, no axioms.
-/
import lib.CharCGSim
import lib.TriCoefAll

namespace LibCharDiagz
open DetChain LibRing LibSum LibDet

variable {R : Type} (K : CRing R)

theorem c_ext_all (k n : Nat) (M M' : Nat → Nat → R) (h : ∀ i j, i < n → j < n → M i j = M' i j) :
    LibCharPolyC.c K k n M = LibCharPolyC.c K k n M' := by
  show K.mul (sg K k) (LibDetPoly.Dn K n (idM K) (LibCharCoef.neg K M) K.zero k)
    = K.mul (sg K k) (LibDetPoly.Dn K n (idM K) (LibCharCoef.neg K M') K.zero k)
  exact congrArg (K.mul (sg K k)) (LibCharCoef.D_ext K n k (idM K) (idM K) (LibCharCoef.neg K M) (LibCharCoef.neg K M') K.zero (fun _ _ _ _ => rfl)
    (fun i j hi hj => by show K.neg (M i j) = K.neg (M' i j); rw [h i j hi hj]))

def dg (α : Nat → R) : Nat → Nat → R := fun s t => cond (Nat.beq s t) (α s) K.zero

theorem beq_self : ∀ s : Nat, Nat.beq s s = true
  | 0 => rfl
  | s + 1 => beq_self s

theorem beq_ne (s t : Nat) (h : s ≠ t) : Nat.beq s t = false := by
  cases e : Nat.beq s t with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem dg_diag (α : Nat → R) (s : Nat) : dg K α s s = α s := by
  show cond (Nat.beq s s) (α s) K.zero = α s; rw [beq_self]; rfl

/-- **c_k(diag α) = e_k(α).** -/
theorem c_dg (k n : Nat) (α : Nat → R) : LibCharPolyC.c K k n (dg K α) = LibTriCoefAll.esym K n k α := by
  rw [LibTriCoefAll.c_diag K k n (dg K α) (fun s t h => by show cond (Nat.beq s t) (α s) K.zero = K.zero; rw [beq_ne s t h]; rfl)]
  exact LibDegSubsets.SG_congr K n k _ _ (fun f => by
    show LibTriCoefAll.prodL K (fun s => dg K α s s) _ = LibTriCoefAll.prodL K α _
    generalize LibPrincMinor.selL n f = l
    induction l with
    | nil => rfl
    | cons a l ih => show K.mul (dg K α a a) _ = K.mul (α a) _; rw [dg_diag, ih])

/-- **Diagonalizable ⇒ c_k = e_k(eigenvalues).** -/
theorem c_diagz (n k : Nat) (A P Q : LibMat.Mat R) (α : Nat → R)
    (hPQ : ∀ i j, i < n → j < n → LibMat.mmul (toSemi K) n P Q i j = idM K i j)
    (hoff : ∀ i j, i < n → j < n → i ≠ j → LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P A) Q i j = K.zero)
    (hdiag : ∀ i, i < n → LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P A) Q i i = α i) :
    LibCharPolyC.c K k n A = LibTriCoefAll.esym K n k α := by
  rw [← LibCharSim.c_sim K n k P Q A hPQ, ← c_dg K k n α]
  apply c_ext_all; intro i j hi hj
  cases Nat.decEq i j with
  | isTrue e => subst e; rw [hdiag i hi, dg_diag]
  | isFalse e => rw [hoff i j hi hj e]; show K.zero = cond (Nat.beq i j) (α i) K.zero; rw [beq_ne i j e]; rfl

end LibCharDiagz

#print axioms LibCharDiagz.c_dg
#print axioms LibCharDiagz.c_diagz

#print axioms LibCharDiagz.c_ext_all
#print axioms LibCharDiagz.beq_self
#print axioms LibCharDiagz.beq_ne
#print axioms LibCharDiagz.dg_diag
