/-
  lib/CharTriPow.lean — T46 shared library, cycle 748 (G650): characteristic coefficients of powers of a triangular matrix.

    esym_ext_lt   equal for s < n ⇒ equal e_k
    blt_true, blt_false
    c_tri_pow     T upper-triangular (within size n) ⇒ c_k(T^m) = e_k(T₀₀^m, …, T_{n−1,n−1}^m)   (any n, k, m)
  Lean 4 core only, no axioms.
-/
import lib.CharSymDiag
import lib.TriPow

namespace LibCharTriPow
open DetChain LibRing LibSum LibDet LibMat LibPrincMinor

variable {R : Type} (K : CRing R)

theorem prodL_ext (n : Nat) (d d' : Nat → R) (h : ∀ s, s < n → d s = d' s) :
    ∀ l : List Nat, AllL (fun x => x < n) l → LibTriCoefAll.prodL K d l = LibTriCoefAll.prodL K d' l
  | [], _ => rfl
  | a :: l, ⟨ha, hl⟩ => by
    show K.mul (d a) (LibTriCoefAll.prodL K d l) = K.mul (d' a) (LibTriCoefAll.prodL K d' l)
    rw [h a ha, prodL_ext n d d' h l hl]

theorem esym_ext_lt (n k : Nat) (d d' : Nat → R) (h : ∀ s, s < n → d s = d' s) :
    LibTriCoefAll.esym K n k d = LibTriCoefAll.esym K n k d' :=
  LibDegSubsets.SG_congr K n k _ _ (fun f => prodL_ext K n d d' h (selL n f) (selL_lt n f))

theorem blt_true (t s : Nat) (h : t < s) : Nat.blt t s = true := Nat.ble_eq_true_of_le h

theorem blt_false (t s : Nat) (h : ¬ t < s) : Nat.blt t s = false := by
  cases e : Nat.blt t s with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true e) h

/-- **Coefficients of powers of a triangular matrix.** -/
theorem c_tri_pow (n k m : Nat) (T : Nat → Nat → R) (hT : ∀ i j, j < i → i < n → T i j = K.zero) :
    LibCharPolyC.c K k n (mpow (toSemi K) n T m) = LibTriCoefAll.esym K n k (fun s => pw K (T s s) m) := by
  have ⟨hlow, hdiag⟩ := LibTriPow.tri_pow K n T hT m
  let M' : Nat → Nat → R := fun s t => cond (Nat.blt t s) K.zero (mpow (toSemi K) n T m s t)
  have hM : ∀ s t, s < n → t < n → mpow (toSemi K) n T m s t = M' s t := by
    intro s t hs _
    cases Nat.decLt t s with
    | isTrue h => rw [hlow s t h hs]; show K.zero = cond (Nat.blt t s) _ _; rw [blt_true t s h]; rfl
    | isFalse h => show _ = cond (Nat.blt t s) _ _; rw [blt_false t s h]; rfl
  rw [LibCharDiagz.c_ext_all K k n _ M' hM,
    LibTriCoefAll.c_upper K k n M' (fun s t h => by show cond (Nat.blt t s) _ _ = _; rw [blt_true t s h]; rfl)]
  apply esym_ext_lt; intro s hs
  show cond (Nat.blt s s) _ _ = _
  rw [blt_false s s (Nat.lt_irrefl s)]
  exact hdiag s hs

end LibCharTriPow

#print axioms LibCharTriPow.c_tri_pow

#print axioms LibCharTriPow.prodL_ext
#print axioms LibCharTriPow.esym_ext_lt
#print axioms LibCharTriPow.blt_true
#print axioms LibCharTriPow.blt_false
