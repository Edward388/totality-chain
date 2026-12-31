/-
  lib/DsumCoefAll.lean — T46 shared library, cycle 710 (G585): multiplicativity of coefficients for triangular block diagonals (any k).

    esym_congr_lt   d = d' on [0, n) ⇒ e_k(d) = e_k(d')
    dsum_upper      A, B upper triangular ⇒ A ⊕ B upper triangular
    c_dsum_tri      A, B upper triangular ⇒ c_k(A ⊕ B) = Σ_{a+b=k} c_a(A) c_b(B)
  Lean 4 core only, no axioms.
-/
import lib.EsymConv
import lib.DsumPow

namespace LibDsumCoefAll
open DetChain LibRing LibPrincMinor LibDegSubsets LibTriCoefAll LibEsymRec LibEsymMore LibEsymConv

variable {R : Type} (K : CRing R)

theorem prod_congr_on (d d' : Nat → R) (P : Nat → Prop) (h : ∀ i, P i → d i = d' i) : ∀ l, AllL P l → prodL K d l = prodL K d' l
  | [], _ => rfl
  | a :: l, ⟨h1, h2⟩ => by show K.mul (d a) (prodL K d l) = K.mul (d' a) (prodL K d' l); rw [h a h1, prod_congr_on d d' P h l h2]

theorem esym_congr_lt (n k : Nat) (d d' : Nat → R) (h : ∀ i, i < n → d i = d' i) : esym K n k d = esym K n k d' :=
  SG_congr K n k _ _ (fun f => prod_congr_on K d d' (fun i => i < n) h _ (selL_lt n f))

theorem dsum_upper (n : Nat) (A B : Nat → Nat → R) (hA : ∀ s t, t < s → A s t = K.zero) (hB : ∀ s t, t < s → B s t = K.zero) :
    ∀ s t, t < s → LibEulerSum.dsum K A B n s t = K.zero := by
  intro s t hts
  cases Nat.lt_or_ge s n with
  | inl hs => rw [LibDsumPow.dsum_lo K A B n s t hs (Nat.lt_trans hts hs)]; exact hA s t hts
  | inr hs =>
    obtain ⟨s', rfl⟩ := LibNatSub.le_ex hs
    cases Nat.lt_or_ge t n with
    | inl ht => exact LibDsumPow.dsum_hilo K A B n s' t ht
    | inr ht =>
      obtain ⟨t', rfl⟩ := LibNatSub.le_ex ht
      rw [LibDsumPow.dsum_hi]
      exact hB s' t' (Nat.lt_of_add_lt_add_left hts)

/-- **Triangular block diagonal: c_k(A ⊕ B) = Σ_{a+b=k} c_a(A) c_b(B).** -/
theorem c_dsum_tri (k n m : Nat) (A B : Nat → Nat → R) (hA : ∀ s t, t < s → A s t = K.zero) (hB : ∀ s t, t < s → B s t = K.zero) :
    LibCharPolyC.c K k (n + m) (LibEulerSum.dsum K A B n)
      = rconv K (fun a => LibCharPolyC.c K a n A) (fun b => LibCharPolyC.c K b m B) k := by
  rw [c_upper K k _ _ (dsum_upper K n A B hA hB), esym_conv]
  apply Eq.trans (rconv_ext K _ k _ (fun a => LibCharPolyC.c K a n A) (fun a => by
    rw [c_upper K a n A hA]; exact esym_congr_lt K n a _ _ (fun i hi => LibDsumPow.dsum_lo K A B n i i hi hi)))
  apply rconv_extg; intro b
  rw [c_upper K b m B hB]
  exact esym_congr K m b _ _ (fun i => LibDsumPow.dsum_hi K A B n i i)

end LibDsumCoefAll

#print axioms LibDsumCoefAll.dsum_upper
#print axioms LibDsumCoefAll.c_dsum_tri

#print axioms LibDsumCoefAll.prod_congr_on
#print axioms LibDsumCoefAll.esym_congr_lt
