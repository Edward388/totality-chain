/-
  lib/NormProd.lean — T46 shared library (G1635): the norm is the product of the evaluations at the roots.
  If φ : R → S is a ring map into a ring without zero divisors (1 ≠ 0) and z_0, …, z_N are distinct roots of G^φ, then
  φ(N(A)) = Π_j A(z_j) for every A ∈ R[x]/(G).

    cancel_l     a ≠ 0, a·x = y·a ⇒ x = y   (NoZD)
    norm_prod    φ(N(A)) = Π_{j≤N} A(z_j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.VandEval

namespace LibNormProd
open DetChain LibRing LibTPoly LibMonicQuot LibQNorm LibQuotEval LibHeckeHom LibVandEval

theorem cancel_l {S : Type} (L : CRing S) (hL : NoZD L) (a x y : S) (ha : a ≠ L.zero) (h : L.mul a x = L.mul y a) : x = y := by
  have e : L.mul a (sub L x y) = L.zero := by
    have e' : L.mul a (sub L x y) = sub L (L.mul a x) (L.mul y a) := by unfold sub; lib_ring
    rw [e', h]; unfold sub; lib_ring
  cases hL _ _ e with
  | inl e1 => exact absurd e1 ha
  | inr e2 =>
    have e3 : x = L.add (sub L x y) y := by unfold sub; lib_ring
    rw [e3, e2]; lib_ring

variable {R S : Type} (K : CRing R) (L : CRing S) (φ : R → S) (hφ : IsHom K L φ)
  (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1)) (z : Nat → S)
  (hz : ∀ j, j < N + 1 → L.add (evS L φ (z j) g (N + 1)) (pw L (z j) (N + 1)) = L.zero)

include hφ hz in
/-- **φ(N(A)) = Π_j A(z_j).** -/
theorem norm_prod (hL : NoZD L) (h10 : L.one ≠ L.zero) (hd : ∀ i j, i < N + 1 → j < N + 1 → i ≠ j → z i ≠ z j)
    (hN : 1 ≤ N) (A : TP R N) :
    φ (normQ K N g hg A) = pF L (fun j => evq K L φ (z j) N A) (N + 1) :=
  cancel_l L hL _ _ _ (LibVandDet.vand_ne L hL h10 (N + 1) z hd) (det_vand_eval K L φ hφ N g hg z hz hN A)

end LibNormProd

#print axioms LibNormProd.cancel_l
#print axioms LibNormProd.norm_prod
