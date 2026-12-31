/-
  bsd/GaussNormP.lean — BSD goal BB-1q-5a (the primary elements of prime norm, for the Hecke character of
  y^2 = x^3 - x): if pi is primary of prime norm p, then the primary Gaussian integers of norm p are exactly pi and
  its conjugate. So the sum of psi over the primary elements of norm p is pi + conj pi = a_p(E32) at a split prime
  (bsd/LocalCoef.split_local), the first case of the global coefficient identity.
    conj_primary   the conjugate of a primary element is primary
    norm_conj      N(conj a) = N(a)
    pi_of          a primary element of prime norm p > 1 satisfies GaussPrimUniq.PI
    norm_p         N(alpha) = N(pi) = p prime, both primary  ==>  alpha = pi or alpha = conj pi
  Lean 4 core plus bsd/GaussPrimUniq, bsd/GaussIrr. Proofs by hand.
-/
import bsd.GaussPrimUniq
import bsd.GaussIrr

namespace GaussNormP
open LibInt EulerMatch GaussEuclid GaussNorm GaussPrime GaussPrimUniq

/-- **The conjugate of a primary element is primary.** -/
theorem conj_primary (a : Int × Int) (h : GaussPrimFac.Primary a) : GaussPrimFac.Primary (conj a) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨c, w, h1, h2⟩ := h
  refine ⟨-c, w - c, ?_, ?_⟩
  · show -y = 2 * -c
    have e : y = 2 * c := h1
    rw [e]
    lib_int
  · show x + -y = 1 + 4 * (w - c)
    have e1 : y = 2 * c := h1
    have e2 : x + y = 1 + 4 * w := h2
    have e3 : x = 1 + 4 * w - 2 * c := by
      rw [← e2, e1]
      lib_int
    rw [e3, e1]
    lib_int

/-- N(conj a) = N(a). -/
theorem norm_conj (a : Int × Int) : gnormI (conj a) = gnormI a := by
  obtain ⟨x, y⟩ := a
  show x * x + -y * -y = x * x + y * y
  lib_int

/-- A primary element of prime norm p > 1 is a primary irreducible of norm > 1. -/
theorem pi_of (a : Int × Int) (p : Nat) (hp : ∀ x y : Nat, x * y = p → x = 1 ∨ y = 1) (h1 : 1 < p)
    (ha : GaussPrimFac.Primary a) (hn : gnormI a = Int.ofNat p) : PI a :=
  ⟨GaussIrr.irr_of_prime a p hn hp, ha, p, h1, hn⟩

/-- **The primary elements of prime norm p are pi and conj pi.** -/
theorem norm_p (p : Nat) (hp : ∀ x y : Nat, x * y = p → x = 1 ∨ y = 1) (h1 : 1 < p) (pi alpha : Int × Int)
    (hpi : GaussPrimFac.Primary pi) (hal : GaussPrimFac.Primary alpha) (npi : gnormI pi = Int.ofNat p)
    (nal : gnormI alpha = Int.ofNat p) : alpha = pi ∨ alpha = conj pi := by
  have Pa : PI alpha := pi_of alpha p hp h1 hal nal
  have Pp : PI pi := pi_of pi p hp h1 hpi npi
  have Pc : PI (conj pi) := pi_of (conj pi) p hp h1 (conj_primary pi hpi) (by rw [norm_conj]; exact npi)
  have hd : GDvd alpha (gmul pi (conj pi)) := by
    refine ⟨conj alpha, ?_⟩
    rw [conj_mul pi, conj_mul alpha, npi, nal]
  cases gauss_euclid alpha pi (conj pi) Pa.1 hd with
  | inl h => exact Or.inl (assoc_eq alpha pi Pa Pp h)
  | inr h => exact Or.inr (assoc_eq alpha (conj pi) Pa Pc h)

end GaussNormP

#print axioms GaussNormP.conj_primary
#print axioms GaussNormP.norm_conj
#print axioms GaussNormP.pi_of
#print axioms GaussNormP.norm_p
