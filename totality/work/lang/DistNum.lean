/-
  lang/DistNum — two distinct roots in the number field give an integer relation in ℤ[θ] (LGL P2d-0, T4, Tr23f-3g,
  K7c, MG9c-7b-1). In ℚ[θ] = ℚ[x]/(h) with h irreducible (a field, lang/QuotField), let a ≠ a′ (the zero test of
  a − a′ fails) have numerators P, P′ ∈ ℤ[θ] over k + 1, k′ + 1 (lang/NumExist). The inverse of a − a′ has a
  numerator B over k″ + 1, and in ℤ[θ]
      (P (k′ + 1) − P′ (k + 1)) · B = (k + 1)(k′ + 1)(k″ + 1)                                      (dist_num)
  since its image in ℚ[θ] is (k + 1)(k′ + 1)(k″ + 1)(a − a′)(a − a′)⁻¹ and ℤ[θ] → ℚ[θ] is injective. This is the
  relation (x − y) B = ι D of lang/DistMod.dist_dvd with D = (k + 1)(k′ + 1)(k″ + 1) ≠ 0.
    dist_num
  Lean 4 core plus lang/ConjNum, lang/QuotField; proofs by hand (lib_ring), no axioms.
-/
import lang.ConjNum
import lang.QuotField

namespace DistNum

open DetChain LibRing
open LibInt (intR)
open LibRat (Q ratR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open QuotMap (psi quotMapH)
open KronDivZ (castH)
open RatFieldT (ratFT)
open LocDich (intZT)

/-- **distinct roots give (P (k′+1) − P′ (k+1)) B = (k+1)(k′+1)(k″+1) in ℤ[θ].** -/
theorem dist_num (h : List Int) (hI : ResField.Irr ratR ratFT (h.map castH.f))
    (a a' : QT ratR ratFT.Z (h.map castH.f))
    (hne : (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ
      ((qRing ratR ratFT.Z (h.map castH.f)).add a ((qRing ratR ratFT.Z (h.map castH.f)).neg a')) = false)
    (k k' : Nat) (P P' : QT intR intZT h)
    (hP : psi intR intZT ratR ratFT.Z castH h P = (qRing ratR ratFT.Z (h.map castH.f)).mul
      (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k + 1)))) a)
    (hP' : psi intR intZT ratR ratFT.Z castH h P' = (qRing ratR ratFT.Z (h.map castH.f)).mul
      (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k' + 1)))) a') :
    Exists fun k'' : Nat => Exists fun B : QT intR intZT h =>
      (qRing intR intZT h).mul ((qRing intR intZT h).add ((qRing intR intZT h).mul P ((iota intR intZT h).f (Int.ofNat (k' + 1))))
          ((qRing intR intZT h).neg ((qRing intR intZT h).mul P' ((iota intR intZT h).f (Int.ofNat (k + 1)))))) B
        = (qRing intR intZT h).mul ((qRing intR intZT h).mul ((iota intR intZT h).f (Int.ofNat (k + 1)))
            ((iota intR intZT h).f (Int.ofNat (k' + 1)))) ((iota intR intZT h).f (Int.ofNat (k'' + 1))) := by
  have hinv := (QuotField.quotField ratR ratFT (h.map castH.f) hI).inv_mul
    ((qRing ratR ratFT.Z (h.map castH.f)).add a ((qRing ratR ratFT.Z (h.map castH.f)).neg a')) hne
  obtain ⟨k'', B, hB⟩ := NumExist.num_exists h ((QuotField.quotField ratR ratFT (h.map castH.f) hI).inv
    ((qRing ratR ratFT.Z (h.map castH.f)).add a ((qRing ratR ratFT.Z (h.map castH.f)).neg a')))
  refine ⟨k'', B, ?_⟩
  apply QuotInj.psi_inj intR intZT ratR ratFT.Z castH h ConjNum.cast_inj
  show (quotMapH intR intZT ratR ratFT.Z castH h).f _ = (quotMapH intR intZT ratR ratFT.Z castH h).f _
  rw [(quotMapH intR intZT ratR ratFT.Z castH h).mul, (quotMapH intR intZT ratR ratFT.Z castH h).add,
    (quotMapH intR intZT ratR ratFT.Z castH h).mul, (quotMapH intR intZT ratR ratFT.Z castH h).neg,
    (quotMapH intR intZT ratR ratFT.Z castH h).mul, (quotMapH intR intZT ratR ratFT.Z castH h).mul,
    (quotMapH intR intZT ratR ratFT.Z castH h).mul]
  show (qRing ratR ratFT.Z (h.map castH.f)).mul ((qRing ratR ratFT.Z (h.map castH.f)).add
      ((qRing ratR ratFT.Z (h.map castH.f)).mul (psi intR intZT ratR ratFT.Z castH h P)
        (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k' + 1)))))
      ((qRing ratR ratFT.Z (h.map castH.f)).neg ((qRing ratR ratFT.Z (h.map castH.f)).mul
        (psi intR intZT ratR ratFT.Z castH h P')
        (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k + 1)))))))
      (psi intR intZT ratR ratFT.Z castH h B)
    = (qRing ratR ratFT.Z (h.map castH.f)).mul ((qRing ratR ratFT.Z (h.map castH.f)).mul
        (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k + 1))))
        (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k' + 1)))))
        (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k'' + 1))))
  rw [hP, hP', hB]
  have e : ∀ (c c' c'' x y z : QT ratR ratFT.Z (h.map castH.f)),
      (qRing ratR ratFT.Z (h.map castH.f)).mul ((qRing ratR ratFT.Z (h.map castH.f)).add
        ((qRing ratR ratFT.Z (h.map castH.f)).mul ((qRing ratR ratFT.Z (h.map castH.f)).mul c x) c')
        ((qRing ratR ratFT.Z (h.map castH.f)).neg ((qRing ratR ratFT.Z (h.map castH.f)).mul
          ((qRing ratR ratFT.Z (h.map castH.f)).mul c' y) c)))
        ((qRing ratR ratFT.Z (h.map castH.f)).mul c'' z)
      = (qRing ratR ratFT.Z (h.map castH.f)).mul ((qRing ratR ratFT.Z (h.map castH.f)).mul
          ((qRing ratR ratFT.Z (h.map castH.f)).mul c c') c'')
          ((qRing ratR ratFT.Z (h.map castH.f)).mul z ((qRing ratR ratFT.Z (h.map castH.f)).add x
            ((qRing ratR ratFT.Z (h.map castH.f)).neg y))) := by
    intro c c' c'' x y z
    lib_ring
  rw [e, hinv]
  lib_ring

end DistNum

#print axioms DistNum.dist_num
