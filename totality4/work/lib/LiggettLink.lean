/-
  lib/LiggettLink.lean — T46 shared library (G1349): the binomial link for Liggett's linear-factor theorem.

  Any commutative ring. For n = m+1+q, k = m+1, z_k = s C(n,k) β_k + t C(n,k−1) β_(k−1):
    absorb_up     (n+1) C(n, m+1) = (q+1) C(n+1, m+1)
    absorb_dn     (n+1) C(n, m)   = (m+1) C(n+1, m+1)
    link          (n+1) z_k = C(n+1,k) · G_k,  G_k = (q+1) s β_k + (m+1) t β_(k−1)   (G of LibLiggettULC1.ulc1)
  So z_k / C(n+1,k) = G_k / (n+1), and LibLiggettULC1.ulc1 is the ULC(n+1) property of (s, t) ⋆ (C(n,·) β).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LiggettULC1
import lib.CentralBinom
import lib.RingZ

namespace LibLiggettLink
open DetChain LibRing LibBinom

variable {R : Type} (K : CRing R)

theorem absorb_dn (m q : Nat) :
    K.mul (castN K (m + 1 + q + 1)) (castN K (C (m + 1 + q) m)) = K.mul (castN K (m + 1)) (castN K (C (m + 1 + q + 1) (m + 1))) := by
  have h := congrArg (castN K) (LibFermat.absorb (m + 1 + q) m)
  rw [LibRingZ.castN_mul', LibRingZ.castN_mul'] at h
  rw [← h]; lib_ring

theorem absorb_up (m q : Nat) :
    K.mul (castN K (m + 1 + q + 1)) (castN K (C (m + 1 + q) (m + 1))) = K.mul (castN K (q + 1)) (castN K (C (m + 1 + q + 1) (m + 1))) := by
  have hp : castN K (C (m + 1 + q + 1) (m + 1)) = K.add (castN K (C (m + 1 + q) m)) (castN K (C (m + 1 + q) (m + 1))) := by
    show castN K (C (m + 1 + q) m + C (m + 1 + q) (m + 1)) = _
    exact LibRingZ.castN_add' K _ _
  have hd := absorb_dn K m q
  have hn : castN K (m + 1 + q + 1) = K.add (castN K (m + 1)) (castN K (q + 1)) := by
    rw [show m + 1 + q + 1 = (m + 1) + (q + 1) by lib_nat]; exact LibRingZ.castN_add' K _ _
  rw [hp] at hd ⊢
  rw [hn] at hd ⊢
  lib_lc K [hd] [K.neg K.one]

/-- **Link**: (n+1) z_k = C(n+1,k) G_k. -/
theorem link (β : Nat → R) (s t : R) (m q : Nat) :
    K.mul (castN K (m + 1 + q + 1))
      (K.add (K.mul (K.mul s (castN K (C (m + 1 + q) (m + 1)))) (β (m + 1))) (K.mul (K.mul t (castN K (C (m + 1 + q) m))) (β m)))
    = K.mul (castN K (C (m + 1 + q + 1) (m + 1)))
      (K.add (K.mul (K.mul (castN K (q + 1)) s) (β (m + 1))) (K.mul (K.mul (castN K (m + 1)) t) (β m))) := by
  have hu := absorb_up K m q
  have hd := absorb_dn K m q
  lib_lc K [hu, hd] [K.mul s (β (m + 1)), K.mul t (β m)]

end LibLiggettLink

#print axioms LibLiggettLink.absorb_dn
#print axioms LibLiggettLink.absorb_up
#print axioms LibLiggettLink.link
