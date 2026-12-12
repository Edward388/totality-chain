/-
  lang/GaussFrob — G1 (T43): Frobenius on the Gauss sum.  g^q = (q/p)·g  in 𝔽_q[C_p].

  p = 2m + 3, q = 2r + 3 distinct primes, χ = (·/p) (QChar), g = Σ_a χ(a) ζ^a ∈ 𝔽_q[C_p] (lang/GroupRing). In characteristic q
    g^q = Σ_a χ(a)^q ζ^{qa} = Σ_a χ(a) ζ^{qa}                      (GroupRingFrob.frob_sum, mono_pow, Fermat t^q = t)
        = Σ_b χ(q⁻¹ b) ζ^b = χ(q) g                                 (reindex a ↦ q a;  χ(q⁻¹) = χ(q))
    gq            the Gauss sum in 𝔽_q[C_p]
    chi_inv       χ(x⁻¹) = χ(x) for x ≠ 0
    coef_frob     the ζ^c coefficient of Σ_a s_a ζ^{qa} is s_{q⁻¹ c}
    gauss_frob    (g^q)(c) = χ(q)·g(c)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.GroupRingFrob
import lang.GaussSum
import lang.HasseDavenport

namespace GaussFrob

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing GroupRingFrob Frobenius QChar ConicSum
open LibRing (castZ castN)

variable (m r : Nat)

/-- the Gauss sum Σ_a χ(a) ζ^a in 𝔽_q[C_p]. -/
def gq : V (Zp (2 * r + 1 + 1)) ((2 * m + 1 + 1) + 1) := tb (2 * m + 1 + 1) (fun a => castZ (ring (2 * r + 1 + 1)) (chi m a))

theorem chi_inv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) :
    chi m (iv m x) = chi m x := by
  have h1 : chi m (iv m x) * chi m x = 1 := by
    rw [← chi_mul m hpr, iv_mul_self m hpr x hx]; exact chi_one m
  have h2 : chi m x * chi m x = 1 := by rw [← chi_mul m hpr]; exact chi_sq m hpr x hx
  calc chi m (iv m x) = chi m (iv m x) * (chi m x * chi m x) := by rw [h2]; lib_int
    _ = (chi m (iv m x) * chi m x) * chi m x := by lib_int
    _ = chi m x := by rw [h1]; lib_int

theorem coef_frob (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (Q : Zp (2 * m + 1 + 1)) (hQ : Q ≠ (ring (2 * m + 1 + 1)).zero)
    (s : Zp (2 * m + 1 + 1) → Zp (2 * r + 1 + 1)) (c : Zp (2 * m + 1 + 1)) :
    sumK (ring (2 * r + 1 + 1)) (fun a => (ring (2 * r + 1 + 1)).mul (s a) (delta (ring (2 * r + 1 + 1)) c ((ring (2 * m + 1 + 1)).mul Q a))) (L (2 * m + 1 + 1)) = s ((ring (2 * m + 1 + 1)).mul (iv m Q) c) := by
  have hQQ := iv_mul_self m hpr Q hQ
  have e := reindex (ring (2 * r + 1 + 1)) _ (CMInert.complete_allZ (2 * m + 1 + 1) (ring (2 * r + 1 + 1))) (fun a => (ring (2 * m + 1 + 1)).mul Q a) (fun b => (ring (2 * m + 1 + 1)).mul (iv m Q) b)
    (fun x => by rw [show (ring (2 * m + 1 + 1)).mul (iv m Q) ((ring (2 * m + 1 + 1)).mul Q x) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m Q) Q) x by lib_ring, hQQ]; lib_ring)
    (fun y => by rw [show (ring (2 * m + 1 + 1)).mul Q ((ring (2 * m + 1 + 1)).mul (iv m Q) y) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m Q) Q) y by lib_ring, hQQ]; lib_ring)
    (fun b => (ring (2 * r + 1 + 1)).mul (delta (ring (2 * r + 1 + 1)) b c) (s ((ring (2 * m + 1 + 1)).mul (iv m Q) b)))
  have e2 : sumK (ring (2 * r + 1 + 1)) (fun a => (ring (2 * r + 1 + 1)).mul (s a) (delta (ring (2 * r + 1 + 1)) c ((ring (2 * m + 1 + 1)).mul Q a))) (L (2 * m + 1 + 1))
      = sumK (ring (2 * r + 1 + 1)) (fun a => (fun b => (ring (2 * r + 1 + 1)).mul (delta (ring (2 * r + 1 + 1)) b c) (s ((ring (2 * m + 1 + 1)).mul (iv m Q) b))) ((ring (2 * m + 1 + 1)).mul Q a)) (L (2 * m + 1 + 1)) :=
    sumK_ext (ring (2 * r + 1 + 1)) _ _ (fun a => by
      show _ = (ring (2 * r + 1 + 1)).mul (delta (ring (2 * r + 1 + 1)) ((ring (2 * m + 1 + 1)).mul Q a) c) (s ((ring (2 * m + 1 + 1)).mul (iv m Q) ((ring (2 * m + 1 + 1)).mul Q a)))
      rw [show (ring (2 * m + 1 + 1)).mul (iv m Q) ((ring (2 * m + 1 + 1)).mul Q a) = a by rw [show (ring (2 * m + 1 + 1)).mul (iv m Q) ((ring (2 * m + 1 + 1)).mul Q a) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m Q) Q) a by lib_ring, hQQ]; lib_ring,
        delta_symm, (ring (2 * r + 1 + 1)).mul_comm]) _
  rw [e2]
  exact e.trans (pick (ring (2 * r + 1 + 1)) _ (CMInert.complete_allZ (2 * m + 1 + 1) (ring (2 * r + 1 + 1))) _ c)

theorem fermat_q (hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1) (x : Zp (2 * r + 1 + 1)) :
    pw (ring (2 * r + 1 + 1)) x (2 * r + 1 + 1 + 1) = x := fermat (2 * r + 1) hq x

/-- **g^q = χ(q)·g** in 𝔽_q[C_p], coefficientwise. -/
theorem gauss_frob (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1)
    (hQ : nsm (ring (2 * m + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (c : Zp (2 * m + 1 + 1)) :
    gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (pw (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)) (gq m r) (2 * r + 1 + 1 + 1)) c
      = (ring (2 * r + 1 + 1)).mul (castZ (ring (2 * r + 1 + 1)) (chi m (nsm (ring (2 * m + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * m + 1 + 1)).one))) (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) c) := by
  have hd := decomp (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r)
  have e1 : gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (pw (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)) (gq m r) (2 * r + 1 + 1 + 1)) c
      = gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (pw (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)) (sumK (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)) (fun a => mono (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) a (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) a)) (L (2 * m + 1 + 1))) (2 * r + 1 + 1 + 1)) c :=
    congrArg (fun u => gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (pw (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)) u (2 * r + 1 + 1 + 1)) c) hd
  rw [e1, frob_sum (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (2 * r + 1) hq (char_p (2 * r + 1 + 1)), gt_sum]
  have e2 : sumK (ring (2 * r + 1 + 1)) (fun a => gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (pw (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)) (mono (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) a (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) a)) (2 * r + 1 + 1 + 1)) c) (L (2 * m + 1 + 1))
      = sumK (ring (2 * r + 1 + 1)) (fun a => (ring (2 * r + 1 + 1)).mul (castZ (ring (2 * r + 1 + 1)) (chi m a)) (delta (ring (2 * r + 1 + 1)) c ((ring (2 * m + 1 + 1)).mul (nsm (ring (2 * m + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * m + 1 + 1)).one) a))) (L (2 * m + 1 + 1)) :=
    sumK_ext (ring (2 * r + 1 + 1)) _ _ (fun a => by
      rw [mono_pow, gt_mono, fermat_q r hq, nsm_eq_mul]
      unfold gq; rw [gt_tb]) _
  rw [e2, coef_frob m r hpr _ hQ (fun a => castZ (ring (2 * r + 1 + 1)) (chi m a)) c, chi_mul m hpr, chi_inv m hpr _ hQ, HasseDavenport.castZ_mul]
  unfold gq; rw [gt_tb]

end GaussFrob

#print axioms GaussFrob.gq
#print axioms GaussFrob.chi_inv
#print axioms GaussFrob.coef_frob
#print axioms GaussFrob.fermat_q
#print axioms GaussFrob.gauss_frob
