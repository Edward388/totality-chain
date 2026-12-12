/-
  lang/EisCorner — T49 (assembly tool for products, ℓ general): **the residue field of lang/EisFqAll, chosen before α**.
  The corner ring uE of E = 𝔽_q[C_ℓ] (greedy atom below (1 − σ)^(q^f − 1)) has no zero divisors, characteristic q,
  1 ≠ 0, and z = uσ has order ℓ; it depends only on q, ℓ and f, so lang/EisFqF and lang/EisFProd can use one F for all
  factors of α.
    corner
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.AtomZ
import lang.EisFqF

namespace EisCorner

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob SubField AtomList AtomZ

/-- **a target F ⊇ 𝔽_q without zero divisors, with an element of order ℓ**, from q^f = ℓM + 1. -/
theorem corner (ms k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (e M : Nat)
    (hqn : (k' + 1 + 1) ^ e = (ms + 1 + 1 + 1 + 1) * M + 1) (e0 : Nat) (he : e = e0 + 1) :
    ∃ (T : Type) (F : CRing T) (_ : DecidableEq T), NoZD F ∧ F.one ≠ F.zero ∧ nsm F (k' + 1 + 1) F.one = F.zero ∧
      ∃ z, pw F z (ms + 1 + 1 + 1 + 1) = F.one ∧ z ≠ F.one := by
  subst he
  match TwistPhi.pow_succ_ex (k' + 1) e0 with
  | ⟨N, hN⟩ =>
    have hM : ∀ y, pw (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) y ((N * (k' + 1 + 1) + k') + 1 + 1) = y := fun y => by
      rw [show (N * (k' + 1 + 1) + k') + 1 + 1 = (k' + 1 + 1) ^ (e0 + 1) by
        show _ = (k' + 1 + 1) ^ e0 * (k' + 1 + 1)
        rw [hN]
        lib_nat]
      exact GrFrobPer.gr_per k' hq (ms + 1 + 1 + 1) (e0 + 1) M hqn y
    have hall : ∀ y, memL y (elsL (CMInert.allZ (k' + 1) (k' + 1 + 1)) (ms + 1 + 1 + 1 + 1)) := fun y =>
      mem_of_complete _ (compL _ (CMInert.complete_allZ (k' + 1) LibInt.intR) _) y
    have hy1 := y1_ne k' (ms + 1 + 1) hq
    have hu0 := gp_ne (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) (N * (k' + 1 + 1) + k') hM _ hy1
    have huu := gp_idem (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) (N * (k' + 1 + 1) + k') hM
      ((gring (ring (k' + 1)) (ms + 1 + 1 + 1)).add (gring (ring (k' + 1)) (ms + 1 + 1 + 1)).one
        ((gring (ring (k' + 1)) (ms + 1 + 1 + 1)).neg (sig k' (ms + 1 + 1))))
    have hspec := atom_spec (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) (N * (k' + 1 + 1) + k')
      (elsL (CMInert.allZ (k' + 1) (k' + 1 + 1)) (ms + 1 + 1 + 1 + 1)) _ hM hu0 huu
    have hu := atom_idem (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) (N * (k' + 1 + 1) + k')
      (elsL (CMInert.allZ (k' + 1) (k' + 1 + 1)) (ms + 1 + 1 + 1 + 1)) _ hM hu0 huu
    have hF := nozd_sub (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) (N * (k' + 1 + 1) + k')
      (elsL (CMInert.allZ (k' + 1) (k' + 1 + 1)) (ms + 1 + 1 + 1 + 1)) _ hM hall hu0 huu
    have h10 : (SubRing.sub (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) _ hu).one ≠ (SubRing.sub (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) _ hu).zero :=
      fun h => hspec.1 (congrArg Subtype.val h)
    have hpF := SubRing.char_sub (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) _ hu (k' + 1 + 1)
      (GroupRingFrob.char_G (ring (k' + 1)) (ms + 1 + 1 + 1) _ (ZMod.char_p (k' + 1)))
    let z : {y // (gring (ring (k' + 1)) (ms + 1 + 1 + 1)).mul (atom (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) (N * (k' + 1 + 1) + k')
        (elsL (CMInert.allZ (k' + 1) (k' + 1 + 1)) (ms + 1 + 1 + 1 + 1))
        (gp (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) (N * (k' + 1 + 1) + k')
          ((gring (ring (k' + 1)) (ms + 1 + 1 + 1)).add (gring (ring (k' + 1)) (ms + 1 + 1 + 1)).one
            ((gring (ring (k' + 1)) (ms + 1 + 1 + 1)).neg (sig k' (ms + 1 + 1)))))) y = y} :=
      ⟨(gring (ring (k' + 1)) (ms + 1 + 1 + 1)).mul (atom (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) (N * (k' + 1 + 1) + k')
        (elsL (CMInert.allZ (k' + 1) (k' + 1 + 1)) (ms + 1 + 1 + 1 + 1))
        (gp (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) (N * (k' + 1 + 1) + k')
          ((gring (ring (k' + 1)) (ms + 1 + 1 + 1)).add (gring (ring (k' + 1)) (ms + 1 + 1 + 1)).one
            ((gring (ring (k' + 1)) (ms + 1 + 1 + 1)).neg (sig k' (ms + 1 + 1)))))) (sig k' (ms + 1 + 1)),
        by rw [← (gring (ring (k' + 1)) (ms + 1 + 1 + 1)).mul_assoc, hu]⟩
    have hz : pw (SubRing.sub (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) _ hu) z (ms + 1 + 1 + 1 + 1)
        = (SubRing.sub (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) _ hu).one :=
      Subtype.ext ((SubRing.pw_val _ _ hu z (ms + 1 + 1 + 1)).trans
        (z_pow (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) _ hu (sig k' (ms + 1 + 1)) (ms + 1 + 1 + 1) (sig_pow k' (ms + 1 + 1))))
    have hz1 : z ≠ (SubRing.sub (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) _ hu).one := fun h =>
      z_ne (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) (N * (k' + 1 + 1) + k') _ _ _ hspec.1 hspec.2.2.1 rfl
        (sig k' (ms + 1 + 1)) rfl (congrArg Subtype.val h)
    exact ⟨_, SubRing.sub (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) _ hu, inferInstance, hF, h10, hpF, z, hz, hz1⟩

end EisCorner

#print axioms EisCorner.corner
