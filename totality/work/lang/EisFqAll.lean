/-
  lang/EisFqAll — T49: **Eisenstein's reciprocity at every prime above q, of any residue degree f** (q^f = ℓM + 1,
  f ≥ 1). No extension field is built: in E = 𝔽_q[C_ℓ] every element satisfies y^(q^f) = y (lang/GrFrobPer); the
  greedy atom u below u0 = (1 − σ)^(q^f − 1) gives the corner ring uE without zero divisors, of characteristic q, with
  z = uσ of order ℓ (lang/AtomZ, lang/SubField), and lang/EisFqF applies to it.
    eis_all
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.AtomZ
import lang.EisFqF

namespace EisFqAll

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob SubField AtomList AtomZ

/-- **Reciprocity at primes of any residue degree.** -/
theorem eis_all (j Mp ms t h' : Nat) (hM' : Mp + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (hNj : j + 1 + 1 = (ms + 1 + 1 + 1 + 1) * (t + 1)) (hh : ms + 1 + 1 + 1 = (h' + 1) + (h' + 1))
    (α : V Int (ms + 1 + 1 + 1 + 1)) (iv : Zp (ms + 1 + 1 + 1) → Zp (ms + 1 + 1 + 1))
    (hNα : ModN.ModN (ms + 1 + 1 + 1) (NormEval.nrm (ms + 1 + 1 + 1) α
        (BbarVal.nlist (ms + 1 + 1 + 1) iv (StickQs.qsL (ms + 1 + 1) 0 (ms + 1 + 1) (h' + 1))))
      (nsm (gring LibInt.intR (ms + 1 + 1 + 1)) (j + 1 + 1 + 1) (gring LibInt.intR (ms + 1 + 1 + 1)).one))
    (h0 : RedP2.red (j + 1) Mp (ConjUnit.Y Mp (ms + 1 + 1 + 1) (TeichN.psiN (j + 1) Mp (ms + 1) (t + 1) g) α
        (ring (ms + 1 + 1 + 1)).one) = (ring (j + 1 + 1)).zero)
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hq2 : k' + 1 + 1 ≠ 2) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ e = (ms + 1 + 1 + 1 + 1) * M + 1)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs' : M = (k' + 1) * s)
    (k : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < ms + 1 + 1 + 1 + 1 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1))
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    (hc0 : nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one ≠ (ring (ms + 1 + 1 + 1)).zero)
    (hprim : PrimAlpha1.Prim (ms + 1 + 1) α)
    (e0 : Nat) (he : e = e0 + 1) :
    ∃ (T : Type) (F : CRing T) (dec : DecidableEq T), NoZD F ∧ nsm F (k' + 1 + 1) F.one = F.zero ∧
      ∃ z, pw F z (ms + 1 + 1 + 1 + 1) = F.one ∧ z ≠ F.one ∧ pw F z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z) dec
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M))
          (ms + 1 + 1 + 1))
      = pw F z ((1 * k 1) * (ms + 1 + 1 + 1))  := by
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
    exact ⟨_, SubRing.sub (gring (ring (k' + 1)) (ms + 1 + 1 + 1)) _ hu, inferInstance, hF, hpF, z, hz, hz1,
      EisFqF.eis_fqF j Mp ms t h' hM' hpr g hg hℓ hNj hh α iv hNα h0 k' hq hq2 (e0 + 1) hQ M hqn hp s hs' k hk gl hgl hc0
        hprim _ hF h10 inferInstance hpF z hz hz1⟩

end EisFqAll

#print axioms EisFqAll.eis_all
