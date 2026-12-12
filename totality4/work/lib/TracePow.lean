/-
  lib/TracePow.lean — T46 shared library (G1642): traces of powers of ζ in ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1), over ℤ:
  Tr(ζ^a) = −1 if ℓ ∤ a and Tr(ζ^a) = ℓ − 1 if ℓ ∣ a.
  Method: in every residue field of odd characteristic p ≠ ℓ, castZ Tr(ζ^a) = Σ_j ζ^(ja) = −1 (TraceFF, GeoRoots),
  so Tr(ζ^a) + 1 is divisible by all such p, hence 0 (IntZeroAllP).

    red_tpow        redP z (t^a) = z^a
    trP_tpow        a = qℓ + r, 0 < r < ℓ ⇒ Tr(ζ^a) = −1
    trP_tpow_mult   Tr(ζ^(qℓ)) = ℓ − 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceFF
import lib.GeoRoots
import lib.IntZeroAllP
import lib.IntDvdCast
import lib.VandEval

namespace LibTracePow
open DetChain LibRing LibTPoly LibKumFrob LibPhiRed LibTracePhi LibSum LibSemi LibMonicQuot

theorem red_tpow {R : Type} (K : CRing R) (n : Nat) (hn : 1 ≤ n) (hK : NoZD K) (z : R) (hz : pw K z (n + 2) = K.one)
    (h1 : z ≠ K.one) (a : Nat) : redP K n z (pw (phiR n) (tt LibInt.intR n) a) = pw K z a := by
  rw [LibFrobCyc.hom_pw (phiR n) K _ (redP_hom K hK n z hz h1)]
  exact congrArg (fun u => pw K u a) (LibVandEval.evq_t LibInt.intR K (castZ K) (LibHeckeHom.castZ_hom K) n hn z)

/-- **Tr(ζ^a) = −1 for ℓ ∤ a.** -/
theorem trP_tpow (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (a q r : Nat) (ha : a = q * (n + 2) + r)
    (hr0 : 0 < r) (hr : r < n + 2) : trP n (pw (phiR n) (tt LibInt.intR n) a) = -1 := by
  have hx := LibIntZeroAllP.zero_of_all (LibInt.intR.add (trP n (pw (phiR n) (tt LibInt.intR n) a)) 1) (n + 2)
    (fun m hpm hne => by
      obtain ⟨T, G, hpG, ζ, h1, h2, _⟩ := redP_ex m hpm n hl (fun e => hne e.symm)
      have hζa : pw G.K ζ a ≠ G.K.one := by
        rw [ha, LibEuler.pw_add_r, Nat.mul_comm, LibEuler.pw_mul_r, h1, LibFermat.pw_one]
        intro e; exact h2 r hr0 hr (by rw [← e]; lib_ring)
      have hc : castZ G.K (LibInt.intR.add (trP n (pw (phiR n) (tt LibInt.intR n) a)) 1) = G.K.zero := by
        rw [show LibInt.intR.add (trP n (pw (phiR n) (tt LibInt.intR n) a)) 1 = trP n (pw (phiR n) (tt LibInt.intR n) a) + 1 from rfl,
          LibCastZ.castZ_add, LibTraceFF.trace_sum_phi G.K G.nozd G.one_ne n hn ζ h1 h2,
          sum_ext_mem (toSemi G.K) _ (fun j => pw G.K (pw G.K ζ (j + 1)) a) (rng (n + 1)) (fun j hj => by
            have hj' := LibBinom.mem_rng hj
            refine red_tpow G.K n hn G.nozd _ ?_ (h2 (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj')) a
            rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, h1]; exact LibFermat.pw_one G.K _),
          LibGeoRoots.conj_pow_sum G.K G.nozd n ζ h1 a hζa]
        show G.K.add (G.K.neg G.K.one) (G.K.add G.K.one G.K.zero) = G.K.zero
        lib_ring
      obtain ⟨q', hq'⟩ := LibIntDvdCast.castZ_zero_dvd G.K G.p1 G.hp G.hch G.one_ne _ hc
      rw [hpG] at hq'
      exact ⟨q', hq'⟩)
  have e : trP n (pw (phiR n) (tt LibInt.intR n) a)
      = LibInt.intR.add (LibInt.intR.add (trP n (pw (phiR n) (tt LibInt.intR n) a)) 1) (LibInt.intR.neg 1) := by
    generalize trP n (pw (phiR n) (tt LibInt.intR n) a) = u; show u = LibInt.intR.add (LibInt.intR.add u LibInt.intR.one) (LibInt.intR.neg LibInt.intR.one)
    lib_ring
  rw [e, hx]; rfl

/-- **Tr(ζ^(qℓ)) = ℓ − 1.** -/
theorem trP_tpow_mult (n : Nat) (hn : 1 ≤ n) (q : Nat) :
    trP n (pw (phiR n) (tt LibInt.intR n) (q * (n + 2))) = Int.ofNat (n + 1) := by
  rw [Nat.mul_comm, LibEuler.pw_mul_r, LibPhiProj.t_pow_phi n hn, LibFermat.pw_one]
  exact trP_one n hn

end LibTracePow

#print axioms LibTracePow.red_tpow
#print axioms LibTracePow.trP_tpow
#print axioms LibTracePow.trP_tpow_mult
