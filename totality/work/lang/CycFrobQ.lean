/-
  lang/CycFrobQ — Frobenius elements in Gal(ℚ(ζ_p)/ℚ) (P1c'): at a place v of ℚ with N v = a + p q, 1 ≤ a < p,
  every prime 𝔓 of ℚ(ζ_p) above v has Frobenius σ_a (y ↦ y^a).
  In ℤ[y]/(Φ_p), y^(a + p q) = y^a (y^p)^q = y^a, so y^(N v) − y^a is a multiple of Φ_p over ℤ (ZPRed3.zero_dvd), and
  the prime 𝔓 = (p, H) has H | Φ_p mod p.
    zmp_cyc      ZeroIn Φ_p u ⇒ ZeroModP p H u for every 𝔓 = (p, H) of ℚ(ζ_p)
    pow_red      y^(a + p q) ≡ y^a in ℤ[y]/(Φ_p)
    frob_cyc     the Frobenius at 𝔓 | v is σ_a
  Lean 4 core plus lang/CycAll, lang/FrobI; proofs by hand, no axioms.
-/
import lang.CycAll
import lang.FrobI

namespace CycFrobQ

open NumField ZPDeg ZPDeg2 ZPRed ZPRed3 GalFin ZPRing PDiv CycAut QuotRing NFQuot ZPMod CycAll

/-- ZeroIn Φ_p u ⇒ u ≡ 0 modulo every prime of ℚ(ζ_p). -/
theorem zmp_cyc (j : Nat) (hp : PrimeN (j + 1 + 1)) (P : Place (CycloIrr.nfCyc j hp)) (u : ZP)
    (hz : ZeroIn (phi j) u) : ZeroModP P.p P.g u :=
  match zero_dvd (phi j) u (hm j) hz, P.dvd with
  | ⟨q, hq⟩, ⟨q', hq'⟩ => ⟨mulZ q' q, fun i =>
      match peqmod_mul (Int.ofNat P.p) q (mulZ P.g q') (phi j) hq' i with
      | ⟨t, ht⟩ => ⟨-t, by
          rw [hq i, mul_comm_cf q (phi j) i, ← mul_assoc_cf q P.g q' i]
          rw [(by lib_int : cf (mulZ (phi j) q) i - cf (mulZ (mulZ P.g q') q) i
            = -(cf (mulZ (mulZ P.g q') q) i - cf (mulZ (phi j) q) i)), ht]
          lib_int⟩⟩

/-- y^(a + p q) = y^a in ℤ[y]/(Φ_p). -/
theorem pow_red (j a q : Nat) :
    cl j (nz (CycAut.mono a)) = cl j (nz (powZ [0, 1] (a + (j + 1 + 1) * q))) := by
  rw [nz_mono, nz_pow, mpw, mpw]
  show Frobenius.pw (RR j) (cl j Y) a = Frobenius.pw (RR j) (cl j Y) (a + (j + 1 + 1) * q)
  rw [CycRoots.pw_add, ← CycRoots.pw_pw, hw j, CycRoots.pw_one]
  lib_ring

/-- **the Frobenius at 𝔓 | v is σ_a when N v = a + p q**. -/
theorem frob_cyc (j : Nat) (hp : PrimeN (j + 1 + 1)) (v : Place NFQ.nfQ)
    (P : PrimeAbove NFQ.nfQ (CycloIrr.nfCyc j hp) (embQC j hp) v) (a q : Nat) (ha1 : 1 ≤ a) (ha : a < j + 1 + 1)
    (hN : normP v = a + (j + 1 + 1) * q) : Frob P (CycSig.sig j hp a ha1 ha) := by
  refine ⟨fun k h => FrobI.not_dvd_one v.p v.prime.1 k h, ?_⟩
  rw [hN, ← P.samep]
  apply zmp_cyc
  have hz := zin_of_eq j _ _ (pow_red j a q)
  exact zin_peq (phi j) (hm j) _ _ (fun i =>
    (cfA (nz (CycAut.mono a)) (polyR.neg (nz (powZ [0, 1] (a + (j + 1 + 1) * q)))) i).trans
      ((congrArg (fun z => cf (nz (CycAut.mono a)).1 i + z) (cfN (nz (powZ [0, 1] (a + (j + 1 + 1) * q))) i)).trans
        (by
          show cf (nz (CycAut.mono a)).1 i + -cf (nz (powZ [0, 1] (a + (j + 1 + 1) * q))).1 i
            = cf (addZ (CycAut.mono a) (negZ (scZ (Int.ofNat 1) (powZ [0, 1] (a + (j + 1 + 1) * q))))) i
          rw [cf_nz, cf_nz, cf_addZ, cf_negZ, cf_scZ]
          show _ = _ + -(1 * _)
          lib_int))) hz

end CycFrobQ

#print axioms CycFrobQ.zmp_cyc
#print axioms CycFrobQ.pow_red
#print axioms CycFrobQ.frob_cyc
