/-
  lang/CycPkFrob — Frobenius elements in Gal(ℚ(ζ_(p^(k+1)))/ℚ) (P1j tool J4): at a place v of ℚ with
  N v = a + p^(k+1) q and ab = 1 + pt, every prime 𝔓 above v has Frobenius σ_a (y ↦ y^a).
  In ℤ[y]/(Φ_(p^(k+1))), (y^N − 1) Φ = y^(Np) − 1 gives y^(Np) = 1, so y^(a + Np q) = y^a; hence y^(N v) − y^a is a
  multiple of Φ over ℤ and vanishes modulo every 𝔓.
    F, hmF, embQPk          Φ_(p^(k+1)) as a list; ℚ → ℚ(ζ_(p^(k+1)))
    zmp                      ZeroIn Φ u ⇒ ZeroModP p H u for every 𝔓 = (p, H)
    zin_of_eq, clPhi, hw     classes; Φ ≡ 0; ζ^(Np) = 1
    pow_red, frob_pk         y^(a + Np q) ≡ y^a; the Frobenius at 𝔓 | v is σ_a
  Lean 4 core plus lang/CycPkAut, lang/NFCl, lang/FrobI, lang/CycRoots; proofs by hand (lib_ring), no axioms.
-/
import lang.CycPkAut
import lang.NFCl
import lang.FrobI
import lang.CycRoots

namespace CycPkFrob

open NumField ZPDeg ZPDeg2 ZPRed ZPRed3 GalFin ZPRing PDiv CycAut QuotRing NFQuot ZPMod

/-- Φ_(p^(k+1)) as a list. -/
abbrev F (j k : Nat) : ZP := (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1

theorem hmF (j k : Nat) : Monic (F j k) := CycPk.phiPk_monic j k

/-- ℚ → ℚ(ζ_(p^(k+1))). -/
def embQPk (j k : Nat) (hp : PrimeN (j + 1 + 1)) : Emb NFQ.nfQ (CycPk.nfCycPk j k hp) :=
  ⟨[], 1, Nat.le_refl 1, zin_peq (F j k) (hmF j k) [] _ (fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl) (fun _ => rfl)⟩

/-- ZeroIn Φ u ⇒ u ≡ 0 modulo every prime of ℚ(ζ_(p^(k+1))). -/
theorem zmp (j k : Nat) (hp : PrimeN (j + 1 + 1)) (P : Place (CycPk.nfCycPk j k hp)) (u : ZP)
    (hz : ZeroIn (F j k) u) : ZeroModP P.p P.g u :=
  match zero_dvd (F j k) u (hmF j k) hz, P.dvd with
  | ⟨q, hq⟩, ⟨q', hq'⟩ => ⟨mulZ q' q, fun i =>
      match peqmod_mul (Int.ofNat P.p) q (mulZ P.g q') (F j k) hq' i with
      | ⟨t, ht⟩ => ⟨-t, by
          rw [hq i, mul_comm_cf q (F j k) i, ← mul_assoc_cf q P.g q' i]
          rw [(by lib_int : cf (mulZ (F j k) q) i - cf (mulZ (mulZ P.g q') q) i
            = -(cf (mulZ (mulZ P.g q') q) i - cf (mulZ (F j k) q) i)), ht]
          lib_int⟩⟩

theorem zin_of_eq (j k : Nat) (p q : T) (e : NFCl.cl (F j k) (hmF j k) p = NFCl.cl (F j k) (hmF j k) q) :
    ZeroIn (F j k) (polyR.add p (polyR.neg q)).1 :=
  zin_of_mk (F j k) (hmF j k) _ (by
    show NFCl.cl (F j k) (hmF j k) (polyR.add p (polyR.neg q)) = (NFCl.RR (F j k) (hmF j k)).zero
    rw [NFCl.madd, NFCl.mneg, e]
    lib_ring)

theorem clPhi (j k : Nat) : NFCl.cl (F j k) (hmF j k) (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)) = (NFCl.RR (F j k) (hmF j k)).zero :=
  (congrArg (NFCl.cl (F j k) (hmF j k)) (CycPk.nzv (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)))).symm.trans (NFCl.mkF (F j k) (hmF j k))

/-- **ζ^(Np) = 1**. -/
theorem hw (j k : Nat) : Frobenius.pw (NFCl.RR (F j k) (hmF j k)) (NFCl.cl (F j k) (hmF j k) Y) (((j + 1 + 1) ^ k) * (j + 1 + 1))
    = (NFCl.RR (F j k) (hmF j k)).one := by
  have g := congrArg (NFCl.cl (F j k) (hmF j k)) (geo polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))
  rw [NFCl.mmul, clPhi, NFCl.madd, NFCl.madd, NFCl.mneg,
    NFCl.mpw (F j k) (hmF j k) (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1), NFCl.mpw (F j k) (hmF j k) Y ((j + 1 + 1) ^ k),
    (rfl : NFCl.cl (F j k) (hmF j k) polyR.one = (NFCl.RR (F j k) (hmF j k)).one), CycRoots.pw_pw] at g
  exact CycRoots.eq_of_sub _ _ _ (g.symm.trans (by lib_ring))

/-- y^(a + Np q) = y^a in ℤ[y]/(Φ_(p^(k+1))). -/
theorem pow_red (j k a q : Nat) :
    NFCl.cl (F j k) (hmF j k) (nz (CycAut.mono a))
      = NFCl.cl (F j k) (hmF j k) (nz (powZ [0, 1] (a + ((j + 1 + 1) ^ k) * (j + 1 + 1) * q))) := by
  rw [nz_mono, nz_pow, NFCl.mpw, NFCl.mpw]
  show Frobenius.pw (NFCl.RR (F j k) (hmF j k)) (NFCl.cl (F j k) (hmF j k) Y) a
    = Frobenius.pw (NFCl.RR (F j k) (hmF j k)) (NFCl.cl (F j k) (hmF j k) Y) (a + ((j + 1 + 1) ^ k) * (j + 1 + 1) * q)
  rw [CycRoots.pw_add, ← CycRoots.pw_pw, hw j k, CycRoots.pw_one]
  lib_ring

/-- **the Frobenius at 𝔓 | v is σ_a when N v = a + p^(k+1) q**. -/
theorem frob_pk (j k : Nat) (hp : PrimeN (j + 1 + 1)) (v : Place NFQ.nfQ)
    (P : PrimeAbove NFQ.nfQ (CycPk.nfCycPk j k hp) (embQPk j k hp) v) (a b t q : Nat) (hab : a * b = 1 + (j + 1 + 1) * t)
    (hN : normP v = a + ((j + 1 + 1) ^ k) * (j + 1 + 1) * q) : Frob P (CycPkAut.sigPk j k hp a b t hab) := by
  refine ⟨fun kk h => FrobI.not_dvd_one v.p v.prime.1 kk h, ?_⟩
  rw [hN, ← P.samep]
  apply zmp
  have hz := zin_of_eq j k _ _ (pow_red j k a q)
  exact zin_peq (F j k) (hmF j k) _ _ (fun i =>
    (cfA (nz (CycAut.mono a)) (polyR.neg (nz (powZ [0, 1] (a + ((j + 1 + 1) ^ k) * (j + 1 + 1) * q)))) i).trans
      ((congrArg (fun z => cf (nz (CycAut.mono a)).1 i + z) (cfN (nz (powZ [0, 1] (a + ((j + 1 + 1) ^ k) * (j + 1 + 1) * q))) i)).trans
        (by
          show cf (nz (CycAut.mono a)).1 i + -cf (nz (powZ [0, 1] (a + ((j + 1 + 1) ^ k) * (j + 1 + 1) * q))).1 i
            = cf (addZ (CycAut.mono a) (negZ (scZ (Int.ofNat 1) (powZ [0, 1] (a + ((j + 1 + 1) ^ k) * (j + 1 + 1) * q))))) i
          rw [cf_nz, cf_nz, cf_addZ, cf_negZ, cf_scZ]
          show _ = _ + -(1 * _)
          lib_int))) hz

end CycPkFrob

#print axioms CycPkFrob.F
#print axioms CycPkFrob.hmF
#print axioms CycPkFrob.embQPk
#print axioms CycPkFrob.zmp
#print axioms CycPkFrob.zin_of_eq
#print axioms CycPkFrob.clPhi
#print axioms CycPkFrob.hw
#print axioms CycPkFrob.pow_red
#print axioms CycPkFrob.frob_pk
