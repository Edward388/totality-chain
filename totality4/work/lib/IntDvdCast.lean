/-
  lib/IntDvdCast.lean — T46 shared library (G1629): in a ring with 1 ≠ 0 and prime characteristic p,
  an integer whose image is 0 is divisible by p; hence p ∣ N(α) whenever α dies in a residue field of ℤ[ζ_ℓ].

    castN_zero_dvd   castN m = 0 ⇒ m = q·p
    castZ_zero_dvd   castZ x = 0 ⇒ x = q·p   (q ∈ ℤ)
    norm_dvd_ff      LibPhiRed.redP_ex residue fields: red α = 0 ⇒ N(α) = q·p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CharNZ
import lib.DivRem
import lib.NormDivP

namespace LibIntDvdCast
open DetChain LibRing

section Gen
variable {R : Type} (K : CRing R) (p1 : Nat) (hp : LibZp.Prime1 p1) (hch : castN K (p1 + 1) = K.zero) (h10 : K.one ≠ K.zero)

include hp hch h10 in
/-- **castN m = 0 ⇒ p ∣ m.** -/
theorem castN_zero_dvd (m : Nat) (h : castN K m = K.zero) : ∃ q : Nat, m = q * (p1 + 1) := by
  obtain ⟨a, r, hm, hr⟩ := LibDivRem.rem_exists (Nat.succ_pos p1) m
  have hc : castN K r = K.zero := by
    have e : castN K m = K.add (K.mul (castN K a) (castN K (p1 + 1))) (castN K r) := by
      rw [hm, LibRingZ.castN_add' K, LibRingZ.castN_mul' K]
    rw [e, hch] at h
    refine Eq.trans ?_ h
    generalize castN K a = u; generalize castN K r = v; lib_ring
  cases r with
  | zero => exact ⟨a, hm⟩
  | succ r => exact absurd hc (LibCharNZ.castN_ne K p1 hp hch h10 (r + 1) (Nat.succ_pos r) (Nat.le_of_lt_succ hr))

include hp hch h10 in
/-- **castZ x = 0 ⇒ p ∣ x.** -/
theorem castZ_zero_dvd : ∀ x : Int, castZ K x = K.zero → ∃ q : Int, x = LibInt.intR.mul q (Int.ofNat (p1 + 1))
  | .ofNat m, h => by
    obtain ⟨q, hq⟩ := castN_zero_dvd K p1 hp hch h10 m h
    exact ⟨Int.ofNat q, by rw [hq]; rfl⟩
  | .negSucc m, h => by
    have h' : castN K (m + 1) = K.zero := by
      have e : castN K (m + 1) = K.neg (K.neg (castN K (m + 1))) := by generalize castN K (m + 1) = u; lib_ring
      rw [e]; exact (congrArg K.neg h).trans (by lib_ring)
    obtain ⟨q, hq⟩ := castN_zero_dvd K p1 hp hch h10 (m + 1) h'
    refine ⟨LibInt.intR.neg (Int.ofNat q), ?_⟩
    show LibInt.intR.neg (Int.ofNat (m + 1)) = _
    rw [hq, show Int.ofNat (q * (p1 + 1)) = LibInt.intR.mul (Int.ofNat q) (Int.ofNat (p1 + 1)) from rfl]
    generalize Int.ofNat q = u; generalize Int.ofNat (p1 + 1) = v; lib_ring

end Gen

/-- **p ∣ N(α) when α dies in a residue field of characteristic p.** -/
theorem norm_dvd_ff (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))
    (hne : n + 2 ≠ LibEulerCrit.k m + 1) :
    ∃ T : Type, ∃ G : LibKumTower.FFData T, G.p1 = LibEulerCrit.k m ∧ ∃ ζ : T, pw G.K ζ (n + 2) = G.K.one ∧
      LibHeckeHom.IsHom (LibPhiRed.phiR n) G.K (LibPhiRed.redP G.K n ζ) ∧
      ∀ A : LibTPoly.TP Int n, LibPhiRed.redP G.K n ζ A = G.K.zero →
        ∃ q : Int, LibNormPhi.nP n A = LibInt.intR.mul q (Int.ofNat (LibEulerCrit.k m + 1)) := by
  obtain ⟨T, G, hpG, ζ, h1, hh, hn0⟩ := LibNormDivP.redP_norm_ff m hp n hn hl hne
  refine ⟨T, G, hpG, ζ, h1, hh, fun A hA => ?_⟩
  rw [← hpG]
  exact castZ_zero_dvd G.K G.p1 G.hp G.hch G.one_ne _ (hn0 A hA)

end LibIntDvdCast

#print axioms LibIntDvdCast.castN_zero_dvd
#print axioms LibIntDvdCast.castZ_zero_dvd
#print axioms LibIntDvdCast.norm_dvd_ff
