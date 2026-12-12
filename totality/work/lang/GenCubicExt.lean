/-
  lang/GenCubicExt — T43, cycle 189: every finite field F of the interface with characteristic p, |F| = q = p^N ≡ 1 (mod 3)
  has a cubic extension of order q³ (of the interface), with characteristic p and ℤ → F[∛c] landing in F.

    fermat_q       a^q = a in F
    noncube        a primitive root g has g^m ≠ 1 (2h = 3m)
    cubic_ext      ∃ G : FF (R × R × R), 2h_G + 1 = q³, p·1 = 0 in G, castZ G z = 0 ⇒ castZ F z = 0

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.GenCubicInst
import lang.FinCyclic
import lang.CubeHasse

namespace GenCubicExt

open FTAChain YMChain FiniteRecChain Frobenius
open LibRing (castZ castN)

variable {R : Type} [DecidableEq R] (F : FinField.FF R)

theorem fermat_q (a : R) : pw F.K a (2 * F.h + 1) = a := by
  by_cases ha : a = F.K.zero
  · rw [ha]; exact HasseCM.pw_zero_succ F.K _
  · show F.K.mul (pw F.K a (2 * F.h)) a = a
    rw [FinCyclic.fermat_ff F a ha, F.K.one_mul]

theorem h_succ : ∃ k, F.h = k + 1 := by
  have hh := FinCyclic.h_pos F
  cases e : F.h with
  | zero => rw [e] at hh; exact absurd hh (Nat.not_succ_le_zero 0)
  | succ k => exact ⟨k, rfl⟩

theorem noncube (m : Nat) (hm : 2 * F.h = 3 * m) : ∃ g, g ≠ F.K.zero ∧ pw F.K g m ≠ F.K.one := by
  match FinCyclic.primitive_root_ff F, h_succ F with
  | ⟨g, hg1, hg2⟩, ⟨h', hh'⟩ =>
    have m0 : m ≠ 0 := fun e => by
      rw [e, hh'] at hm
      exact Nat.noConfusion ((show 2 * (h' + 1) = (2 * h' + 1) + 1 by lib_nat).symm.trans hm)
    refine ⟨g, fun e => ?_, fun e => ?_⟩
    · rw [e, hh', show 2 * (h' + 1) = (2 * h' + 1) + 1 by lib_nat, HasseCM.pw_zero_succ] at hg1
      exact GenCubicInst.one_ne_zero3 F F.K.zero (Prod.ext hg1.symm rfl)
    · match hg2 m e with
      | ⟨k, hk⟩ =>
        cases k with
        | zero => exact m0 (hk.trans (Nat.mul_zero _))
        | succ k =>
          rw [hm] at hk
          have h0 : m + 0 = m + (2 * m + 3 * m * k) := by rw [Nat.add_zero]; exact hk.trans (by lib_nat)
          have h1 := FermatUnique.add_cancel m 0 _ h0
          have h2 := (HasseDavenport.nat_sum_zero (2 * m) (3 * m * k) h1.symm).1
          exact m0 (HasseDavenport.nat_sum_zero m m ((show m + m = 2 * m by lib_nat).trans h2)).1

/-- **Every F of order q = p^N ≡ 1 (mod 3) has a cubic extension of order q³.** -/
theorem cubic_ext (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hch : nsm F.K (j + 1 + 1) F.K.one = F.K.zero)
    (N : Nat) (hq : FrobIter.npow (j + 1 + 1) N = 2 * F.h + 1) (m : Nat) (hm : 2 * F.h = 3 * m) :
    ∃ G : FinField.FF (R × R × R), 2 * G.h + 1 = (2 * F.h + 1) * ((2 * F.h + 1) * (2 * F.h + 1)) ∧
      nsm G.K (j + 1 + 1) G.K.one = G.K.zero ∧ (∀ z : Int, castZ G.K z = G.K.zero → castZ F.K z = F.K.zero) := by
  match h_succ F, noncube F m hm with
  | ⟨h', hh'⟩, ⟨c, hc0, hω⟩ =>
    have hQ : FrobIter.npow (j + 1 + 1) N = 2 * h' + 1 + 1 + 1 := by rw [hq, hh']; lib_nat
    have hfrob : ∀ x : R × R × R, Frobenius.pw (GenCubic.R3 F.K c) x (2 * h' + 1 + 1 + 1) = (x.1, F.K.mul (pw F.K c m) x.2.1, F.K.mul (F.K.mul (pw F.K c m) (pw F.K c m)) x.2.2) := by
      intro x
      rw [← hQ]
      exact GenCubic.frob3G F.K c j hpr hch N m (by rw [hq, hm]) (fun a => by rw [hq]; exact fermat_q F a) x
    have hw3 : F.K.mul (pw F.K c m) (F.K.mul (pw F.K c m) (pw F.K c m)) = F.K.one := by
      rw [show F.K.mul (pw F.K c m) (F.K.mul (pw F.K c m) (pw F.K c m)) = pw F.K (pw F.K c m) 3 by
        show _ = F.K.mul (F.K.mul (F.K.mul F.K.one _) _) _; lib_ring, TwoPower.pwpow, Nat.mul_comm, ← hm]
      exact FinCyclic.fermat_ff F c hc0
    have hR : (2 * h' + 1 + 1 + 1) * (2 * h' + 1 + 1 + 1) * (2 * h' + 1 + 1 + 1)
        = (1 + (2 * h' + 1 + 1 + 1) + (2 * h' + 1 + 1 + 1) * (2 * h' + 1 + 1 + 1)) + (8 * h' * h' * h' + 32 * h' * h' + 40 * h' + 14) := by lib_nat
    refine ⟨GenCubicInst.ffG F c h' (pw F.K c m) hh' hfrob hw3 _ hR hω, ?_, ?_, ?_⟩
    · show 2 * ((4 * h' * h' * h' + 18 * h' * h' + 27 * h' + 12) + 1) + 1 = _
      rw [hh', show 2 * (h' + 1) + 1 = 2 * h' + 1 + 1 + 1 by lib_nat, ← CubicInst.cube_form h']
    · exact GenCubic.char_cubic F.K c (j + 1 + 1) hch
    · intro z hz
      have h1 := congrArg Prod.fst hz
      rw [show castZ (GenCubicInst.ffG F c h' (pw F.K c m) hh' hfrob hw3 _ hR hω).K z = castZ (GenCubic.R3 F.K c) z from rfl,
        CubeHasse.castZ_cubic] at h1
      exact h1

end GenCubicExt

#print axioms GenCubicExt.fermat_q
#print axioms GenCubicExt.h_succ
#print axioms GenCubicExt.noncube
#print axioms GenCubicExt.cubic_ext
