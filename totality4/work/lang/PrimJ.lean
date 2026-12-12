/-
  lang/PrimJ — T49 (general ℓ), cycle 829: **the Jacobi sum is primary**, in computational form.
  In any ring Q (think Q = ℤ[ζ_ℓ]/(1 − ζ)², u = image of a character χ of 𝔽_p), if
    u(0) = 0, u(1) = 1, (u(t) − 1)(u(s) − 1) = 0 for t, s ≠ 0, Σ_t u(t) = 0, (p − 1)·1 = 0 in Q,
  then  Σ_t u(t) u(1 − t) = −1,   i.e.  J(χ, χ) ≡ −1 (mod (1 − ζ)²).
  Proof: u_t u_(1−t) = u_t + u_(1−t) − 1 + (u_t − 1)(u_(1−t) − 1); the last term is 0 for every t (t = 0, 1 by u(0) = 0, u(1) = 1),
  Σ u_(1−t) = Σ u_t = 0 (GroupRing.flip), Σ 1 = p.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.TeichChar3
import lib.RingTac

namespace PrimJ

open ZMod Frobenius YMChain GroupRing

variable {Q : Type} (K : DetChain.CRing Q) (m : Nat)

theorem prim (u : Zp m → Q) (h0 : u (ring m).zero = K.zero) (h1 : u (ring m).one = K.one)
    (hsq : ∀ t s, t ≠ (ring m).zero → s ≠ (ring m).zero → K.mul (K.add (u t) (K.neg K.one)) (K.add (u s) (K.neg K.one)) = K.zero)
    (hs : sumK K u (L m) = K.zero) (hp1 : nsm K m K.one = K.zero) :
    sumK K (fun t => K.mul (u t) (u ((ring m).add (ring m).one ((ring m).neg t)))) (L m) = K.neg K.one := by
  have pt : ∀ t, K.mul (u t) (u ((ring m).add (ring m).one ((ring m).neg t))) =
      K.add (K.add (u t) (u ((ring m).add (ring m).one ((ring m).neg t)))) (K.neg K.one) := fun t => by
    have hz : K.mul (K.add (u t) (K.neg K.one)) (K.add (u ((ring m).add (ring m).one ((ring m).neg t))) (K.neg K.one)) = K.zero := by
      by_cases ht : t = (ring m).zero
      · rw [ht, h0, show (ring m).add (ring m).one ((ring m).neg (ring m).zero) = (ring m).one by lib_ring, h1]
        lib_ring
      · by_cases ht1 : t = (ring m).one
        · rw [ht1, h1]; lib_ring
        · apply hsq t _ ht
          intro h
          apply ht1
          calc t = (ring m).add (ring m).zero t := by lib_ring
            _ = (ring m).add ((ring m).add (ring m).one ((ring m).neg t)) t := by rw [h]
            _ = (ring m).one := by lib_ring
    calc K.mul (u t) (u ((ring m).add (ring m).one ((ring m).neg t)))
        = K.add (K.add (K.add (u t) (u ((ring m).add (ring m).one ((ring m).neg t)))) (K.neg K.one))
            (K.mul (K.add (u t) (K.neg K.one)) (K.add (u ((ring m).add (ring m).one ((ring m).neg t))) (K.neg K.one))) := by lib_ring
      _ = _ := by rw [hz]; lib_ring
  rw [sumK_ext K _ _ pt, sumK_add, sumK_add, hs, flip K m u (ring m).one, hs, Stick1.sumK_negK K (fun _ => K.one)]
  show K.add (K.add K.zero K.zero) (K.neg (sumK K (fun _ : Zp m => K.one) (CMInert.allZ m (m + 1)))) = K.neg K.one
  rw [TeichChar.sum_one_allZ K m (m + 1)]
  show K.add (K.add K.zero K.zero) (K.neg (K.add (nsm K m K.one) K.one)) = K.neg K.one
  rw [hp1]
  lib_ring

end PrimJ

#print axioms PrimJ.prim
