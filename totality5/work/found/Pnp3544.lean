/-
  T330 piece 3544. found/Pnp3544 -- chain 3, step c5d-14f: choosing the moduli bound from the loop's final bounds.
  If the loop's final degree D and the depth of its final norm N are at most e, then N < 2^e, so the three final-value
  hypotheses of vb_ffMsT hold for any Mb with e <= Mb, 16 * 2^e + 4 <= Mb and sqNat P (depth2 (2^e)) <= Mb
  (mb_final). With Pnp3543 this applies to the formula's layer list with e = C^(3^L) (mb_glOf).
    * n_lt_pow, mb_final, mb_glOf.
  CIC dependence: none.
-/
import found.Pnp3543
import lib.acc.AccSeedSize
namespace Found.Pnp3544
set_option autoImplicit false

theorem n_lt_pow (N e : Nat) (h : LibAccAmpDepth.depth N <= e) : N < 2 ^ e :=
  Nat.lt_of_lt_of_le (LibAccAmpDepth.depth_spec N) (Nat.pow_le_pow_right (Nat.le_succ 1) h)

/-- **the three final-value conditions from one exponent bound e.** -/
theorem mb_final (D N e P Mb : Nat) (hD : D <= e) (hN : LibAccAmpDepth.depth N <= e)
    (m1 : e <= Mb) (m2 : 16 * 2 ^ e + 4 <= Mb)
    (m3 : LibAccEvalI.sqNat P (LibAccDepth2.depth2 (2 ^ e)) <= Mb) :
    D <= Mb /\ 16 * N + 4 <= Mb /\ LibAccEvalI.sqNat P (LibAccDepth2.depth2 N) <= Mb := by
  have hl : N <= 2 ^ e := Nat.le_of_lt (n_lt_pow N e hN)
  refine ⟨Nat.le_trans hD m1, Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hl) 4) m2, ?_⟩
  exact Nat.le_trans (LibAccSeedSize.sqNat_mono_j P (LibAccSeedSize.depth2_mono hl)) m3

/-- **the same for the formula's layer list, with e = C^(3^L).** -/
theorem mb_glOf (S : List LibAccTimedSlots.Slot) (R : Nat) (ps : List Nat) (kd K Bw t E N0 L P Mb : Nat)
    (hkd : kd <= K) (hps : forall i, i < R -> LibAccPrimeList.nthD ps i <= K) (hBw : 1 <= Bw)
    (hX : 1 <= LibAccLayerDeg.Eb K t E * (LibAccAmpDepth.depth 5 + LibAccAmpDepth.depth (8 * Bw * (K + 1)) + 1))
    (m1 : (4 * (LibAccLayerDeg.Eb K t E * (LibAccAmpDepth.depth 5 + LibAccAmpDepth.depth (8 * Bw * (K + 1)) + 1)) *
        (2 * LibAccAmpDepth.depth N0 + 4)) ^ (3 ^ L) <= Mb)
    (m2 : 16 * 2 ^ ((4 * (LibAccLayerDeg.Eb K t E * (LibAccAmpDepth.depth 5 + LibAccAmpDepth.depth (8 * Bw * (K + 1)) + 1)) *
        (2 * LibAccAmpDepth.depth N0 + 4)) ^ (3 ^ L)) + 4 <= Mb)
    (m3 : LibAccEvalI.sqNat P (LibAccDepth2.depth2 (2 ^ ((4 * (LibAccLayerDeg.Eb K t E *
        (LibAccAmpDepth.depth 5 + LibAccAmpDepth.depth (8 * Bw * (K + 1)) + 1)) *
        (2 * LibAccAmpDepth.depth N0 + 4)) ^ (3 ^ L)))) <= Mb) :
    (Found.Pnp3514.dnS (LibAccMajFinal.bdOf E (LibAccToLCGL.glOf S R ps kd Bw t L)) 1 N0 L).2.1 <= Mb /\
    16 * (Found.Pnp3514.dnS (LibAccMajFinal.bdOf E (LibAccToLCGL.glOf S R ps kd Bw t L)) 1 N0 L).2.2 + 4 <= Mb /\
    LibAccEvalI.sqNat P (LibAccDepth2.depth2
      (Found.Pnp3514.dnS (LibAccMajFinal.bdOf E (LibAccToLCGL.glOf S R ps kd Bw t L)) 1 N0 L).2.2) <= Mb :=
  have h := Found.Pnp3543.dnS_cube_glOf S R ps kd K Bw t E N0 L hkd hps hBw hX
  mb_final _ _ _ P Mb h.1 h.2 m1 m2 m3

end Found.Pnp3544

#print axioms Found.Pnp3544.n_lt_pow
#print axioms Found.Pnp3544.mb_final
#print axioms Found.Pnp3544.mb_glOf
