/-
  T330 piece 3543. found/Pnp3543 -- chain 3, step c5d-14e: final loop bounds for window 4's layer lists.
  DNfun2 only uses the length of its layer list, so for any bound list B and layer list Gl the loop dnS from (1, N0)
  after |Gl| steps is DNfun2 (layT Gl []) B 1 N0 (Pnp3541 with len_layT); window 4's dn_cubeN then bounds its final
  degree and final norm depth by C^(3^|Gl|), C = 4 X (2 depth N0 + 4) (dnS_cube_gl). For the formula's layer list
  glOf S R ps kd B t L, window 4's b1_glOf and bx_glOf_m supply both side conditions with
  X = Eb K t E * (depth 5 + depth (8 B (K+1)) + 1) when every modulus index is at most K (dnS_cube_glOf).
    * dnS_cube_gl, dnS_cube_glOf.
  CIC dependence: none.
-/
import found.Pnp3541
import lib.acc.AccConvCube
import lib.acc.AccMixedBX
import lib.acc.AccShortGL
namespace Found.Pnp3543
set_option autoImplicit false
open Found.Pnp3514 (dnS)

/-- **final bounds of the loop for any layer list.** -/
theorem dnS_cube_gl (X : Nat) (hX : 1 <= X) (B : List (Nat × Nat)) (N0 : Nat) (Gl : LibAccTopMajC.GL)
    (hB : LibAccDNBound.B1 B) (hT : LibAccB3Cube.BX X (LibAccTopMajC.layT Gl []) B) :
    (dnS B 1 N0 Gl.length).2.1 <= (4 * X * (2 * LibAccAmpDepth.depth N0 + 4)) ^ (3 ^ Gl.length) /\
    LibAccAmpDepth.depth (dnS B 1 N0 Gl.length).2.2 <= (4 * X * (2 * LibAccAmpDepth.depth N0 + 4)) ^ (3 ^ Gl.length) := by
  have e := Found.Pnp3541.dnS_dnfun (LibAccTopMajC.layT Gl []) B 1 N0
  rw [LibAccConvCube.len_layT Gl []] at e
  have h := LibAccConvCube.dn_cubeN X hX (LibAccTopMajC.layT Gl []) B N0 hB hT
  rw [LibAccConvCube.len_layT Gl []] at h
  rw [e]
  exact h

/-- **the same for the formula's layer list, side conditions from window 4.** -/
theorem dnS_cube_glOf (S : List LibAccTimedSlots.Slot) (R : Nat) (ps : List Nat) (kd K Bw t E N0 L : Nat)
    (hkd : kd <= K) (hps : forall i, i < R -> LibAccPrimeList.nthD ps i <= K) (hBw : 1 <= Bw)
    (hX : 1 <= LibAccLayerDeg.Eb K t E * (LibAccAmpDepth.depth 5 + LibAccAmpDepth.depth (8 * Bw * (K + 1)) + 1)) :
    (dnS (LibAccMajFinal.bdOf E (LibAccToLCGL.glOf S R ps kd Bw t L)) 1 N0 L).2.1 <=
      (4 * (LibAccLayerDeg.Eb K t E * (LibAccAmpDepth.depth 5 + LibAccAmpDepth.depth (8 * Bw * (K + 1)) + 1)) *
        (2 * LibAccAmpDepth.depth N0 + 4)) ^ (3 ^ L) /\
    LibAccAmpDepth.depth (dnS (LibAccMajFinal.bdOf E (LibAccToLCGL.glOf S R ps kd Bw t L)) 1 N0 L).2.2 <=
      (4 * (LibAccLayerDeg.Eb K t E * (LibAccAmpDepth.depth 5 + LibAccAmpDepth.depth (8 * Bw * (K + 1)) + 1)) *
        (2 * LibAccAmpDepth.depth N0 + 4)) ^ (3 ^ L) := by
  have h := dnS_cube_gl _ hX (LibAccMajFinal.bdOf E (LibAccToLCGL.glOf S R ps kd Bw t L)) N0
    (LibAccToLCGL.glOf S R ps kd Bw t L)
    (LibAccShortGL.b1_glOf S R ps kd Bw t E hBw L)
    (LibAccMixedBX.bx_glOf_m S R ps kd K Bw t E hkd hps L [])
  rw [LibAccToLCGL.len_glOf S R ps kd Bw t L] at h
  exact h

end Found.Pnp3543

#print axioms Found.Pnp3543.dnS_cube_gl
#print axioms Found.Pnp3543.dnS_cube_glOf
