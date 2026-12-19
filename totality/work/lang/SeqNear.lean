/-
  lang/SeqNear — the Newton sequence stays near its start (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward Tower.galois:
  distinct roots give distinct root sequences). For the explicit Newton sequence of lang/HenselRootC over any
  commutative ring, every step changes the point by a multiple of c l (HenselRootC.seqR_diff), so
      a_N = a_0 + (c l) z_N   for every N                                                           (seq_near)
  and two such sequences (same c, l) that meet at some N start congruent modulo c l (seq_meet): in the layer with
  c = ι(L^δ), l = ι(L), points starting apart modulo L^(δ+1) never meet.
    seq_near, seq_meet
  Lean 4 core plus lang/HenselRootC; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselRootC
import lib.RingTac

namespace SeqNear

open DetChain LibRing LibPoly HenselPoly
open HenselRootC (seqR seqR_diff)

section
variable {R : Type} (K : CRing R)

/-- **every point of the Newton sequence is the start plus a multiple of c l.** -/
theorem seq_near (p : List R) (u c l t Q0 : R) (st0 : R × R × R × R) :
    ∀ N, Exists fun z : R => (seqR K p u c l t Q0 st0 N).1 = K.add st0.1 (K.mul (K.mul c l) z)
  | 0 => ⟨K.zero, by
      show st0.1 = K.add st0.1 (K.mul (K.mul c l) K.zero)
      lib_ring⟩
  | N + 1 => by
    obtain ⟨z, hz⟩ := seq_near p u c l t Q0 st0 N
    have hd := seqR_diff K p u c l t Q0 st0 N
    refine ⟨K.add z (K.neg (K.mul (K.mul Q0 (pw K l N)) (K.mul (seqR K p u c l t Q0 st0 N).2.1 u))), ?_⟩
    have e : (seqR K p u c l t Q0 st0 (N + 1)).1
        = K.add (sub K (seqR K p u c l t Q0 st0 (N + 1)).1 (seqR K p u c l t Q0 st0 N).1)
            (seqR K p u c l t Q0 st0 N).1 := by
      show _ = K.add (K.add _ (K.neg _)) _
      lib_ring
    rw [e, hd, hz]
    lib_ring

/-- **two Newton sequences that meet start congruent modulo c l.** -/
theorem seq_meet (p p' : List R) (u u' c l t t' Q0 Q0' : R) (st0 st0' : R × R × R × R) (N : Nat)
    (h : (seqR K p u c l t Q0 st0 N).1 = (seqR K p' u' c l t' Q0' st0' N).1) :
    Exists fun w : R => st0.1 = K.add st0'.1 (K.mul (K.mul c l) w) := by
  obtain ⟨z, hz⟩ := seq_near K p u c l t Q0 st0 N
  obtain ⟨z', hz'⟩ := seq_near K p' u' c l t' Q0' st0' N
  refine ⟨K.add z' (K.neg z), ?_⟩
  have e : st0.1 = K.add (K.add st0.1 (K.mul (K.mul c l) z)) (K.neg (K.mul (K.mul c l) z)) := by lib_ring
  rw [e, ← hz, h, hz']
  lib_ring

end

end SeqNear

#print axioms SeqNear.seq_near
#print axioms SeqNear.seq_meet
