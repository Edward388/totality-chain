/-
  ym/BlkRat — T45, CL1-b3 (Band, large boxes, step 47m-16c): **a constant per volume cancels in the loss**.
    cancel    H' ≤ P H, R F ≤ F', H^2 ≤ u F and P^2 u ≤ u' R give H'^2 ≤ u' F' (limits of sequences)
    ls_blk    the same for the loss Ls of two boxes at two couplings
    Blk       one block step for the two partition functions: numbers P, R with Z_half(k+1, β) ≤ P Z_half(k, β'),
              R Z_full(k, β') ≤ Z_full(k+1, β) and P^2 w(k, β') ≤ R w(k + 1, β) (open)
    step_blk  **Blk gives the statement Step of ym/BandStep, for every M**
  The full box has twice the volume of the half box, so a factor e^(f V) of a block step enters as P = e^(f V), R = e^(2 f V) and drops
  out of P^2 / R; what is left is the error of the block step, which has to be at most the quotient of the weights.
  Status: Blk is not proved here; it asks an upper and a lower bound with the same constant per volume.  Band0, OneCell and T45 stay
  open.  Lean 4 core only, no axioms.
-/
import ym.BandStep

namespace BlkRat

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing LimLe
open UVRec (to_sub of_cert)
open SU2Char (cN)
open BoxDbl (b2 b2_nn)
open LossFall (Ls fq fq_big)
open LossSplit (hq hq_big)
open FluxSwap (PF)
open ClosedStep (F0 cm sq cm_le le_cg cm_cm sq_cm sq_le cm_mono Nb nb_cm pf_nb)
open LinkIntegral (pwR)
open BandStep (Step)

/-- **the constant cancels** -/
theorem cancel (H H' F F' : Sq) (P R u u' : Q) (hH : Nb H) (hH' : Nb H') (hF : Nb F) (P0 : ratO.le ratR.zero P) (u0 : ratO.le ratR.zero u')
    (a : Le H' (cm P H)) (b : Le (cm R F) F') (c : Le (sq H) (cm u F)) (d : ratO.le (ratR.mul (ratR.mul P P) u) (ratR.mul u' R)) : Le (sq H') (cm u' F') := by
  have s1 := sq_le H' (cm P H) hH' (nb_cm P P0 H hH) a
  have s2 : Le (sq H') (cm (ratR.mul P P) (sq H)) := le_cg _ _ _ _ (fun _ => rfl) (sq_cm P H) s1
  have s3 := cm_le (ratR.mul P P) (ratO.mul_nonneg _ _ P0 P0) _ _ c
  have s4 : Le (cm (ratR.mul P P) (sq H)) (cm (ratR.mul (ratR.mul P P) u) F) := le_cg _ _ _ _ (fun _ => rfl) (cm_cm (ratR.mul P P) u F) s3
  have s5 := cm_mono _ _ d F hF
  have s6 := cm_le u' u0 _ _ b
  have s7 : Le (cm (ratR.mul u' R) F) (cm u' F') := le_cg _ _ _ _ (cm_cm u' R F) (fun _ => rfl) s6
  exact le_tran _ _ _ s2 (le_tran _ _ _ s4 (le_tran _ _ _ s5 s7))

/-- **the loss of two boxes at two couplings** -/
theorem ls_blk (g g' : Q) (hg : ratO.le ratR.zero g) (hg' : ratO.le ratR.zero g') (k j : Nat) (P R u u' : Q) (P0 : ratO.le ratR.zero P) (u0 : ratO.le ratR.zero u')
    (a : Le (PF (hq j) F0 (b2 g)) (cm P (PF (hq k) F0 (b2 g')))) (b : Le (cm R (PF (fq k) F0 (b2 g'))) (PF (fq j) F0 (b2 g)))
    (d : ratO.le (ratR.mul (ratR.mul P P) u) (ratR.mul u' R)) (f : Ls g' k u) : Ls g j u' :=
  cancel _ _ _ _ P R u u' (pf_nb _ (hq_big k) F0 _ (b2_nn g' hg')) (pf_nb _ (hq_big j) F0 _ (b2_nn g hg)) (pf_nb _ (fq_big k) F0 _ (b2_nn g' hg')) P0 u0 a b f d

/-- **one block step for the two partition functions (open)** -/
def Blk (w : Nat → Q → Q) (a B : Q) (p : Nat) : Prop := ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le B (b2 g') → b2 g = ratR.add (b2 g') a →
  ∀ k, ratO.le (ratR.add ratR.one (b2 g)) (pwR ratR (cN ratR (2 ^ (k + 1))) p) → ∃ P R : Q, ratO.le ratR.zero P ∧
    Le (PF (hq (k + 1)) F0 (b2 g)) (cm P (PF (hq k) F0 (b2 g'))) ∧ Le (cm R (PF (fq k) F0 (b2 g'))) (PF (fq (k + 1)) F0 (b2 g)) ∧
    ratO.le (ratR.mul (ratR.mul P P) (w k (b2 g'))) (ratR.mul (w (k + 1) (b2 g)) R)

/-- **Blk gives Step** -/
theorem step_blk (w : Nat → Q → Q) (a B M : Q) (p : Nat) (a0 : ratO.le ratR.zero a) (M0 : ratO.le ratR.zero M) (w1 : ∀ k x, ratO.le B x → ratO.le ratR.one (w k x))
    (h : Blk w a B p) : Step w a B M p := fun g g' hg hg' hB e k hk c hc f => by
  obtain ⟨P, R, P0, x, y, z⟩ := h g g' hg hg' hB e k hk
  have c0 := ratO.le_trans _ _ _ M0 hc
  have w0 : ratO.le ratR.zero (w (k + 1) (b2 g)) := ratO.le_trans _ _ _ one_nn (w1 (k + 1) _ (by
    rw [e]
    exact ratO.le_trans _ _ _ hB (BandStep.ri _ _ a0)))
  refine ls_blk g g' hg hg' k (k + 1) P R _ _ P0 (ratO.mul_nonneg _ _ c0 w0) x y ?_ f
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ z)) ?_
  generalize w (k + 1) (b2 g) = r
  generalize w k (b2 g') = t
  lib_ring

end BlkRat
#print axioms BlkRat.cancel
#print axioms BlkRat.ls_blk
#print axioms BlkRat.step_blk
