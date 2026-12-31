/-
  ym/CrsRat — T45, CL1-b3 (Band, large boxes, step 47m-16d): **one block step as one inequality between four partition functions**.
    Crs       w(k, β') F H'^2 ≤ w(k + 1, β) H^2 F' with H, F the half and the full box k at β', H', F' those of the box k + 1 at β (open)
    crs_step  **Crs gives the statement Step of ym/BandStep, for every M**
    blk_crs   the statement Blk of ym/BlkRat gives Crs, so Crs is the weaker of the two
  Every factor per volume drops out, since the volumes on both sides are the same: one full box k and two half boxes k + 1 against two half
  boxes k and one full box k + 1.  No constant has to be the same in two separate bounds.
  Status: Crs is not proved here; Band0, OneCell and T45 stay open.  Lean 4 core only, no axioms.
-/
import ym.BlkRat

namespace CrsRat

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing LimLe
open UVRec (to_sub of_cert)
open SU2Char (cN)
open YMChain (Pos)
open BoxDbl (b2 b2_nn)
open LossFall (Ls fq fq_big)
open LossSplit (hq hq_big)
open FluxSwap (PF)
open ClosedStep (F0 cm sq cm_le le_cg cm_cm sq_cm sq_le cm_mono Nb nb_cm nb_sq pf_nb cm_cancel)
open LinkIntegral (pwR)
open BandStep (Step)
open BlkRat (Blk)

/-- the product of two sequences -/
def mu (a b : Sq) : Sq := fun m => ratR.mul (a m) (b m)

theorem mu_l (a b c : Sq) (hc : Nb c) (h : Le a b) : Le (mu c a) (mu c b) := le_mul a b c hc.bd hc.nn h

theorem nb_mu (a b : Sq) (ha : Nb a) (hb : Nb b) : Nb (mu a b) := ⟨bd_mul _ _ ha.bd hb.bd, fun m => ratO.mul_nonneg _ _ (ha.nn m) (hb.nn m)⟩

/-- **the bound of the loss passes on** -/
theorem pass (H H' F F' : Sq) (p q c : Q) (hF' : Nb F') (p0 : Pos ratR ratO p) (q0 : ratO.le ratR.zero q) (F1 : ∀ m, ratO.le ratR.one (F m))
    (x : Le (cm p (mu F (sq H'))) (cm q (mu F' (sq H)))) (f : Le (sq H) (cm (ratR.mul c p) F)) : Le (sq H') (cm (ratR.mul c q) F') := by
  have s1 := cm_le q q0 _ _ (mu_l _ _ F' hF' f)
  have s2 := le_tran _ _ _ x s1
  have s3 : Le (cm p (mu F (sq H'))) (cm p (mu F (cm (ratR.mul c q) F'))) := le_cg _ _ _ _ (fun _ => rfl) (fun m => by
    show ratR.mul q (ratR.mul (F' m) (ratR.mul (ratR.mul c p) (F m))) = ratR.mul p (ratR.mul (F m) (ratR.mul (ratR.mul c q) (F' m)))
    generalize F m = u
    generalize F' m = v
    lib_ring) s2
  exact le_cancel _ _ F ratR.one one_pos F1 (cm_cancel p p0 _ _ s3)

/-- **one block step between four partition functions (open)** -/
def Crs (w : Nat → Q → Q) (a B : Q) (p : Nat) : Prop := ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le B (b2 g') → b2 g = ratR.add (b2 g') a →
  ∀ k, ratO.le (ratR.add ratR.one (b2 g)) (pwR ratR (cN ratR (2 ^ (k + 1))) p) →
    Le (cm (w k (b2 g')) (mu (PF (fq k) F0 (b2 g')) (sq (PF (hq (k + 1)) F0 (b2 g))))) (cm (w (k + 1) (b2 g)) (mu (PF (fq (k + 1)) F0 (b2 g)) (sq (PF (hq k) F0 (b2 g')))))

/-- **Crs gives Step** -/
theorem crs_step (w : Nat → Q → Q) (a B M : Q) (p : Nat) (a0 : ratO.le ratR.zero a) (w1 : ∀ k x, ratO.le B x → ratO.le ratR.one (w k x))
    (h : Crs w a B p) : Step w a B M p := fun g g' hg hg' hB e k hk c _ f => by
  have r1 := w1 k _ hB
  have r2 : ratO.le ratR.one (w (k + 1) (b2 g)) := w1 (k + 1) _ (by
    rw [e]
    exact ratO.le_trans _ _ _ hB (BandStep.ri _ _ a0))
  exact pass _ _ _ _ _ _ c (pf_nb _ (fq_big (k + 1)) F0 _ (b2_nn g hg)) (HomPos.pos_ge _ r1) (ratO.le_trans _ _ _ one_nn r2)
    (fun m => GSeq.zn_low _ (fq_big k) _ _ m) (h g g' hg hg' hB e k hk) f

/-- the two bounds of a block step give the cross inequality -/
theorem two (H H' F F' : Sq) (P R p q : Q) (hH : Nb H) (hH' : Nb H') (hF : Nb F) (P0 : ratO.le ratR.zero P) (p0 : ratO.le ratR.zero p) (q0 : ratO.le ratR.zero q)
    (a : Le H' (cm P H)) (b : Le (cm R F) F') (d : ratO.le (ratR.mul (ratR.mul P P) p) (ratR.mul q R)) : Le (cm p (mu F (sq H'))) (cm q (mu F' (sq H))) := by
  have s1 := cm_le p p0 _ _ (mu_l _ _ F hF (sq_le H' (cm P H) hH' (nb_cm P P0 H hH) a))
  have s2 : Le (cm p (mu F (sq H'))) (cm (ratR.mul (ratR.mul P P) p) (mu F (sq H))) := le_cg _ _ _ _ (fun _ => rfl) (fun m => by
    show ratR.mul p (ratR.mul (F m) (ratR.mul (ratR.mul P (H m)) (ratR.mul P (H m)))) = ratR.mul (ratR.mul (ratR.mul P P) p) (ratR.mul (F m) (ratR.mul (H m) (H m)))
    generalize F m = u
    generalize H m = v
    lib_ring) s1
  have s3 := cm_mono _ _ d (mu F (sq H)) (nb_mu _ _ hF (nb_sq H hH))
  have s4 := cm_le q q0 _ _ (mu_l _ _ (sq H) (nb_sq H hH) b)
  have s5 : Le (cm (ratR.mul q R) (mu F (sq H))) (cm q (mu F' (sq H))) := le_cg _ _ _ _ (fun m => by
    show ratR.mul q (ratR.mul (sq H m) (ratR.mul R (F m))) = ratR.mul (ratR.mul q R) (ratR.mul (F m) (sq H m))
    generalize F m = u
    generalize sq H m = v
    lib_ring) (fun m => by
    show ratR.mul q (ratR.mul (sq H m) (F' m)) = ratR.mul q (ratR.mul (F' m) (sq H m))
    generalize F' m = u
    generalize sq H m = v
    lib_ring) s4
  exact le_tran _ _ _ s2 (le_tran _ _ _ s3 s5)

/-- **Blk gives Crs** -/
theorem blk_crs (w : Nat → Q → Q) (a B : Q) (p : Nat) (a0 : ratO.le ratR.zero a) (w1 : ∀ k x, ratO.le B x → ratO.le ratR.one (w k x))
    (h : Blk w a B p) : Crs w a B p := fun g g' hg hg' hB e k hk => by
  obtain ⟨P, R, P0, x, y, z⟩ := h g g' hg hg' hB e k hk
  have r1 := w1 k _ hB
  have r2 : ratO.le ratR.one (w (k + 1) (b2 g)) := w1 (k + 1) _ (by
    rw [e]
    exact ratO.le_trans _ _ _ hB (BandStep.ri _ _ a0))
  exact two _ _ _ _ P R _ _ (pf_nb _ (hq_big k) F0 _ (b2_nn g' hg')) (pf_nb _ (hq_big (k + 1)) F0 _ (b2_nn g hg)) (pf_nb _ (fq_big k) F0 _ (b2_nn g' hg')) P0
    (ratO.le_trans _ _ _ one_nn r1) (ratO.le_trans _ _ _ one_nn r2) x y z

end CrsRat
#print axioms CrsRat.mu_l
#print axioms CrsRat.nb_mu
#print axioms CrsRat.pass
#print axioms CrsRat.crs_step
#print axioms CrsRat.two
#print axioms CrsRat.blk_crs
