/-
  ym/ObsHalf — T45, CL3, local observables, step 5: the mean of a product of plaquettes under the doubling of the time, from the loss.
    kx_mj     blocks of 2^s steps: the numbers of steps are again powers of 2
    ob_half   if the loss of the time side is at most 1 + e, (1 + e) e² ≤ 1, then |a A − c| ≤ e A² for every product of plaquettes in a time
              interval of m + 1 steps
    ob_side   **box with sides sd a, sd b, sd d, sd t, t + 1 = 2^(s+i+2), loss at most 1 + e, e ≤ 1/2, in the direction 3:  for every product of
              plaquettes, of any planes, at the times 0, ..., 2^s − 1 the insertions a, c before and after the doubling of the side 3
              satisfy |a A − c| ≤ e A²**
  A is the partition function before the doubling, so the mean changes by at most about e, for any number of plaquettes and at every coupling.
  The loss is a hypothesis.  The inequalities are those of the limits of the truncation.  Lean 4 core only, no axioms.
-/
import ym.ObsMean
import ym.SixPlane

namespace ObsHalf

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct TrBox TrFlux LimLe GSeq BoxIter
open RadMom (ab)
open LinkIntegral (pwR)
open BoxDbl (b2 An)
open ClosedStep (cm sq le_cg sd sd_big F0)
open SideLim (dd)
open FluxSwap (PF s0 s0_ab pn_0)
open ClosedCyc (l le_dec)
open TimeDecay (pw pw_nn)
open WedgeConv (Mj)
open ExpLoss (Lz o1)
open LocIns (kx)
open ObsBox (Ob Ok oq)
open ObsMean (kx_t1 ob_eps)
open SixPlane (root_pw pw_neg const an_nn)

theorem kx_mj (s : Nat) : ∀ k, kx (Mj s) (Mj k) = Mj (s + k)
  | 0 => rfl
  | k + 1 => by
    show kx (Mj s) (PairBox.t1 (Mj k)) = Mj (s + k) + Mj (s + k) + 1
    rw [kx_t1, kx_mj s k]

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2)
include hg hσ hL

/-- **the change of the insertion under the doubling of the time** -/
theorem ob_half (m : Nat) (w : Ob) (hw : Ok L m w) (i r R : Nat) (hr : r = Mj (i + 2)) (hR : R = kx m r) (e : Q) (h0 : ratO.le ratR.zero e) (h1 : ratO.le e ratR.one)
    (hs : ratO.le (ratR.mul (ratR.add ratR.one e) (ratR.mul e e)) ratR.one) (h : Le (sq (An L g σ (dd R))) (cm (ratR.add ratR.one e) (An L g σ (dd (dd R))))) :
    Le (fun q => ratR.mul (oq L g σ (dd (dd R)) w q) (An L g σ (dd (dd R)) q)) (fun q => ratR.add (oq L g σ (dd (dd (dd R))) w q) (ratR.mul e (sq (An L g σ (dd (dd R))) q))) ∧
    Le (oq L g σ (dd (dd (dd R))) w) (fun q => ratR.add (ratR.mul (oq L g σ (dd (dd R)) w q) (An L g σ (dd (dd R)) q)) (ratR.mul e (sq (An L g σ (dd (dd R))) q))) := by
  have hA := TimeDecay.dbl L g σ hg hσ R e h1 h0 (an_nn L g σ hg hσ hL (dd R + dd R)) h
  have q : Le (fun q => pw (ratR.add (ratR.mul (oq L g σ (dd (dd R)) w q) (An L g σ (dd (dd R)) q)) (ratR.neg (oq L g σ (dd (dd (dd R))) w q))) (i + 2 + 1))
      (cm (ratR.mul (ratR.add ratR.one e) (ratR.mul (pwR ratR (ratR.mul e e) (Mj (i + 2))) (pwR ratR (ratR.mul e e) (Mj (i + 2))))) (fun q => pw (sq (An L g σ (dd (dd R))) q) (i + 2 + 1))) :=
    ob_eps L g σ hg hσ hL m w hw (i + 2) (dd r) (dd R) (by rw [hr]) (by rw [hR]; exact (kx_t1 m r).symm) (ratR.add ratR.one e) (ratR.mul e e) (SphPos.sq0 e) h hA
  have ne : ∀ q, ratO.le ratR.zero (ratR.mul e (sq (An L g σ (dd (dd R))) q)) := fun q => ratO.mul_nonneg _ _ h0 (SphPos.sq0 _)
  have q2 : Le (fun q => pw (ratR.add (ratR.mul (oq L g σ (dd (dd R)) w q) (An L g σ (dd (dd R)) q)) (ratR.neg (oq L g σ (dd (dd (dd R))) w q))) (i + 2 + 1))
      (fun q => pw (ratR.mul e (sq (An L g σ (dd (dd R))) q)) (i + 2 + 1)) := by
    refine le_tran _ _ _ q (le_of _ _ (fun q => ?_))
    rw [OpPow.pw_mul]
    exact GramCorr.mr _ _ _ (const e h0 h1 hs i) (pw_nn _ (SphPos.sq0 _) (i + 2 + 1))
  have u1 := root_pw _ _ ne (i + 2 + 1) q2
  have u2 := root_pw (fun q => ratR.neg (ratR.add (ratR.mul (oq L g σ (dd (dd R)) w q) (An L g σ (dd (dd R)) q)) (ratR.neg (oq L g σ (dd (dd (dd R))) w q)))) _ ne (i + 2 + 1)
    (le_cg _ _ _ _ (fun q => (pw_neg _ (i + 2)).symm) (fun _ => rfl) q2)
  constructor
  · refine le_cg _ _ _ _ (fun q => ?_) (fun q => ratR.add_comm _ _) (le_add _ _ _ _ u1 (le_ref (oq L g σ (dd (dd (dd R))) w)))
    generalize ratR.mul (oq L g σ (dd (dd R)) w q) (An L g σ (dd (dd R)) q) = x
    generalize oq L g σ (dd (dd (dd R))) w q = y
    lib_ring
  · refine le_cg _ _ _ _ (fun q => ?_) (fun q => ratR.add_comm _ _) (le_add _ _ _ _ u2 (le_ref (fun q => ratR.mul (oq L g σ (dd (dd R)) w q) (An L g σ (dd (dd R)) q))))
    generalize ratR.mul (oq L g σ (dd (dd R)) w q) (An L g σ (dd (dd R)) q) = x
    generalize oq L g σ (dd (dd (dd R))) w q = y
    lib_ring

end

/-- **the doubling of the side 3, any product of plaquettes** -/
theorem ob_side (g : Q) (hg : ratO.le ratR.zero g) (a b d s i t : Nat) (ht : t = Mj (s + (i + 2))) (x0 x1 x2 e : Q) (h : Lz g (a, b, d, t) x0 x1 x2 e) (h0 : ratO.le ratR.zero e)
    (h1 : ratO.le e (l 5000)) (w : Ob) (hw : Ok (sd a, sd b, sd d) (Mj s) w) :
    Le (fun q => ratR.mul (oq (sd a, sd b, sd d) g s0 (dd (dd t)) w q) (An (sd a, sd b, sd d) g s0 (dd (dd t)) q))
      (fun q => ratR.add (oq (sd a, sd b, sd d) g s0 (dd (dd (dd t))) w q) (ratR.mul e (sq (An (sd a, sd b, sd d) g s0 (dd (dd t))) q))) ∧
    Le (oq (sd a, sd b, sd d) g s0 (dd (dd (dd t))) w)
      (fun q => ratR.add (ratR.mul (oq (sd a, sd b, sd d) g s0 (dd (dd t)) w q) (An (sd a, sd b, sd d) g s0 (dd (dd t)) q)) (ratR.mul e (sq (An (sd a, sd b, sd d) g s0 (dd (dd t))) q))) := by
  have e1 : ratO.le e ratR.one := ratO.le_trans _ _ _ h1 (le_dec (.l 5000) .o (by decide +kernel))
  have es : ratO.le (ratR.mul (ratR.add ratR.one e) (ratR.mul e e)) ratR.one := by
    have o0 : ratO.le ratR.zero (ratR.add ratR.one e) := add_nn _ _ one_nn h0
    have q2 := FreeIter.q2_le _ _ h0 h1
    have a1 := le_mulr _ _ _ o0 q2
    have a2 := GramCorr.mr _ _ _ (ratO.add_le_add _ _ _ _ (ratO.le_refl ratR.one) h1) (SphPos.sq0 (l 5000))
    exact ratO.le_trans _ _ _ a1 (ratO.le_trans _ _ _ a2 (le_dec (.mul (.add .o (.l 5000)) (.mul (.l 5000) (.l 5000))) .o (by decide +kernel)))
  have pn : ∀ n m, An (sd a, sd b, sd d) g s0 n m = PF (sd a, sd b, sd d, n + 1) F0 (b2 g) m := fun n m => pn_0 m (sd a, sd b, sd d) n g
  have lz : Le (sq (An (sd a, sd b, sd d) g s0 (dd t))) (cm (ratR.add ratR.one e) (An (sd a, sd b, sd d) g s0 (dd (dd t)))) :=
    le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (dd t) m).symm) (fun m => congrArg (ratR.mul (o1 e)) (pn (dd (dd t)) m).symm) h.l3
  exact ob_half (sd a, sd b, sd d) g s0 hg s0_ab ⟨sd_big a, sd_big b, sd_big d⟩ (Mj s) w hw i (Mj (i + 2)) t rfl (by rw [ht]; exact (kx_mj s (i + 2)).symm) e h0 e1 es lz

end ObsHalf

#print axioms ObsHalf.kx_mj
#print axioms ObsHalf.ob_half
#print axioms ObsHalf.ob_side
