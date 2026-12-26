/-
  ym/TimeDecay — T45, CL1-b3 step 4b, route (2): in a closed box the correlations in the time direction decay, with explicit constants.
    dbl      if A² ≤ (1 + ε) B with 0 ≤ ε ≤ 1 then B² ≤ (1 + ε²) C;  A, B, C the partition functions at t, 2t, 4t steps
    decay    **after j doublings of the time the loss is at most 1 + ε^(2^j)**
    corr_hi, corr_lo   the connected correlation of a polynomial w in the links of one time slice, |w| ≤ c, at distance t in the
             period 2 t is at most 4 c² (1 + ε) ε times the square of the partition function, if the loss at t is 1 + ε
    closed_decay   **on a box in the closed state (loss at most 1.017 on its half) the loss after j doublings of the time side is at
             most 1 + 0.017^(2^j)**
  The space sides stay fixed; no constant depends on them, and there are no eigenvalues.  The partition functions are compared in the
  limit of the truncation.  The state is a hypothesis; it is proved for small β only (ym/RateLoc.one_small').  Lean 4 core only, no axioms.
-/
import ym.SliceCorr
import ym.FreeVol

namespace TimeDecay

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct LimLe GSeq BoxIter BoxDbl
open HaarGenI (evC)
open IntPos (UC)
open RadMom (ab)
open ClosedStep (cm sq le_cg cm_le cm_mono cm_cancel cm_cm sd hd pf_nb sd_big hd_big Nb)
open SideLim (dd)
open FluxSwap (PF s0 s0_ab pn_0)
open ClosedCyc (l le_dec)
open ClosedOne (One)
open SliceCorr

theorem cg2 (a b : Sq) (h : ∀ m, a m = b m) : Le a b := le_of _ _ (fun m => R2aAbs.leq ratR ratO _ _ (h m))

/-- ε^(2^j) -/
def pw (ε : Q) : Nat → Q
  | 0 => ε
  | j + 1 => ratR.mul (pw ε j) (pw ε j)

theorem pw_nn (ε : Q) (h : ratO.le ratR.zero ε) : ∀ j, ratO.le ratR.zero (pw ε j)
  | 0 => h
  | j + 1 => ratO.mul_nonneg _ _ (pw_nn ε h j) (pw_nn ε h j)

theorem pw_one (ε : Q) (h : ratO.le ratR.zero ε) (h1 : ratO.le ε ratR.one) : ∀ j, ratO.le (pw ε j) ratR.one
  | 0 => h1
  | j + 1 => ratO.le_trans _ _ _ (GramCorr.mr _ _ _ (pw_one ε h h1 j) (pw_nn ε h j)) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _)) (pw_one ε h h1 j))

/-- the number of steps after j doublings -/
def nx (n : Nat) : Nat → Nat
  | 0 => n
  | j + 1 => dd (nx n j)

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)
include hg hσ

/-- **one doubling** -/
theorem dbl (n : Nat) (ε : Q) (h1 : ratO.le ε ratR.one) (h0 : ratO.le ratR.zero ε) (bnn : ∀ m, ratO.le ratR.zero (An L g σ (dd (dd n)) m))
    (h : Le (sq (An L g σ (dd n))) (cm (ratR.add ratR.one ε) (An L g σ (dd (dd n))))) :
    Le (sq (An L g σ (dd (dd n)))) (cm (ratR.add ratR.one (ratR.mul ε ε)) (An L g σ (dd (dd (dd n))))) := by
  have k := an_sq L g σ hg hσ n ε h
  have bb := an_bd L g σ hg hσ (dd (dd n))
  have e0 : ratO.le ratR.zero (ratR.mul ε ε) := ratO.mul_nonneg _ _ h0 h0
  have e1 : ratO.le (ratR.mul ε ε) ratR.one := pw_one ε h0 h1 1
  have k' := cm_le (ratR.add ratR.one (ratR.mul ε ε)) (LimLe.add_nn _ _ one_nn e0) _ _ k
  have nb : Nb (sq (An L g σ (dd (dd n)))) := ⟨bd_mul _ _ bb bb, fun m => ratO.mul_nonneg _ _ (bnn m) (bnn m)⟩
  have c : ratO.le (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one (ratR.mul ε ε)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul ε ε)))) := by
    generalize ratR.mul ε ε = e at *
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ e0 (UVRec.to_sub ratR ratO _ _ e1)) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring
  have s := le_tran _ _ _ (cm_mono _ _ c _ nb) (le_cg _ _ _ _ (fun m => cm_cm _ _ _ m) (fun m => cm_cm _ _ _ m) k')
  refine cm_cancel (ratR.add ratR.one ratR.one) LimLe.two_pos _ _ (le_tran _ _ _ s (cg2 _ _ (fun m => ?_)))
  unfold cm
  show ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul ε ε)) (ratR.add ratR.one ratR.one)) _ = ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one (ratR.mul ε ε)) _)
  exact (congrArg (fun t => ratR.mul t _) (ratR.mul_comm _ _)).trans (ratR.mul_assoc _ _ _)

/-- **all doublings** -/
theorem decay (n : Nat) (ε : Q) (h1 : ratO.le ε ratR.one) (h0 : ratO.le ratR.zero ε) (bnn : ∀ i m, ratO.le ratR.zero (An L g σ (dd i) m))
    (h : Le (sq (An L g σ (dd n))) (cm (ratR.add ratR.one ε) (An L g σ (dd (dd n))))) :
    ∀ j, Le (sq (An L g σ (dd (nx n j)))) (cm (ratR.add ratR.one (pw ε j)) (An L g σ (dd (dd (nx n j)))))
  | 0 => h
  | j + 1 => dbl L g σ hg hσ (nx n j) (pw ε j) (pw_one ε h0 h1 j) (pw_nn ε h0 j) (bnn _) (decay n ε h1 h0 bnn h j)

/-- A² (A² − B) against B² -/
theorem prod_bd (n : Nat) (ε : Q) (h0 : ratO.le ratR.zero ε) (bnn : ∀ m, ratO.le ratR.zero (An L g σ (dd (dd n)) m))
    (h : Le (sq (An L g σ (dd n))) (cm (ratR.add ratR.one ε) (An L g σ (dd (dd n))))) :
    Le (fun m => ratR.mul (ratR.mul (tA L g σ n m) (tA L g σ n m)) (ratR.add (ratR.mul (tA L g σ n m) (tA L g σ n m)) (ratR.neg (tB L g σ n m))))
      (cm (ratR.mul (ratR.add ratR.one ε) ε) (sq (An L g σ (dd (dd n))))) := by
  have a := ta_cl L g σ hg hσ (dd n)
  have b := ta_cl L g σ hg hσ (dd (dd n))
  have ba := an_bd L g σ hg hσ (dd n)
  have bb := an_bd L g σ hg hσ (dd (dd n))
  have a2 := mul_cl _ _ _ _ a a ba ba
  have ba2 := bd_mul _ _ ba ba
  have nb := cl_const (ratR.neg ratR.one) _ _ b bb
  have bnb := bd_mul _ _ (bd_const (ratR.neg ratR.one)) bb
  have q := eq_le _ _ (mul_cl _ _ _ _ a2 (add_cl _ _ _ _ a2 nb) ba2 (bd_add _ _ ba2 bnb))
  generalize An L g σ (dd n) = A at *
  generalize An L g σ (dd (dd n)) = B at *
  have l1 : Le (fun m => ratR.add (ratR.mul (A m) (A m)) (ratR.mul (ratR.neg ratR.one) (B m))) (cm ε B) :=
    le_cg _ _ _ _ (fun _ => rfl) (fun m => by
      show ratR.add (ratR.mul (ratR.add ratR.one ε) (B m)) (ratR.mul (ratR.neg ratR.one) (B m)) = ratR.mul ε (B m)
      lib_ring) (le_add _ _ _ _ h (le_ref (fun m => ratR.mul (ratR.neg ratR.one) (B m))))
  have l2 := le_mul _ _ _ ba2 (fun m => SphPos.sq0 (A m)) l1
  have l3 := le_mul _ _ (cm ε B) (bd_mul _ _ (bd_const ε) bb) (fun m => ratO.mul_nonneg _ _ h0 (bnn m)) h
  refine le_tran _ _ _ (cg2 _ _ (fun m => ?_)) (le_tran _ _ _ q (le_tran _ _ _ l2 (le_tran _ _ _ (cg2 _ _ (fun m => ?_)) (le_tran _ _ _ l3 (cg2 _ _ (fun m => ?_))))))
  · show ratR.mul (ratR.mul (ta' L g σ (dd n) m) (ta' L g σ (dd n) m)) (ratR.add (ratR.mul (ta' L g σ (dd n) m) (ta' L g σ (dd n) m)) (ratR.neg (ta' L g σ (dd (dd n)) m))) =
      ratR.mul (ratR.mul (ta' L g σ (dd n) m) (ta' L g σ (dd n) m)) (ratR.add (ratR.mul (ta' L g σ (dd n) m) (ta' L g σ (dd n) m)) (ratR.mul (ratR.neg ratR.one) (ta' L g σ (dd (dd n)) m)))
    lib_ring
  · exact ratR.mul_comm _ _
  · show ratR.mul (ratR.mul ε (B m)) (ratR.mul (ratR.add ratR.one ε) (B m)) = ratR.mul (ratR.mul (ratR.add ratR.one ε) ε) (ratR.mul (B m) (B m))
    lib_ring

/-- the constant 4 c² (1 + ε) ε -/
def kc (c ε : Q) : Q := ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul c c)) (ratR.mul (ratR.add ratR.one ε) ε)

theorem err (n : Nat) (ε c : Q) (h0 : ratO.le ratR.zero ε) (hc : ratO.le ratR.zero c) (bnn : ∀ m, ratO.le ratR.zero (An L g σ (dd (dd n)) m))
    (h : Le (sq (An L g σ (dd n))) (cm (ratR.add ratR.one ε) (An L g σ (dd (dd n))))) :
    Le (fun m => ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
        (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tA L g σ n m) (tA L g σ n m))) (ratR.add (ratR.mul (tA L g σ n m) (tA L g σ n m)) (ratR.neg (tB L g σ n m)))))
      (cm (kc c ε) (sq (An L g σ (dd (dd n))))) := by
  have q := cm_le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul c c))
    (ratO.mul_nonneg _ _ (SphPos.sq0 _) (SphPos.sq0 _)) _ _ (prod_bd L g σ hg hσ n ε h0 bnn h)
  refine le_tran _ _ _ (cg2 _ _ (fun m => ?_)) (le_tran _ _ _ q (cg2 _ _ (fun m => cm_cm _ _ _ m)))
  show _ = ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul c c))
    (ratR.mul (ratR.mul (tA L g σ n m) (tA L g σ n m)) (ratR.add (ratR.mul (tA L g σ n m) (tA L g σ n m)) (ratR.neg (tB L g σ n m))))
  generalize tA L g σ n m = a
  generalize tB L g σ n m = b
  lib_ring

/-- **the correlation from above** -/
theorem corr_hi (n : Nat) (ε c : Q) (w : MP) (h0 : ratO.le ratR.zero ε) (hc : ratO.le ratR.zero c) (bnn : ∀ m, ratO.le ratR.zero (An L g σ (dd (dd n)) m))
    (hw : ∀ x : Cf, x.length = Sl L → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c)
    (h : Le (sq (An L g σ (dd n))) (cm (ratR.add ratR.one ε) (An L g σ (dd (dd n))))) :
    Le (fun m => ratR.mul (Nq L g σ n w m) (tB L g σ n m)) (fun m => ratR.add (sq (Tq L g σ n w) m) (cm (kc c ε) (sq (An L g σ (dd (dd n)))) m)) := by
  refine le_tran _ _ _ (le_of _ _ (fun m => ?_)) (le_add _ _ _ _ (le_ref (sq (Tq L g σ n w))) (err L g σ hg hσ n ε c h0 hc bnn h))
  have q := UVRec.to_sub ratR ratO _ _ (slice_corr L g σ n m w c hc hw).1
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_)
  unfold sq
  generalize tA L g σ n m = a
  generalize tB L g σ n m = b
  generalize Nq L g σ n w m = N
  generalize Tq L g σ n w m = T
  lib_ring

/-- **and from below** -/
theorem corr_lo (n : Nat) (ε c : Q) (w : MP) (h0 : ratO.le ratR.zero ε) (hc : ratO.le ratR.zero c) (bnn : ∀ m, ratO.le ratR.zero (An L g σ (dd (dd n)) m))
    (hw : ∀ x : Cf, x.length = Sl L → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c)
    (h : Le (sq (An L g σ (dd n))) (cm (ratR.add ratR.one ε) (An L g σ (dd (dd n))))) :
    Le (sq (Tq L g σ n w)) (fun m => ratR.add (ratR.mul (Nq L g σ n w m) (tB L g σ n m)) (cm (kc c ε) (sq (An L g σ (dd (dd n)))) m)) := by
  refine le_tran _ _ _ (le_of _ _ (fun m => ?_)) (le_add _ _ _ _ (le_ref (fun m => ratR.mul (Nq L g σ n w m) (tB L g σ n m))) (err L g σ hg hσ n ε c h0 hc bnn h))
  have q := UVRec.to_sub ratR ratO _ _ (slice_corr L g σ n m w c hc hw).2
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_)
  unfold sq
  generalize tA L g σ n m = a
  generalize tB L g σ n m = b
  generalize Nq L g σ n w m = N
  generalize Tq L g σ n w m = T
  lib_ring

end

section
variable (g : Q) (hg : ratO.le ratR.zero g) (n : Nat)
include hg

theorem an_nn (i m : Nat) : ratO.le ratR.zero (An (sd n, sd n, sd n) g s0 (dd i) m) := by
  rw [pn_0]
  exact (pf_nb _ ⟨sd_big n, sd_big n, sd_big n, hd_big i⟩ [] (b2 g) (b2_nn g hg)).nn m

/-- the state as a loss in the time direction -/
theorem one_time (h : One g n) : Le (sq (An (sd n, sd n, sd n) g s0 (dd n))) (cm (ratR.add ratR.one (l 170)) (An (sd n, sd n, sd n) g s0 (dd (dd n)))) := by
  have e : ratO.le (l 10170) (ratR.add ratR.one (l 170)) := le_dec (.l 10170) (.add .o (.l 170)) (by decide +kernel)
  have q := le_tran _ _ _ h (cm_mono _ _ e _ (pf_nb _ ⟨sd_big n, sd_big n, sd_big n, sd_big n⟩ [] (b2 g) (b2_nn g hg)))
  refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) q
  · exact congrArg (fun t => ratR.mul t t) ((LossSide.rev (hd n) (sd n) (sd n) (sd n) _ m).trans (pn_0 m (sd n, sd n, sd n) (dd n) g).symm)
  · exact congrArg (ratR.mul (ratR.add ratR.one (l 170))) (pn_0 m (sd n, sd n, sd n) (dd (dd n)) g).symm

/-- **the loss of a closed box after j doublings of the time side** -/
theorem closed_decay (h : One g n) (j : Nat) : Le (sq (An (sd n, sd n, sd n) g s0 (dd (nx n j))))
    (cm (ratR.add ratR.one (pw (l 170) j)) (An (sd n, sd n, sd n) g s0 (dd (dd (nx n j))))) :=
  decay (sd n, sd n, sd n) g s0 hg s0_ab n (l 170) (le_dec (.l 170) .o (by decide +kernel)) (le_dec .z (.l 170) (by decide +kernel)) (an_nn g hg n) (one_time g hg n h) j

end

end TimeDecay

#print axioms TimeDecay.dbl
#print axioms TimeDecay.decay
#print axioms TimeDecay.prod_bd
#print axioms TimeDecay.corr_hi
#print axioms TimeDecay.corr_lo
#print axioms TimeDecay.one_time
#print axioms TimeDecay.closed_decay
