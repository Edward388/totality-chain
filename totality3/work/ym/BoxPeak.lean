/-
  ym/BoxPeak — T45, CL1-b3 (Band0, step 1): the partition function of a periodic box with four free sides from below, by the peaked weight.
    yl_sw      the action of a list of plaquettes with signs 1
    kk_len     the number of plaquettes of the box
    peak_low   **e_N(β P (1 − l_j)) M_j^L ≤ Z_N(β)**, l_j = 96/(4j + 98), M_j the mass of the peaked weight of one link, on every box, at
               every β ≥ 0 and every even order N; P plaquettes, L links
  ym/WilPart has this for the cubic boxes of the Wilson sum; here the sides are arbitrary, so that thin slabs are included.
  Lean 4 core only, no axioms.
-/
import ym.BandZero

namespace BoxPeak

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer BoxKer StepAct TrBox LimLe GSeq GBox
open TwistBox (St sg YL fm mem_fm pls)
open LinkIntegral (pwR)
open SU2Char (cN)
open PlaqW LinkW LinkTri WilsonMatch LinkWSU2
open WilPart (lks lks_len lks_lt Sc sw ev_Sc b8 loss loss_le cert_all)
open FluxSwap (PF)
open ClosedStep (F0)
open ExpProdE (expR)
open ExpRat (cfQ)
open StartSmall (KK kk_nn ba_kk)

/-- the links of the plaquettes -/
def tl : List Pq → List (Nat × Nat × Nat × Nat)
  | [] => []
  | e :: r => e.2 :: tl r

theorem tl_len : ∀ es, (tl es).length = es.length
  | [] => rfl
  | _ :: r => congrArg (· + 1) (tl_len r)

theorem tl_mem : ∀ (es : List Pq) (q : Nat × Nat × Nat × Nat), q ∈ tl es → ∃ e, e ∈ es ∧ e.2 = q
  | [], _, h => nomatch h
  | e :: r, q, h => by
    cases h with
    | head => exact ⟨e, List.Mem.head r, rfl⟩
    | tail _ h' =>
      obtain ⟨e', k, w⟩ := tl_mem r q h'
      exact ⟨e', List.Mem.tail _ k, w⟩

/-- **the action with signs 1** -/
theorem yl_sw (ρ : Nat → Q) (β : Q) : ∀ es : List Pq, (∀ e, e ∈ es → e.1 = ratR.one) → evP ρ (YL 2 β es) = ratR.mul β (sw ρ 2 (tl es))
  | [], _ => by
    show evP ρ (mpC ratR.zero) = ratR.mul β ratR.zero
    rw [evP_C]
    lib_ring
  | e :: r, h => by
    have ih := yl_sw ρ β r (fun e' k => h e' (List.Mem.tail _ k))
    show evP ρ (mpAdd (mpMul (mpC (ratR.mul β e.1)) (wM 2 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) (YL 2 β r)) =
      ratR.mul β (ratR.add (evP ρ (wM 2 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) (sw ρ 2 (tl r)))
    rw [LinkW.eA, LinkW.eM, evP_C, ih, h e (List.Mem.head r)]
    lib_ring

theorem lg_one (s : St) (e : Pq) (h : e ∈ Lg s (sg F0)) : e.1 = ratR.one := by
  obtain ⟨z, _, h⟩ := mem_fm _ _ _ h
  obtain ⟨p, _, h⟩ := mem_fm _ _ _ h
  cases h with
  | head => rfl
  | tail _ h' => nomatch h'

theorem ss_len {A : Type} : ∀ l : List A, ss (fun _ => ratR.one) l = cN ratR l.length
  | [] => rfl
  | _ :: l => congrArg (ratR.add ratR.one) (ss_len l)

/-- the number of plaquettes -/
theorem kk_len (s : St) : KK s = cN ratR (Lg s (sg F0)).length := by
  rw [← ss_len]
  unfold KK Lg
  rw [ss_fm]
  refine ss_ext _ _ _ (fun z _ => ?_)
  rw [ss_fm]
  exact ss_ext _ _ _ (fun p _ => (ss_one _ _).symm)

set_option maxHeartbeats 1000000 in
/-- **the partition function from below** -/
theorem peak_low (s : St) (β : Q) (hβ : ratO.le ratR.zero β) (j m : Nat) :
    ratO.le (ratR.mul (expR ratR cfQ (od m) (ratR.mul (bA s β) (ratR.add ratR.one (ratR.neg (loss j))))) (pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nG s))) (PF s F0 β m) := by
  have hq : ∀ q, q ∈ tl (Lg s (sg F0)) → q.1 < nG s ∧ q.2.1 < nG s ∧ q.2.2.1 < nG s ∧ q.2.2.2 < nG s := fun q h => by
    obtain ⟨e, he, w⟩ := tl_mem _ q h
    rw [← w]
    exact lg_lt s (sg F0) e he
  have nn : ratO.le ratR.zero (bA s β) := by
    rw [ba_kk]
    exact ratO.mul_nonneg _ _ hβ (kk_nn s)
  have eb : bA s β = ratR.mul β (cN ratR (tl (Lg s (sg F0))).length) := by
    rw [ba_kk, kk_len, tl_len]
  have e : ratR.mul (cN ratR (lks (tl (Lg s (sg F0)))).length) (ratR.mul (b8 β) (LinkWSU2.cc (2 * (j + 23)))) = ratR.mul (bA s β) (loss j) := by
    rw [lks_len, SU2CharExp.cN_mul, eb]
    unfold b8 loss four
    show ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _) _ = _
    generalize cN ratR (tl (Lg s (sg F0))).length = p
    generalize LinkWSU2.cc (2 * (j + 23)) = c
    lib_ring
  have w := PeakZ.z_peak ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)) one_nn (LinkW.qL SU2 haarSU2 HaarOKSU2.haar_ok (nG s) (j + 23)) (LinkW.wL 2)
    (LinkW.at_qL SU2 haarSU2 HaarOKSU2.haar_ok (nG s) (j + 23)) (LinkW.at_wL SU2 haarSU2 HaarOKSU2.haar_ok (nG s)) (haarSU2 (w0p 2 (2 * (j + 23)))) (LinkWSU2.cc (2 * (j + 23))) (b8 β)
    (fun i hi => (LinkW.int_q SU2 haarSU2 HaarOKSU2.haar_ok (nG s) (j + 23) i hi).1) (fun i hi => (LinkW.int_q SU2 haarSU2 HaarOKSU2.haar_ok (nG s) (j + 23) i hi).2.trans (LinkWSU2.w_gap (2 * (j + 23))))
    (fun i hi => LinkW.cert_q2 SU2 haarSU2 HaarOKSU2.haar_ok (nG s) (Nat.succ_pos 1) (j + 23) i hi) (lks (tl (Lg s (sg F0)))) (lks_lt (nG s) (tl (Lg s (sg F0))) hq) (Sc β 2 (tl (Lg s (sg F0))))
    (cert_all SU2 haarSU2 HaarOKSU2.haar_ok β (nG s) (Nat.succ_pos 1) hβ (tl (Lg s (sg F0))) hq) (YL 2 β (Lg s (sg F0))) (bA s β) (fun c => by
      show evP (valOf 8 c) (YL 2 β (Lg s (sg F0))) = ratR.add _ (ratR.neg (evP (valOf 8 c) (Sc β 2 (tl (Lg s (sg F0))))))
      rw [yl_sw _ β _ (lg_one s), ev_Sc, eb]
      lib_ring) (by
      rw [e]
      apply VThetaLo.le_of_sub_nn ratR ratO
      refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ nn (loss_le j)) (R2aAbs.leq ratR ratO _ _ ?_)
      generalize bA s β = x
      generalize loss j = l
      lib_ring) m
  rw [e] at w
  have ez : (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)).I (JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)) (YL 2 β (Lg s (sg F0))) (2 * m + 2)) = ZG s (sg F0) β (od m) :=
    (int_eq (nG s) _ _ (fun c _ _ => (eh_val (YL 2 β (Lg s (sg F0))) (od m) c).trans
      (LinkSign.ev_EHg SU2 haarSU2 HaarOKSU2.haar_ok (nG s) (valOf 8 c) (YL 2 β (Lg s (sg F0))) (od m)).symm)).symm
  rw [ez] at w
  have f := LimLe.le_mulr _ _ _ (ExpRat.cfQ_nn (od m)) w
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) f
  rw [← e_norm, show ratR.mul (bA s β) (ratR.add ratR.one (ratR.neg (loss j))) = ratR.add (bA s β) (ratR.neg (ratR.mul (bA s β) (loss j))) by
    generalize bA s β = x
    generalize loss j = l
    lib_ring]
  show ratR.mul (ratR.mul (cfQ (od m)) (PolyJensen.E ratR _ (od m))) _ = ratR.mul (cfQ (od m)) (ratR.mul (PolyJensen.E ratR _ (od m)) _)
  generalize PolyJensen.E ratR (ratR.add (bA s β) (ratR.neg (ratR.mul (bA s β) (loss j)))) (od m) = x
  generalize cfQ (od m) = y
  generalize pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nG s) = z
  lib_ring

end BoxPeak

#print axioms BoxPeak.yl_sw
#print axioms BoxPeak.kk_len
#print axioms BoxPeak.peak_low
