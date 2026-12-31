/-
  ym/DefClos — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14u): the condition DefGap.DefB from a closed system of inequalities for observables.
    df        the difference of the normalised mean plaquettes of the half box and of the full box, at an order of truncation
    FamB s K  **the system (OPEN)**: on the barrier there is a family of observables which contains the six plaquettes, with weights ν and constants a, c, 2 c ≤ 1 + β, such that at all large
              orders the differences of the means satisfy LocClose.Cl, have some bound, however large, and (number of sites) Σ_p 2 a ν(p) ≤ s
    defb      **FamB gives DefB**;  band  and so BandZero.Band0
  The family may be any type, so FamB is not weaker than DefB; it fixes what has to be constructed: the weights, the constant a of the terms which differ in the two boxes, and the constant c.
  By hand the weights are powers of β^(−1/2) and of the scale of smoothing, and c ≤ (1 + β)/2 can hold only while the logarithm of the side is at most of the order of β.
  FamB, DefB, PlaqB, Band0, OneCell and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.DefGap
import ym.LocClose

namespace DefClos

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SphPos SliceKer LatKer LimLe GSeq GBox BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open UVRec (to_sub of_cert nn_add)
open TwistBox (St pls sg)
open SU2Char (cN)
open YMChain (Pos)
open LossFall (Ls fq fq_big)
open LossSplit (hq hq_big)
open BandDer (bar)
open BandZero (Band0)
open BandPlaq (tot)
open PlaqMean (Qh Qf)
open DefGap (DefB)
open LocClose (Bn Cl)

/-- the difference of the normalised means -/
def df (k : Nat) (g : Q) (p : Nat × Nat) : Sq := fun m =>
  ratR.add (ratR.mul (Qh k g p m) (invQ (PF (hq k) F0 (b2 g) m))) (ratR.neg (ratR.mul (Qf k g p m) (invQ (PF (fq k) F0 (b2 g) m))))

/-- **the closed system (open)** -/
def FamB (s K : Nat) : Prop := ∀ k, K ≤ k → ∀ g : Q, ratO.le ratR.zero g → Ls g k (bar s g) →
  ∃ (T : Type) (ι : Nat × Nat → T) (ν : T → Q) (a c : Q) (m0 : Nat), (∀ t, ratO.le ratR.zero (ν t)) ∧ ratO.le ratR.zero a ∧ ratO.le (ratR.add c c) (ratR.add ratR.one (b2 g)) ∧
    ratO.le (tot k (fun p => ratR.mul (ratR.add a a) (ν (ι p)))) (cN ratR s) ∧
    (∀ i, ∃ d : T → Q, (∀ p, p ∈ pls → d (ι p) = df k g p (m0 + i)) ∧ (∃ M, Bn ν d M) ∧ Cl ν d a (ratR.add ratR.one (b2 g)) c) ∧
    ∀ p, p ∈ pls → Le (fun _ => ratR.zero) (fun m => ratR.add (Qf k g p m) (ratR.mul (ratR.mul (invQ (ratR.add ratR.one (b2 g))) (ratR.mul (ratR.add a a) (ν (ι p)))) (PF (fq k) F0 (b2 g) m)))

/-- a number at least 1 is positive -/
theorem ps1 (x : Q) (h : ratO.le ratR.one x) : Pos ratR ratO x := ⟨ratO.le_trans _ _ _ one_nn h, fun e => LimLe.one_pos.2 (ratO.le_antisymm _ _ (by
  rw [e] at h
  exact h) one_nn)⟩

/-- **one plane at one order**: the difference of the quotients without division -/
theorem quot (A B q r d b n : Q) (hA : ratO.le ratR.one A) (hB : ratO.le ratR.one B) (hb : Pos ratR ratO b)
    (h : ratO.le ratR.zero (ratR.add n (ratR.neg (ratR.mul b (ratR.add (ratR.mul q (invQ A)) (ratR.neg (ratR.mul r (invQ B)))))))) (hd : ratR.mul b d = n) :
    ratO.le (ratR.mul B (ratR.mul A q)) (ratR.mul (ratR.mul A A) (ratR.add r (ratR.mul d B))) := by
  have pA := ps1 A hA
  have pB := ps1 B hB
  have iA : ratR.mul A (invQ A) = ratR.one := mul_invQ A pA.2
  have iB : ratR.mul B (invQ B) = ratR.one := mul_invQ B pB.2
  have k : ratO.le ratR.zero (ratR.add d (ratR.neg (ratR.add (ratR.mul q (invQ A)) (ratR.neg (ratR.mul r (invQ B)))))) := B2Box.nn_cancel ratR ratO b _ hb (by
    rw [← hd] at h
    refine ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ ?_)
    generalize invQ A = x
    generalize invQ B = y
    lib_ring)
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ pA.1 pA.1) pB.1) k) (Eq.symm ?_)
  generalize invQ A = x at iA ⊢
  generalize invQ B = y at iB ⊢
  have e : ratR.mul (ratR.mul (ratR.mul A A) B) (ratR.add d (ratR.neg (ratR.add (ratR.mul q x) (ratR.neg (ratR.mul r y))))) =
      ratR.add (ratR.mul (ratR.mul (ratR.mul A A) B) d) (ratR.neg (ratR.add (ratR.mul (ratR.mul A x) (ratR.mul (ratR.mul A B) q)) (ratR.neg (ratR.mul (ratR.mul B y) (ratR.mul (ratR.mul A A) r))))) := by lib_ring
  rw [e, iA, iB]
  lib_ring

/-- **DefB from the system** -/
theorem defb (s K : Nat) (H : FamB s K) : DefB s K := fun k hk g hg hl => by
  obtain ⟨T, ι, ν, a, c, m0, n0, a0, hc, ht, hs, hq0⟩ := H k hk g hg hl
  have b1 : ratO.le ratR.one (ratR.add ratR.one (b2 g)) := of_cert ratR ratO _ _ _ (b2_nn g hg) (by
    generalize b2 g = t
    lib_ring)
  have hb := ps1 _ b1
  have ib : ratR.mul (ratR.add ratR.one (b2 g)) (invQ (ratR.add ratR.one (b2 g))) = ratR.one := mul_invQ _ hb.2
  have aa := nn_add ratR ratO _ _ a0 a0
  refine ⟨fun p => ratR.mul (invQ (ratR.add ratR.one (b2 g))) (ratR.mul (ratR.add a a) (ν (ι p))), fun p _ => ratO.mul_nonneg _ _ (SphPos.inv_pos _ hb).1 (ratO.mul_nonneg _ _ aa (n0 _)), ?_, fun p hp => ⟨hq0 p hp, ?_⟩⟩
  · refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) ht
    unfold tot
    rw [PlaqAny.ss_mu]
    generalize ss (fun p => ratR.mul (ratR.add a a) (ν (ι p))) pls = x
    generalize cN ratR (stG (fq k)).length = v
    have e : ratR.mul (ratR.add ratR.one (b2 g)) (ratR.mul v (ratR.mul (invQ (ratR.add ratR.one (b2 g))) x)) = ratR.mul (ratR.mul (ratR.add ratR.one (b2 g)) (invQ (ratR.add ratR.one (b2 g)))) (ratR.mul v x) := by
      generalize invQ (ratR.add ratR.one (b2 g)) = y
      generalize ratR.add ratR.one (b2 g) = z
      lib_ring
    rw [e, ib]
    exact ratR.one_mul _
  · refine fun δ hδ => ⟨m0, fun i => ?_⟩
    obtain ⟨d, e, ⟨M, hM⟩, S⟩ := hs i
    have f := (LocClose.fin ν d a (ratR.add ratR.one (b2 g)) c n0 a0 hb hc S M hM (ι p)).1
    rw [e p hp] at f
    have q := quot (PF (hq k) F0 (b2 g) (m0 + i)) (PF (fq k) F0 (b2 g) (m0 + i)) (Qh k g p (m0 + i)) (Qf k g p (m0 + i)) (ratR.mul (invQ (ratR.add ratR.one (b2 g))) (ratR.mul (ratR.add a a) (ν (ι p)))) _ _
      (zn_low _ (hq_big k) _ _ _) (zn_low _ (fq_big k) _ _ _) hb f (by
        generalize invQ (ratR.add ratR.one (b2 g)) = y at ib ⊢
        rw [show ratR.mul (ratR.add ratR.one (b2 g)) (ratR.mul y (ratR.mul (ratR.add a a) (ν (ι p)))) = ratR.mul (ratR.mul (ratR.add ratR.one (b2 g)) y) (ratR.mul (ratR.add a a) (ν (ι p))) by
          generalize ν (ι p) = w
          generalize b2 g = t
          lib_ring, ib]
        generalize ν (ι p) = w
        lib_ring)
    refine ratO.le_trans _ _ _ q (of_cert ratR ratO _ _ _ hδ.1 ?_)
    show ratR.add (ratR.add (ratR.mul (ratR.mul (PF (hq k) F0 (b2 g) (m0 + i)) (PF (hq k) F0 (b2 g) (m0 + i))) _) δ) (ratR.neg (ratR.mul (ratR.mul (PF (hq k) F0 (b2 g) (m0 + i)) (PF (hq k) F0 (b2 g) (m0 + i))) _)) = δ
    generalize ratR.mul (ratR.mul (PF (hq k) F0 (b2 g) (m0 + i)) (PF (hq k) F0 (b2 g) (m0 + i))) _ = x
    lib_ring

/-- **Band0 from the system** -/
theorem band (s K : Nat) (H : FamB s K) : Band0 (l 10170) (s + 1) K := DefGap.band s K (defb s K H)

end DefClos
#print axioms DefClos.ps1
#print axioms DefClos.quot
#print axioms DefClos.defb
#print axioms DefClos.band
