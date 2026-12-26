/-
  ym/RpLim — T45, CL1-a4, step 2: the comparison of two half weights (ym/RpPair) for exponential weights.  The truncated exponential of a
  sum is not the product of the truncated exponentials, so the inequality holds with the error T_N = E_N(b)² − E_N(2b), which tends to 0.
    Ep           the truncated exponential Σ_{k ≤ N} Y^k/k! as a polynomial in the link variables
    close        |∫ E_N(X) E_N(Y) − ∫ E_N(X + Y)| ≤ T_N when |X|, |Y| ≤ b
    exp_two      **∫ E_N(A + θB) + ∫ E_N(B + θA) ≤ ∫ E_N(A + θA) + ∫ E_N(B + θB) + 4 T_N** for A, B on the plane and the left half
    exp_refl     ∫ E_N(B + θA) = ∫ E_N(A + θB) when θθB = B
    exp_mean     2 ∫ E_N(A + θB) ≤ ∫ E_N(A + θA) + ∫ E_N(B + θB) + 4 T_N
    err_small    T_N is eventually below every δ > 0
  Lean 4 core only, no axioms.
-/
import ym.RpPair
import ym.TruncErr
import ym.ExpGain
import ym.VThetaLo

namespace RpLim

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI ThetaDep ThetaVal SwapVal RpPair
  Open.YangMillsC.RatORing

/-! ## the truncated exponential -/

def pP (Y : MP) : Nat → MP
  | 0 => mpC ratR.one
  | k + 1 => mpMul (pP Y k) Y

def sP (Y : MP) : Nat → MP
  | 0 => mpC ratR.zero
  | k + 1 => mpAdd (sP Y k) (mpMul (mpC (ExpRat.cfQ k)) (pP Y k))

def Ep (Y : MP) (N : Nat) : MP := sP Y (N + 1)

theorem ev_pP (ρ : Nat → Q) (Y : MP) : ∀ k, evP ρ (pP Y k) = LinkIntegral.pwR ratR (evP ρ Y) k
  | 0 => evP_C ρ ratR.one
  | k + 1 => by
    show evP ρ (mpMul (pP Y k) Y) = ratR.mul (LinkIntegral.pwR ratR (evP ρ Y) k) (evP ρ Y)
    rw [LinkW.eM, ev_pP ρ Y k]

theorem ev_sP (ρ : Nat → Q) (Y : MP) : ∀ k, evP ρ (sP Y k) = ExpProdE.sumR ratR (fun i => ratR.mul (ExpRat.cfQ i) (LinkIntegral.pwR ratR (evP ρ Y) i)) k
  | 0 => evP_C ρ ratR.zero
  | k + 1 => by
    show evP ρ (mpAdd (sP Y k) (mpMul (mpC (ExpRat.cfQ k)) (pP Y k))) = ratR.add _ (ratR.mul (ExpRat.cfQ k) (LinkIntegral.pwR ratR (evP ρ Y) k))
    rw [LinkW.eA, LinkW.eM, evP_C, ev_pP, ev_sP ρ Y k]

/-- the value of the truncated exponential -/
theorem ev_Ep (ρ : Nat → Q) (Y : MP) (N : Nat) : evP ρ (Ep Y N) = ExpProdE.expR ratR ExpRat.cfQ N (evP ρ Y) := ev_sP ρ Y (N + 1)

theorem vars_C (P : Nat → Prop) (c : Q) : VarsIn P (mpC c) := fun t ht u hu => by
  change t ∈ [(c, ([] : List Nat))] at ht
  cases ht with
  | head => exact nomatch hu
  | tail _ k => exact nomatch k

theorem vars_pP (P : Nat → Prop) (Y : MP) (hY : VarsIn P Y) : ∀ k, VarsIn P (pP Y k)
  | 0 => vars_C P _
  | k + 1 => vars_mul P _ _ (vars_pP P Y hY k) hY

theorem vars_sP (P : Nat → Prop) (Y : MP) (hY : VarsIn P Y) : ∀ k, VarsIn P (sP Y k)
  | 0 => vars_C P _
  | k + 1 => vars_app P _ _ (vars_sP P Y hY k) (vars_mul P _ _ (vars_C P _) (vars_pP P Y hY k))

/-- the error T_N -/
def TT (b : Q) (N : Nat) : Q :=
  ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => b) 2) (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => b) 2)))

/-- **the error is eventually below every δ > 0** -/
theorem err_small (b δ : Q) (hb : ratPos.nn b) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N0, ∀ j, LibGron.le ratR ratPos (TT b (N0 + j)) δ := TruncErr.T_small b δ hb hδ hδ0 1

def pr (X Y : MP) : Nat → MP
  | 0 => X
  | _ + 1 => Y

theorem nnadd (a b : Q) (ha : ratO.le ratR.zero a) (hb : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.add a b) :=
  ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.add_le_add _ _ _ _ ha hb)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem peqI (n : Nat) (F F' : MP) (e : PEq F F') : integN G h n F = integN G h n F' := integN_peq G h hh n F F' e

/-- **the product of the truncated exponentials against the exponential of the sum** -/
theorem close (n : Nat) (b : Q) (X Y : MP) (hX : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b X)
    (hY : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b Y) (N : Nat) :
    ratO.le (ratR.neg (TT b N)) (ratR.add (integN G h n (mpMul (Ep X N) (Ep Y N))) (ratR.neg (integN G h n (Ep (mpAdd X Y) N)))) ∧
      ratO.le (ratR.add (integN G h n (mpMul (Ep X N) (Ep Y N))) (ratR.neg (integN G h n (Ep (mpAdd X Y) N)))) (TT b N) := by
  have hb : ∀ i, BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b (pr X Y i) := fun i => by
    cases i with
    | zero => exact hX
    | succ i => exact hY
  have h1 : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) ratR.one (mpC ratR.one) :=
    ⟨PowCertE.cert_zero ratR ratO (HaarGenE.haarGen G h hh n), PowCertE.cert_one ratR ratO (HaarGenE.haarGen G h hh n) one_nn⟩
  have hI := ExpProdE.I_prod_sum ratR ratO ExpRat.cfQ (HaarGenE.haarGen G h hh n) one_nn ExpRat.cfQ_nn rfl ExpRat.lawQ (fun _ => b) (pr X Y) hb N 2
    ratR.one (mpC ratR.one) h1
  have e1 : (HaarGenE.haarGen G h hh n).I ((HaarGenE.haarGen G h hh n).mul (mpC ratR.one)
      (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh n) (pr X Y) (ExpProdE.prodE ratR ExpRat.cfQ N 2))) =
      integN G h n (mpMul (Ep X N) (Ep Y N)) :=
    (HaarGenE.haarGen G h hh n).I_ext _ _ (fun y => by
      have a := ExpProdE.ev_evA ratR ratO (HaarGenE.haarGen G h hh n) (pr X Y) y (ExpProdE.prodE ratR ExpRat.cfQ N 2)
      rw [ExpProdE.prodE_ev] at a
      change evP (valOf (2 * G.N * G.N) y) (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh n) (pr X Y) (ExpProdE.prodE ratR ExpRat.cfQ N 2)) =
        ratR.mul (ratR.mul ratR.one (ExpProdE.expR ratR ExpRat.cfQ N (evP (valOf (2 * G.N * G.N) y) X)))
          (ExpProdE.expR ratR ExpRat.cfQ N (evP (valOf (2 * G.N * G.N) y) Y)) at a
      show evP (valOf (2 * G.N * G.N) y) (mpMul (mpC ratR.one)
        (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh n) (pr X Y) (ExpProdE.prodE ratR ExpRat.cfQ N 2))) =
          evP (valOf (2 * G.N * G.N) y) (mpMul (Ep X N) (Ep Y N))
      refine (LinkW.eM _ (mpC ratR.one) _).trans ((congrArg (fun t => ratR.mul (evP (valOf (2 * G.N * G.N) y) (mpC ratR.one)) t) a).trans ?_)
      rw [evP_C, LinkW.eM, ev_Ep, ev_Ep]
      generalize ExpProdE.expR ratR ExpRat.cfQ N (evP (valOf (2 * G.N * G.N) y) X) = u
      generalize ExpProdE.expR ratR ExpRat.cfQ N (evP (valOf (2 * G.N * G.N) y) Y) = v
      lib_ring)
  have e2 : (HaarGenE.haarGen G h hh n).I ((HaarGenE.haarGen G h hh n).mul (mpC ratR.one)
      (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh n) (pr X Y) (ExpProdE.expE ratR ExpRat.cfQ N (ExpProdE.sumV ratR 2)))) =
      integN G h n (Ep (mpAdd X Y) N) :=
    (HaarGenE.haarGen G h hh n).I_ext _ _ (fun y => by
      have a := ExpProdE.ev_evA ratR ratO (HaarGenE.haarGen G h hh n) (pr X Y) y (ExpProdE.expE ratR ExpRat.cfQ N (ExpProdE.sumV ratR 2))
      rw [ExpProdE.expE_ev, ExpProdE.sumV_ev] at a
      change evP (valOf (2 * G.N * G.N) y) (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh n) (pr X Y)
          (ExpProdE.expE ratR ExpRat.cfQ N (ExpProdE.sumV ratR 2))) =
        ExpProdE.expR ratR ExpRat.cfQ N (ratR.add (ratR.add ratR.zero (evP (valOf (2 * G.N * G.N) y) X)) (evP (valOf (2 * G.N * G.N) y) Y)) at a
      show evP (valOf (2 * G.N * G.N) y) (mpMul (mpC ratR.one) (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh n) (pr X Y)
          (ExpProdE.expE ratR ExpRat.cfQ N (ExpProdE.sumV ratR 2)))) = evP (valOf (2 * G.N * G.N) y) (Ep (mpAdd X Y) N)
      refine (LinkW.eM _ (mpC ratR.one) _).trans ((congrArg (fun t => ratR.mul (evP (valOf (2 * G.N * G.N) y) (mpC ratR.one)) t) a).trans ?_)
      rw [evP_C, ev_Ep, LinkW.eA]
      generalize evP (valOf (2 * G.N * G.N) y) X = u
      generalize evP (valOf (2 * G.N * G.N) y) Y = v
      rw [show ratR.add (ratR.add ratR.zero u) v = ratR.add u v by lib_ring]
      generalize ExpProdE.expR ratR ExpRat.cfQ N (ratR.add u v) = w
      lib_ring)
  have hI' : ratO.le (ratR.neg (ratR.mul ratR.one (TT b N))) (ratR.add (integN G h n (mpMul (Ep X N) (Ep Y N))) (ratR.neg (integN G h n (Ep (mpAdd X Y) N)))) ∧
      ratO.le (ratR.add (integN G h n (mpMul (Ep X N) (Ep Y N))) (ratR.neg (integN G h n (Ep (mpAdd X Y) N)))) (ratR.mul ratR.one (TT b N)) := by
    rw [← e1, ← e2]
    exact hI
  have o : ratR.mul ratR.one (TT b N) = TT b N := by
    generalize TT b N = t
    lib_ring
  rw [o] at hI'
  exact hI'

theorem arith (T ab ba aa bb zab zba zaa zbb : Q)
    (h0 : ratO.le ratR.zero (ratR.add (ratR.add aa bb) (ratR.mul (ratR.neg ratR.one) (ratR.add ab ba))))
    (h1 : ratO.le (ratR.neg T) (ratR.add ab (ratR.neg zab))) (h2 : ratO.le (ratR.neg T) (ratR.add ba (ratR.neg zba)))
    (h3 : ratO.le (ratR.add aa (ratR.neg zaa)) T) (h4 : ratO.le (ratR.add bb (ratR.neg zbb)) T) :
    ratO.le (ratR.add zab zba) (ratR.add (ratR.add zaa zbb) (ratR.add (ratR.add T T) (ratR.add T T))) := by
  have s := nnadd _ _ (nnadd _ _ (nnadd _ _ (nnadd _ _ h0 (UVRec.to_sub ratR ratO _ _ h1)) (UVRec.to_sub ratR ratO _ _ h2))
    (UVRec.to_sub ratR ratO _ _ h3)) (UVRec.to_sub ratR ratO _ _ h4)
  apply VThetaLo.le_of_sub_nn ratR ratO
  exact ratO.le_trans _ _ _ s (R2aAbs.leq ratR ratO _ _ (by lib_ring))

include hh in
theorem mix_eq (n : Nat) (s : Nat → MP) (A B B' : MP) (hB : PEq B' (subst s B)) (N : Nat) :
    integN G h n (mpMul (Ep A N) (subst s (Ep B N))) = integN G h n (mpMul (Ep A N) (Ep B' N)) :=
  peqI G h hh n _ _ (fun ρ => by
    have e := hB ρ
    rw [evP_subst] at e
    rw [LinkW.eM, LinkW.eM, evP_subst, ev_Ep _ B, ev_Ep _ B', e])

/-- **two half weights of exponential type** -/
theorem exp_two (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hB0 : 0 < 2 * G.N * G.N) (n : Nat) (σ : Nat → Nat) (st p l r : Nat → Bool)
    (M : Mir n σ st p l r) (A B A' B' : MP) (hA : On (2 * G.N * G.N) (fun d => p d || l d) A) (hB : On (2 * G.N * G.N) (fun d => p d || l d) B)
    (eA : PEq A' (subst (sR G.N n σ st) A)) (eB : PEq B' (subst (sR G.N n σ st) B)) (b : Q)
    (bA : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b A) (bB : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b B)
    (bA' : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b A') (bB' : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b B') (N : Nat) :
    ratO.le (ratR.add (integN G h n (Ep (mpAdd A B') N)) (integN G h n (Ep (mpAdd B A') N)))
      (ratR.add (ratR.add (integN G h n (Ep (mpAdd A A') N)) (integN G h n (Ep (mpAdd B B') N)))
        (ratR.add (ratR.add (TT b N) (TT b N)) (ratR.add (TT b N) (TT b N)))) := by
  have r0 := rp_two G h hh hgrp hOX hB0 n σ st p l r M (Ep A N) (Ep B N) (vars_sP _ A hA (N + 1)) (vars_sP _ B hB (N + 1)) (ratR.neg ratR.one) (by lib_ring)
  rw [mix_eq G h hh n _ A A A' eA N, mix_eq G h hh n _ B B B' eB N, mix_eq G h hh n _ A B B' eB N, mix_eq G h hh n _ B A A' eA N] at r0
  exact arith _ _ _ _ _ _ _ _ _ r0 (close G h hh n b A B' bA bB' N).1 (close G h hh n b B A' bB bA' N).1
    (close G h hh n b A A' bA bA' N).2 (close G h hh n b B B' bB bB' N).2

include hh in
/-- **the two mixed weights have the same integral** when θθB = B -/
theorem exp_refl (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hB0 : 0 < 2 * G.N * G.N) (n : Nat) (σ : Nat → Nat) (st p l r : Nat → Bool)
    (M : Mir n σ st p l r) (A B A' B' : MP) (eA : PEq A' (subst (sR G.N n σ st) A)) (eB : PEq B (subst (sR G.N n σ st) B')) (N : Nat) :
    integN G h n (Ep (mpAdd B A') N) = integN G h n (Ep (mpAdd A B') N) := by
  rw [← integ_sR G h hh hgrp hOX hB0 n σ st p l r M (Ep (mpAdd A B') N)]
  refine peqI G h hh n _ _ (fun ρ => ?_)
  have a := eA ρ
  have b := eB ρ
  rw [evP_subst] at a b
  rw [evP_subst, ev_Ep, ev_Ep, LinkW.eA, LinkW.eA, a, b]
  generalize evP (fun v => evP ρ (sR G.N n σ st v)) A = x
  generalize evP (fun v => evP ρ (sR G.N n σ st v)) B' = y
  rw [show ratR.add y x = ratR.add x y by lib_ring]

/-- **twice the mixed weight is at most the sum of the two reflected ones**, up to 4 T_N -/
theorem exp_mean (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hB0 : 0 < 2 * G.N * G.N) (n : Nat) (σ : Nat → Nat) (st p l r : Nat → Bool)
    (M : Mir n σ st p l r) (A B A' B' : MP) (hA : On (2 * G.N * G.N) (fun d => p d || l d) A) (hB : On (2 * G.N * G.N) (fun d => p d || l d) B)
    (eA : PEq A' (subst (sR G.N n σ st) A)) (eB : PEq B' (subst (sR G.N n σ st) B)) (eBB : PEq B (subst (sR G.N n σ st) B')) (b : Q)
    (bA : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b A) (bB : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b B)
    (bA' : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b A') (bB' : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) b B') (N : Nat) :
    ratO.le (ratR.add (integN G h n (Ep (mpAdd A B') N)) (integN G h n (Ep (mpAdd A B') N)))
      (ratR.add (ratR.add (integN G h n (Ep (mpAdd A A') N)) (integN G h n (Ep (mpAdd B B') N)))
        (ratR.add (ratR.add (TT b N) (TT b N)) (ratR.add (TT b N) (TT b N)))) := by
  have t := exp_two G h hh hgrp hOX hB0 n σ st p l r M A B A' B' hA hB eA eB b bA bB bA' bB' N
  rw [exp_refl G h hh hgrp hOX hB0 n σ st p l r M A B A' B' eA eBB N] at t
  exact t

end

end RpLim

#print axioms RpLim.ev_Ep
#print axioms RpLim.err_small
#print axioms RpLim.close
#print axioms RpLim.exp_two
#print axioms RpLim.exp_refl
#print axioms RpLim.exp_mean
