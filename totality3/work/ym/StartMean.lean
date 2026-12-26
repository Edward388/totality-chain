/-
  ym/StartMean — T45, CL1-b3, step 4b, route 3, step 3-5b1g, path 1: the mean of the action is 0, so the loss is of second order in β.
    ex_lin     E_N(x) − x ≤ E_N(b) − b for |x| ≤ b, N ≥ 1, E_N the truncated exponential
    zn_mean    zn ≤ E_N(y) − y when β K(s) ≤ y, K(s) the number of plaquettes, for a box with sides at least 2 and all signs
    one_mean   **One (ym/ClosedOne) holds for the box N, N, N, N as soon as β K(N/2, N, N, N) ≤ 85/1000**
    kk4        K(2, 4, 4, 4) = 768
    beta4      **ratS (7 + j) β ≥ 99/100 for all j and all 0 ≤ β ≤ 1/10000**, in the limit of the order of truncation
  The interval of ym/StartSmall for sides 4 was about 1000 times shorter.  It still shrinks with the volume of the first box.
  Lean 4 core only, no axioms.
-/
import ym.ClosedOne

namespace StartMean

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut LatKer TrunProd LimLe GSeq GBox BoxDbl SideLim FluxSwap ClosedStep ClosedCyc StartSmall
open TwistBox (St YL pls)
open RadMom (ab ab_le ab_nn)
open ExpProdE (expR)
open ExpRat (cfQ)
open LinkIntegral (pwR)
open SU2Char (cN)

/-! ## the exponential without its linear term -/

theorem cf_one : cfQ 1 = ratR.one := by decide +kernel

theorem ex_lin (x b : Q) (h : ab ratR ratO x b) : ∀ N, ratO.le (ratR.add (expR ratR cfQ (N + 1) x) b) (ratR.add (expR ratR cfQ (N + 1) b) x)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add (ratR.add (ratR.add ratR.zero (ratR.mul (cfQ 0) ratR.one)) (ratR.mul (cfQ 1) (ratR.mul ratR.one x))) b
      = ratR.add (ratR.add (ratR.add ratR.zero (ratR.mul (cfQ 0) ratR.one)) (ratR.mul (cfQ 1) (ratR.mul ratR.one b))) x
    rw [cf_one]
    generalize cfQ 0 = c
    lib_ring)
  | N + 1 => by
    have a := UVRec.to_sub ratR ratO _ _ (ex_lin x b h N)
    have p := ratO.mul_nonneg _ _ (ExpRat.cfQ_nn (N + 2)) (UVRec.to_sub ratR ratO _ _ (ab_pw x b h (N + 2)).1)
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a p) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.add (ratR.add (ratR.add (expR ratR cfQ (N + 1) b) (ratR.mul (cfQ (N + 2)) (pwR ratR b (N + 2)))) x)
      (ratR.neg (ratR.add (ratR.add (expR ratR cfQ (N + 1) x) (ratR.mul (cfQ (N + 2)) (pwR ratR x (N + 2)))) b))
    generalize expR ratR cfQ (N + 1) x = e
    generalize expR ratR cfQ (N + 1) b = e'
    generalize cfQ (N + 2) = c
    generalize pwR ratR x (N + 2) = p1
    generalize pwR ratR b (N + 2) = p2
    lib_ring

/-! ## the partition functions -/

/-- **the upper bound without a linear term** -/
theorem zn_mean (s : St) (hs : Big s) (F : List (Nat × Nat)) (β y : Q) (hβ : ratO.le ratR.zero β) (h : ratO.le (ratR.mul β (KK s)) y) (m : Nat) :
    ratO.le (PF s F β m) (ratR.add (expR ratR cfQ (od m) y) (ratR.neg y)) := by
  have hσ : ∀ z p, ab ratR ratO (TwistBox.sg F z p) ratR.one := fun z p => by
    unfold TwistBox.sg
    cases (TwistBox.inF p F && (Nat.beq (TwistBox.co z p.1) 0 && Nat.beq (TwistBox.co z p.2) 0)) with
    | true => exact TrBox.ab_neg _ _ (ab_self _ one_nn)
    | false => exact ab_self _ one_nn
  let T := ratR.add (expR ratR cfQ (od m) y) (ratR.neg y)
  let Y := YL SU2.N β (Lg s (TwistBox.sg F))
  let H := HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)
  have i : integN SU2 haarSU2 (nG s) (mpAdd (mpC T) Y) = T := by
    refine Eq.trans (H.I_add (mpC T) Y) ?_
    refine Eq.trans (congrArg (fun t => ratR.add t (H.I Y)) (HaarE.I_const ratR ratO H T)) ?_
    refine Eq.trans (congrArg (ratR.add T) (int_Lg s hs (TwistBox.sg F) β)) ?_
    lib_ring
  show ratO.le (zn s (TwistBox.sg F) β m) T
  rw [zn_int]
  refine ratO.le_trans _ _ _ (int_mono (nG s) _ (mpAdd (mpC T) Y) (fun c hc uc => ?_)) (R2aAbs.leq ratR ratO _ _ i)
  rw [TrBox.ev_sc, zg_val s _ β (od m) c hc uc, TrBox.e_norm, HaarGenE.evC_add SU2]
  have v : evC SU2.N Y c = Act s (TwistBox.sg F) β (fun z μ => UnitAct.lq c (ix s z μ)) := by
    refine Eq.trans (yl_val β c uc (Lg s (TwistBox.sg F)) (fun e he => ?_)) (lg_sum s _ β (UnitAct.lq c))
    rw [hc]
    exact lg_lt s _ e he
  have w : evC SU2.N (mpC T) c = T := evP_C _ T
  rw [v, w]
  have a := act_ab s _ hσ β hβ (fun z μ => UnitAct.lq c (ix s z μ)) (fun z μ => UnitAct.lq_un c _ uc)
  rw [ba_kk] at a
  have b := ex_lin _ y (ab_le ratR ratO _ _ _ a h) (2 * m + 1)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ b) (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.add (ratR.add (ratR.add (expR ratR cfQ (od m) y) (ratR.neg y)) _) _
  show ratR.add (ratR.add (expR ratR cfQ (od m) y) _) (ratR.neg (ratR.add (expR ratR cfQ (od m) _) y)) = _
  generalize expR ratR cfQ (od m) y = e
  generalize Act s (TwistBox.sg F) β (fun z μ => UnitAct.lq c (ix s z μ)) = x
  generalize expR ratR cfQ (od m) x = e'
  lib_ring

/-- the number for y = 85/1000 -/
theorem num (N : Nat) : ratO.le (ratR.add (expR ratR cfQ N (l 850)) (ratR.neg (l 850))) (l 10079) := by
  have y0 : ratO.le ratR.zero (l 850) := le_dec .z (.l 850) (by decide +kernel)
  have k0 : ratO.le ratR.zero (l 10929) := le_dec .z (.l 10929) (by decide +kernel)
  have k1 : ratO.le ratR.one (ratR.mul (l 10929) (ratR.add ratR.one (ratR.neg (l 850)))) := le_dec .o (.mul (.l 10929) (.add .o (.neg (.l 850)))) (by decide +kernel)
  have k2 : ratO.le (ratR.add (l 10929) (ratR.neg (l 850))) (l 10079) := le_dec (.add (.l 10929) (.neg (.l 850))) (.l 10079) (by decide +kernel)
  have E0 : ratO.le ratR.zero (expR ratR cfQ N (l 850)) := ExpProdTail.expR_nn ratR ratO cfQ one_nn ExpRat.cfQ_nn _ _ y0
  have a := ratO.mul_nonneg _ _ k0 (UVRec.to_sub ratR ratO _ _ (ex_up (l 850) y0 N))
  have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ k1) E0
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ a b) (UVRec.to_sub ratR ratO _ _ k2)) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize expR ratR cfQ N (l 850) = e
  generalize l 850 = y
  generalize l 10929 = k
  generalize l 10079 = z
  lib_ring

/-! ## the condition on one box -/

/-- **One at small coupling, with a loss of second order** -/
theorem one_mean (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (h : ratO.le (ratR.mul (b2 g) (KK (hd n, sd n, sd n, sd n))) (l 850)) : ClosedOne.One g n := by
  have H : Big (hd n, sd n, sd n, sd n) := ⟨hd_big n, sd_big n, sd_big n, sd_big n⟩
  have S : Big (sd n, sd n, sd n, sd n) := ⟨sd_big n, sd_big n, sd_big n, sd_big n⟩
  refine le_of _ _ (fun m => ?_)
  have a : ratO.le (PF (hd n, sd n, sd n, sd n) F0 (b2 g) m) (l 10079) := ratO.le_trans _ _ _ (zn_mean _ H F0 _ _ (b2_nn g hg) h m) (num (od m))
  have a0 := nn_ge _ (zn_low _ H (TwistBox.sg F0) (b2 g) m)
  have z1 := zn_low _ S (TwistBox.sg F0) (b2 g) m
  have c0 : ratO.le ratR.zero (l 10079) := le_dec .z (.l 10079) (by decide +kernel)
  have d0 : ratO.le ratR.zero (l 10170) := le_dec .z (.l 10170) (by decide +kernel)
  have q : ratO.le (ratR.mul (l 10079) (l 10079)) (ratR.mul (l 10170) ratR.one) := le_dec (.mul (.l 10079) (.l 10079)) (.mul (.l 10170) .o) (by decide +kernel)
  exact ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ a0 a) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _))
    (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ c0 a) (ratO.le_trans _ _ _ q (LimLe.le_mulr _ _ _ d0 z1))))

/-! ## the box with sides 4 -/

theorem ss_len {A : Type} (a : Q) : ∀ L : List A, ss (fun _ => a) L = ratR.mul (cN ratR L.length) a
  | [] => by
    show ratR.zero = ratR.mul ratR.zero a
    lib_ring
  | _ :: L => by
    show ratR.add a (ss (fun _ => a) L) = ratR.mul (ratR.add ratR.one (cN ratR L.length)) a
    rw [ss_len a L]
    lib_ring

def cx : Nat → Ex
  | 0 => .z
  | n + 1 => .add .o (cx n)

theorem cx_ev : ∀ n, ev (cx n) = cN ratR n
  | 0 => rfl
  | n + 1 => congrArg (ratR.add ratR.one) (cx_ev n)

theorem kk4 : ratO.le (KK (hd 0, sd 0, sd 0, sd 0)) (l 7680000) := by
  have e : KK (hd 0, sd 0, sd 0, sd 0) = ev (.mul (cx 128) (.mul (cx 6) .o)) := by
    show _ = ratR.mul (ev (cx 128)) (ratR.mul (ev (cx 6)) ratR.one)
    rw [cx_ev, cx_ev]
    unfold KK
    rw [ss_len ratR.one pls, ss_len _ (stG (hd 0, sd 0, sd 0, sd 0))]
    rfl
  rw [e]
  exact le_dec _ (.l 7680000) (by decide +kernel)

/-- **all couplings β ≤ 1/10000** -/
theorem beta4 (g : Q) (hg : ratO.le ratR.zero g) (h : ratO.le (b2 g) (l 1)) (j : Nat) :
    Le (fun _ => l 9900) (fun m => TwistRat.ratS (2 + 5 + j) (b2 g) (od m)) := by
  refine ClosedOne.one_all g hg 2 0 rfl (one_mean g hg 0 ?_) j
  have k0 : ratO.le ratR.zero (l 7680000) := le_dec .z (.l 7680000) (by decide +kernel)
  have q : ratO.le (ratR.mul (l 7680000) (l 1)) (l 850) := le_dec (.mul (.l 7680000) (.l 1)) (.l 850) (by decide +kernel)
  exact ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (b2_nn g hg) kk4) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _))
    (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ k0 h) q))

end StartMean

#print axioms StartMean.ex_lin
#print axioms StartMean.zn_mean
#print axioms StartMean.one_mean
#print axioms StartMean.kk4
#print axioms StartMean.beta4
