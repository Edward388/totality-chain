/-
  ym/FreeAll — T45, CL3: the free energy per site along the doubled boxes converges at every coupling.
    vol_low    Z(L)^16 ≤ K_n^(32 L³) Z(2L) for β ≤ n, L = 2^(k+2)
    cst        the constants add up: after i doublings the exponent is at most 4 · 16^i L³
    free_all   **Z(2^i L) ≤ Z(L)^(16^i) ≤ K_n^(4 · 16^i L³) Z(2^i L) for all i, all L = 2^(k+2) and all β ≤ n**
  In logarithms and per site: the free energy of the box 2^i L lies within 4 log(K_n)/L of that of the box L, for all i at once, K_n a
  polynomial in n, so the values along the doubled boxes form a Cauchy sequence at every β.  ym/FreeIter had a better rate, but only
  after a closed box, whose existence is open.  No closed box is assumed here.  The logarithm is not formed; the statements are
  inequalities between powers, in the limit of the truncation.  The error log(K_n)/L says nothing about a gap.
  Lean 4 core only, no axioms.
-/
import ym.SlabLoss
import ym.FreeIter

namespace FreeAll

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep SideIff
open LinkIntegral (pwR)
open SU2Char (cN)
open TwistBox (St)
open LossSplit (hb fb)
open LossGap (Up)
open LossSide (tb h1 h2 s1 s2 rev)
open FreeVol (nxt nbF nb0)
open FreeIter (q2 s4 S4 P P_nb S4_le S4_cm S4_nb s4_nn iter_up)
open ExpProdE (expR)
open ExpRat (cfQ)
open SlabLoss (Kn qn loss_slab vl)
open WedgeConv (Mj)

/-- x^e squared -/
theorem q2_pw (x : Q) (e : Nat) : q2 (pwR ratR x e) = pwR ratR x (e + e) := (FamLim.pw_addQ x e e).symm

theorem s4_pw (x : Q) (e : Nat) : s4 (pwR ratR x e) = pwR ratR x (16 * e) := by
  unfold s4
  rw [q2_pw, q2_pw, q2_pw, q2_pw]
  exact congrArg (pwR ratR x) (by lib_nat)

/-- x · x · y for powers -/
theorem p3 (x : Q) (a b c : Nat) (h : a + a + b = c) : ratR.mul (ratR.mul (pwR ratR x a) (pwR ratR x a)) (pwR ratR x b) = pwR ratR x c := by
  rw [← FamLim.pw_addQ, ← FamLim.pw_addQ, h]

theorem mul1 (x y : Q) (a : ratO.le ratR.one x) (b : ratO.le ratR.one y) : ratO.le ratR.one (ratR.mul x y) :=
  UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ a) (ratO.le_trans _ _ _ one_nn b)) (UVRec.to_sub ratR ratO _ _ b)) (by lib_ring)

theorem cn1 (m : Nat) : ratO.le ratR.one (cN ratR (m + 1)) :=
  UVRec.of_cert ratR ratO _ _ _ (B2Box.cN_nn ratR ratO one_nn m) (by
    show ratR.add (ratR.add ratR.one (cN ratR m)) (ratR.neg ratR.one) = _
    generalize cN ratR m = x
    lib_ring)

theorem sq1 (x : Nat) : (x + 1) * (x + 1) = (x * x + 2 * x) + 1 := by lib_nat

theorem qn1 (n : Nat) : ratO.le ratR.one (qn n) := by
  unfold qn
  rw [← HaarPos.cN_q, sq1]
  exact cn1 _

theorem sd_dbl (n : Nat) : sd (dd n) = sd n + sd n := by
  show n + n + 1 + (n + n + 1) + 1 + (n + n + 1 + (n + n + 1) + 1) + 1 + 1 = n + n + 1 + (n + n + 1) + 1 + 1 + (n + n + 1 + (n + n + 1) + 1 + 1)
  lib_nat

section
variable (D : Q) (hD : ∀ N, ratO.le (expR ratR cfQ N ratR.one) D) (D1 : ratO.le ratR.one D) (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (hn : ratO.le (b2 g) (cN ratR n))
include hD D1 hg hn

theorem kn_one : ratO.le ratR.one (Kn D n) := by
  unfold Kn
  exact mul1 _ _ (RatUp.pw_ge D D1 576) (RatUp.pw_ge (qn n) (qn1 n) 16)

/-- the doubling of the side sd r, r = Mj k, over any base -/
theorem one_dbl (L : BoxKer.Tr) (ha : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (k : Nat) :
    Up (L.1, L.2.1, L.2.2, sd (Mj k)) (L.1, L.2.1, L.2.2, sd (dd (Mj k))) F0 g (pwR ratR (Kn D n) (vl L)) :=
  le_cg _ _ _ _ (fun m => congrArg (fun y => ratR.mul y y) (pn_0 m L (dd (Mj (k + 1))) g)) (fun m => congrArg (ratR.mul _) (pn_0 m L (dd (dd (Mj (k + 1)))) g))
    (loss_slab D hD (ratO.le_trans _ _ _ one_nn D1) L ha g hg n hn (k + 1))

/-- **the doubled box from below, at every coupling** -/
theorem vol_low (k : Nat) : Le (S4 (PF (fb (Mj k)) F0 (b2 g))) (cm (pwR ratR (Kn D n) (32 * (sd (Mj k) * sd (Mj k) * sd (Mj k)))) (PF (fb (Mj (k + 1))) F0 (b2 g))) := by
  have N1 := sd_big (Mj k)
  have N2 := sd_big (dd (Mj k))
  have a0 : Up (fb (Mj k)) (tb (Mj k)) F0 g _ := up_cg (sd (Mj k), sd (Mj k), sd (Mj k), sd (Mj k)) (sd (Mj k), sd (Mj k), sd (Mj k), sd (dd (Mj k))) _ _ g _ (fun _ => rfl) (fun m => rev _ _ _ _ _ m)
    (one_dbl D hD D1 g hg n hn (sd (Mj k), sd (Mj k), sd (Mj k)) ⟨N1, N1, N1⟩ k)
  have a1 : Up (tb (Mj k)) (s1 (Mj k)) F0 g _ := up_cg (sd (Mj k), sd (Mj k), sd (dd (Mj k)), sd (Mj k)) (sd (Mj k), sd (Mj k), sd (dd (Mj k)), sd (dd (Mj k))) _ _ g _ (fun m => swB_0 _ _ m) (fun m => swB_0 _ _ m)
    (one_dbl D hD D1 g hg n hn (sd (Mj k), sd (Mj k), sd (dd (Mj k))) ⟨N1, N1, N2⟩ k)
  have a2 : Up (s1 (Mj k)) (s2 (Mj k)) F0 g _ := up_cg (sd (dd (Mj k)), sd (dd (Mj k)), sd (Mj k), sd (Mj k)) (sd (dd (Mj k)), sd (dd (Mj k)), sd (Mj k), sd (dd (Mj k))) _ _ g _ (fun _ => rfl) (fun m => swA_0 _ _ m)
    (one_dbl D hD D1 g hg n hn (sd (dd (Mj k)), sd (dd (Mj k)), sd (Mj k)) ⟨N2, N2, N1⟩ k)
  have a3 : Up (s2 (Mj k)) (fb (dd (Mj k))) F0 g _ := one_dbl D hD D1 g hg n hn (sd (dd (Mj k)), sd (dd (Mj k)), sd (dd (Mj k))) ⟨N2, N2, N2⟩ k
  have b0 := nb_sq _ (nb0 g hg (Mj k))
  have b1 := nbF g hg (tb (Mj k)) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have b2 := nbF g hg (s1 (Mj k)) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have b3 := nbF g hg (s2 (Mj k)) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have K0 := ratO.le_trans _ _ _ one_nn (kn_one D hD D1 g hg n hn)
  have pn := fun e => TwistGrow.pw_nn (Kn D n) K0 e
  have e1 := nxt _ _ _ _ _ b0 b1 (pn _) a0 a1
  rw [p3 _ _ _ (4 * (sd (Mj k) * sd (Mj k) * sd (Mj k))) (by
    show sd (Mj k) * sd (Mj k) * sd (Mj k) + sd (Mj k) * sd (Mj k) * sd (Mj k) + sd (Mj k) * sd (Mj k) * sd (dd (Mj k)) = _
    rw [sd_dbl]
    generalize sd (Mj k) = x
    lib_nat)] at e1
  have e2 := nxt _ _ _ _ _ (nb_sq _ b0) b2 (pn _) e1 a2
  rw [p3 _ _ _ (12 * (sd (Mj k) * sd (Mj k) * sd (Mj k))) (by
    show _ + sd (dd (Mj k)) * sd (dd (Mj k)) * sd (Mj k) = _
    rw [sd_dbl]
    generalize sd (Mj k) = x
    lib_nat)] at e2
  have e3 := nxt _ _ _ _ _ (nb_sq _ (nb_sq _ b0)) b3 (pn _) e2 a3
  rw [p3 _ _ _ (32 * (sd (Mj k) * sd (Mj k) * sd (Mj k))) (by
    show _ + sd (dd (Mj k)) * sd (dd (Mj k)) * sd (dd (Mj k)) = _
    rw [sd_dbl]
    generalize sd (Mj k) = x
    lib_nat)] at e3
  exact e3

/-- the exponent after i doublings -/
def ex (V : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => 16 * ex V i + 32 * (8 ^ i * V)

omit hD D1 hg hn in
/-- **the exponents add up** -/
theorem cst (V : Nat) : ∀ i, ex V i + 4 * (8 ^ i * V) = 4 * (16 ^ i * V)
  | 0 => by
    show 0 + 4 * (1 * V) = 4 * (1 * V)
    lib_nat
  | i + 1 => by
    show 16 * ex V i + 32 * (8 ^ i * V) + 4 * (8 ^ i * 8 * V) = 4 * (16 ^ i * 16 * V)
    have a := cst V i
    refine Eq.trans (b := 16 * (ex V i + 4 * (8 ^ i * V))) ?_ ?_
    · generalize 8 ^ i = x
      generalize ex V i = y
      lib_nat
    · rw [a]
      generalize 16 ^ i = x
      lib_nat

omit hD D1 hg hn in
theorem sd3 (k : Nat) : ∀ i, sd (Mj (k + i)) * sd (Mj (k + i)) * sd (Mj (k + i)) = 8 ^ i * (sd (Mj k) * sd (Mj k) * sd (Mj k))
  | 0 => (Nat.one_mul _).symm
  | i + 1 => by
    show sd (dd (Mj (k + i))) * sd (dd (Mj (k + i))) * sd (dd (Mj (k + i))) = 8 ^ i * 8 * _
    have a := sd3 k i
    rw [sd_dbl]
    refine Eq.trans (b := 8 * (sd (Mj (k + i)) * sd (Mj (k + i)) * sd (Mj (k + i)))) ?_ ?_
    · generalize sd (Mj (k + i)) = x
      lib_nat
    · rw [a]
      generalize 8 ^ i = x
      generalize sd (Mj k) = y
      lib_nat

theorem iter (k : Nat) : ∀ i, Le (P i (PF (fb (Mj k)) F0 (b2 g))) (cm (pwR ratR (Kn D n) (ex (sd (Mj k) * sd (Mj k) * sd (Mj k)) i)) (PF (fb (Mj (k + i))) F0 (b2 g)))
  | 0 => le_of _ _ (fun _ => R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm)
  | i + 1 => by
    have K0 := ratO.le_trans _ _ _ one_nn (kn_one D hD D1 g hg n hn)
    have pn := fun e => TwistGrow.pw_nn (Kn D n) K0 e
    have a := S4_le _ _ (P_nb _ (nb0 g hg (Mj k)) i) (nb_cm _ (pn _) _ (nb0 g hg _)) (iter k i)
    have b := cm_le (s4 (pwR ratR (Kn D n) (ex (sd (Mj k) * sd (Mj k) * sd (Mj k)) i))) (s4_nn _ (pn _)) _ _ (vol_low D hD D1 g hg n hn (k + i))
    refine le_tran _ _ _ a (le_tran _ _ _ (le_of _ _ (fun m => R2aAbs.leq ratR ratO _ _ (S4_cm _ _ m))) (le_tran _ _ _ b (le_of _ _ (fun m => R2aAbs.leq ratR ratO _ _ ?_))))
    show ratR.mul (s4 _) (ratR.mul _ (PF (fb (Mj (k + (i + 1)))) F0 (b2 g) m)) = ratR.mul _ (PF (fb (Mj (k + (i + 1)))) F0 (b2 g) m)
    rw [s4_pw, sd3 k i, show ex (sd (Mj k) * sd (Mj k) * sd (Mj k)) (i + 1) = 16 * ex (sd (Mj k) * sd (Mj k) * sd (Mj k)) i + 32 * (8 ^ i * (sd (Mj k) * sd (Mj k) * sd (Mj k))) from rfl, FamLim.pw_addQ]
    generalize pwR ratR (Kn D n) (16 * ex (sd (Mj k) * sd (Mj k) * sd (Mj k)) i) = x
    generalize pwR ratR (Kn D n) (32 * (8 ^ i * (sd (Mj k) * sd (Mj k) * sd (Mj k)))) = y
    generalize PF (fb (Mj (k + (i + 1)))) F0 (b2 g) m = z
    lib_ring

/-- with the closed form of the exponent -/
theorem iter_c (k i : Nat) : Le (P i (PF (fb (Mj k)) F0 (b2 g))) (cm (pwR ratR (Kn D n) (4 * (16 ^ i * (sd (Mj k) * sd (Mj k) * sd (Mj k))))) (PF (fb (Mj (k + i))) F0 (b2 g))) := by
  refine le_tran _ _ _ (iter D hD D1 g hg n hn k i) (cm_mono _ _ ?_ _ (nb0 g hg _))
  rw [← cst, FamLim.pw_addQ]
  have K1 := kn_one D hD D1 g hg n hn
  have a := ratO.mul_nonneg _ _ (TwistGrow.pw_nn (Kn D n) (ratO.le_trans _ _ _ one_nn K1) (ex (sd (Mj k) * sd (Mj k) * sd (Mj k)) i)) (UVRec.to_sub ratR ratO _ _ (RatUp.pw_ge _ K1 (4 * (8 ^ i * (sd (Mj k) * sd (Mj k) * sd (Mj k))))))
  exact UVRec.of_cert ratR ratO _ _ _ a (by lib_ring)

end

/-- **the free energy per site along the doubled boxes, at every coupling** -/
theorem free_all : ∃ D : Q, ratO.le ratR.one D ∧ ∀ g, ratO.le ratR.zero g → ∀ n, ratO.le (b2 g) (cN ratR n) → ∀ k i,
    sd (Mj k) = 2 ^ (k + 2) ∧ Le (PF (fb (Mj (k + i))) F0 (b2 g)) (P i (PF (fb (Mj k)) F0 (b2 g))) ∧
    Le (P i (PF (fb (Mj k)) F0 (b2 g))) (cm (pwR ratR (Kn D n) (4 * (16 ^ i * (sd (Mj k) * sd (Mj k) * sd (Mj k))))) (PF (fb (Mj (k + i))) F0 (b2 g))) := by
  obtain ⟨N1, h1⟩ := ZNGBound.expR_unif ratR.one one_nn
  have E0 := ExpProdTail.expR_nn ratR ratO cfQ one_nn ExpRat.cfQ_nn N1 _ one_nn
  have D1 : ratO.le ratR.one (ratR.add (expR ratR cfQ N1 ratR.one) (ratR.add ratR.one ratR.one)) :=
    UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ E0 one_nn) (by
      generalize expR ratR cfQ N1 ratR.one = x
      lib_ring)
  refine ⟨_, D1, fun g hg n hn k i => ⟨MeanLim.mj_pow k, ?_, iter_c _ h1 D1 g hg n hn k i⟩⟩
  have u := iter_up g hg (Mj k) i
  rw [MeanLim.dn_mj] at u
  exact u

end FreeAll

#print axioms FreeAll.vol_low
#print axioms FreeAll.cst
#print axioms FreeAll.iter_c
#print axioms FreeAll.free_all
