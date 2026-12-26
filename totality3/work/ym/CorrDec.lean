/-
  ym/CorrDec — T45, CL3, connected correlations, step 12d: decay after a closed box.
    quart      if the four losses of the cube with sides sd r are at most 1 + e, e ≤ 1/100, then in the cube with sides sd (dd r), twice
               as large, the loss of the time side hd r, a quarter of the period, is at most 1 + 8.445 e
    loss_mono  the loss Z(t)² / Z(2t) does not increase with the time side t
    corr_dec   **from a closed box: in the cube with sides sd (dd r), r after j doublings, the connected correlation of two products of
               plaquettes which lie in time intervals separated by at least a quarter of the period on both sides is at most 18.4 ep j**,
               that is |N Z − T1 T2| ≤ 18.4 ep j Z², with 64.83 ep j = 0.6483^(2^j)
    corr_small the same for small β, with no further hypothesis
  2^j is the side in units of the closed box, so the bound is exponentially small in the distance.  The intervals are 0, ..., m and
  0, ..., m' with m + m' = 4 r + 2; an observable on a shorter interval is one on a longer interval.  The constant does not depend on the
  number of plaquettes.  That some box closes is a hypothesis (OneCell), proved for small β only.  Lean 4 core only, no axioms.
-/
import ym.CorrBox
import ym.ObsVal

namespace CorrDec

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct TrBox LimLe GSeq BoxIter
open TwistBox (St)
open YMChain (Pos)
open BoxDbl (b2 An an_bd)
open ClosedStep (cm sq le_cg cm_le cm_mono sd hd sd_big F0 Nb)
open SideLim (dd)
open FluxSwap (PF s0 s0_ab pn_0)
open ClosedCyc (l le_dec Start)
open ExpLoss (Lz o1 lnn o1_nn ep ep_nn ep_le exp_loss ex_a ex_b lstep lweak n1 n2)
open InPlane (Eb eb_nb le_mulE)
open PairBox (t1 t2)
open ObsBox (Ob Ok)
open CorrBox (Dc cv corr_box)

/-! ## the loss at a quarter of the period -/

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

/-- three sides doubled, the fourth one kept -/
theorem quart (a b d t : Nat) (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 100)) (h : Lz g (a, b, d, t) e e e e) :
    Lz g (dd d, dd t, dd a, b) (ratR.mul (l 124510) (ratR.mul e e)) (ratR.mul (l 144550) (ratR.mul e e)) (ratR.mul (l 83840) (ratR.mul e e)) (ratR.mul (l 84450) e) := by
  have q0 := SphPos.sq0 e
  have q1 : ratO.le (ratR.mul e e) (l 1) := ratO.le_trans _ _ _ (FreeIter.q2_le _ _ he h1) (le_dec (.mul (.l 100) (.l 100)) (.l 1) (by decide +kernel))
  have lin1 : ∀ δ η : Q, ratO.le ratR.zero δ → ratO.le (ratR.mul δ (l 100)) η → ratO.le (ratR.mul δ (ratR.mul e e)) (ratR.mul η e) := fun δ η hd hh => by
    have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hd he) (UVRec.to_sub ratR ratO _ _ h1)
    have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hh) he
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize l 100 = u
    lib_ring
  have P : ∀ n s, ratO.le ratR.zero s → ratO.le ratR.zero (ratR.mul (l n) s) := fun n s hs => ratO.mul_nonneg _ _ (lnn n) hs
  have h' : Lz g (a, b, d, t) (ratR.mul (l 10000) e) (ratR.mul (l 10000) e) (ratR.mul (l 10000) e) (ratR.mul (l 10000) e) := by
    have w : ratO.le e (ratR.mul (l 10000) e) := ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul e).symm) (FreeIter.mr _ _ _ (le_dec .o (.l 10000) (by decide +kernel)) he)
    exact lweak g hg _ _ _ _ _ _ h w w w w
  -- first side
  have g1 := n1 (l 10000) (l 5001) (l 1) e (lnn _) q1 (le_dec (.add (.mul (.l 10000) (.l 10000)) (.mul (.mul (.l 5001) (.mul (.l 10000) (.l 10000))) (.l 1))) (.add (.l 5001) (.l 5001)) (by decide +kernel))
  have y1 := lin1 (l 5001) (l 51) (lnn _) (le_dec (.mul (.l 5001) (.l 100)) (.l 51) (by decide +kernel))
  have a1 := n2 (l 10000) (l 51) (l 20153) (l 100) e _ (lnn _) (lnn _) he h1 y1
    (le_dec (.add (.add (.add (.l 10000) (.l 10000)) (.mul (.mul (.l 10000) (.l 10000)) (.l 100))) (.mul (.l 51) (.mul (.add .o (.mul (.l 10000) (.l 100))) (.add .o (.mul (.l 10000) (.l 100)))))) (.l 20153) (by decide +kernel))
  have s1 := ex_a g _ _ _ _ _ (lstep g hg a b d t _ _ _ _ _ _ _ _ h' (P _ _ he) (P _ _ he) (P _ _ he) (P _ _ q0) g1 a1 a1 a1)
  -- second side
  have g2 := n1 (l 20153) (l 20312) (l 1) e (lnn _) q1 (le_dec (.add (.mul (.l 20153) (.l 20153)) (.mul (.mul (.l 20312) (.mul (.l 20153) (.l 20153))) (.l 1))) (.add (.l 20312) (.l 20312)) (by decide +kernel))
  have y2 := lin1 (l 20312) (l 204) (lnn _) (le_dec (.mul (.l 20312) (.l 100)) (.l 204) (by decide +kernel))
  have a2 := n2 (l 20153) (l 204) (l 40930) (l 100) e _ (lnn _) (lnn _) he h1 y2
    (le_dec (.add (.add (.add (.l 20153) (.l 20153)) (.mul (.mul (.l 20153) (.l 20153)) (.l 100))) (.mul (.l 204) (.mul (.add .o (.mul (.l 20153) (.l 100))) (.add .o (.mul (.l 20153) (.l 100)))))) (.l 40930) (by decide +kernel))
  have b2 := n2 (l 5001) (l 20312) (l 30320) (l 1) (ratR.mul e e) _ (lnn _) (lnn _) q0 q1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 5001) (.l 5001)) (.mul (.mul (.l 5001) (.l 5001)) (.l 1))) (.mul (.l 20312) (.mul (.add .o (.mul (.l 5001) (.l 1))) (.add .o (.mul (.l 5001) (.l 1)))))) (.l 30320) (by decide +kernel))
  have s2 := ex_b g _ _ _ _ _ (lstep g hg b a (dd t) d _ _ _ _ _ _ _ _ s1 (P _ _ he) (P _ _ he) (P _ _ q0) (P _ _ q0) g2 a2 a2 b2)
  -- third side
  have g3 := n1 (l 40930) (l 83840) (l 1) e (lnn _) q1 (le_dec (.add (.mul (.l 40930) (.l 40930)) (.mul (.mul (.l 83840) (.mul (.l 40930) (.l 40930))) (.l 1))) (.add (.l 83840) (.l 83840)) (by decide +kernel))
  have y3 := lin1 (l 83840) (l 839) (lnn _) (le_dec (.mul (.l 83840) (.l 100)) (.l 839) (by decide +kernel))
  have a3 := n2 (l 40930) (l 839) (l 84450) (l 100) e _ (lnn _) (lnn _) he h1 y3
    (le_dec (.add (.add (.add (.l 40930) (.l 40930)) (.mul (.mul (.l 40930) (.l 40930)) (.l 100))) (.mul (.l 839) (.mul (.add .o (.mul (.l 40930) (.l 100))) (.add .o (.mul (.l 40930) (.l 100)))))) (.l 84450) (by decide +kernel))
  have b3 := n2 (l 30320) (l 83840) (l 144550) (l 1) (ratR.mul e e) _ (lnn _) (lnn _) q0 q1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 30320) (.l 30320)) (.mul (.mul (.l 30320) (.l 30320)) (.l 1))) (.mul (.l 83840) (.mul (.add .o (.mul (.l 30320) (.l 1))) (.add .o (.mul (.l 30320) (.l 1)))))) (.l 144550) (by decide +kernel))
  have c3 := n2 (l 20312) (l 83840) (l 124510) (l 1) (ratR.mul e e) _ (lnn _) (lnn _) q0 q1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 20312) (.l 20312)) (.mul (.mul (.l 20312) (.l 20312)) (.l 1))) (.mul (.l 83840) (.mul (.add .o (.mul (.l 20312) (.l 1))) (.add .o (.mul (.l 20312) (.l 1)))))) (.l 124510) (by decide +kernel))
  exact ex_a g _ _ _ _ _ (lstep g hg (dd t) (dd d) b a _ _ _ _ _ _ _ _ s2 (P _ _ q0) (P _ _ q0) (P _ _ he) (P _ _ q0) g3 b3 c3 a3)

/-- the loss at the time side hd r in the slice with sides sd (dd r) -/
theorem quart_an (r : Nat) (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 100)) (h : Lz g (r, r, r, r) e e e e) :
    Le (sq (An (sd (dd r), sd (dd r), sd (dd r)) g s0 (t1 r))) (cm (o1 (ratR.mul (l 84450) e)) (An (sd (dd r), sd (dd r), sd (dd r)) g s0 (t2 r))) := by
  have q := (quart g hg r r r r e he h1 h).l3
  have pn : ∀ n m, An (sd (dd r), sd (dd r), sd (dd r)) g s0 n m = PF (sd (dd r), sd (dd r), sd (dd r), n + 1) F0 (b2 g) m := fun n m => pn_0 m (sd (dd r), sd (dd r), sd (dd r)) n g
  exact le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (dd r) m).symm) (fun m => congrArg (ratR.mul (o1 (ratR.mul (l 84450) e))) (pn (dd (dd r)) m).symm) q

end

/-! ## the loss as a function of the time side -/

/-- **the loss does not increase with the time side** -/
theorem loss_mono (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, RadMom.ab ratR ratO (σ z p) ratR.one) (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2)
    (t k : Nat) (c : Q) (hc : ratO.le ratR.zero c) (h : Le (sq (An L g σ (t1 t))) (cm c (An L g σ (t2 t)))) : Le (sq (An L g σ (t1 (t + k)))) (cm c (An L g σ (t2 (t + k)))) := by
  have bn := an_bd L g σ hg hσ
  have an1 : ∀ n q, ratO.le ratR.one (An L g σ (n + 1) q) := fun n q => SideLim.an_ge L g σ hL n q
  have eA : ∀ n, Eb (An L g σ (n + 1)) := fun n => eb_nb _ ⟨bn _, fun q => ratO.le_trans _ _ _ one_nn (an1 n q)⟩
  have c1 := cv L g σ hg hσ t (t + 1) k
  have c2 := cv L g σ hg hσ t (t + 1 + k) k
  have i1 : An L g σ (t1 (t + (t + 1 + k))) = An L g σ (t1 (t + (t + 1) + k)) := congrArg (fun i => An L g σ (t1 i)) (show t + (t + 1 + k) = t + (t + 1) + k by lib_nat)
  have i2 : An L g σ (t1 (t + (t + 1 + k) + k)) = An L g σ (t2 (t + k)) := congrArg (fun i => An L g σ (t1 i)) (show t + (t + 1 + k) + k = t + k + (t + k) + 1 by lib_nat)
  rw [i1, i2] at c2
  have eX : Eb (An L g σ (t1 (t + k))) := eA _
  have eT : Eb (An L g σ (t1 t)) := eA _
  have eD : Eb (An L g σ (t2 (t + k))) := eA _
  have B1 : ∀ q, ratO.le ratR.one (An L g σ (t2 t) q) := an1 _
  have c1' : Le (fun q => ratR.mul (An L g σ (t1 (t + k)) q) (An L g σ (t2 t) q)) (fun q => ratR.mul (An L g σ (t1 t) q) (An L g σ (t1 (t + (t + 1) + k)) q)) := c1
  generalize An L g σ (t1 (t + (t + 1) + k)) = F at *
  generalize An L g σ (t1 (t + k)) = X at *
  generalize An L g σ (t1 t) = A at *
  generalize An L g σ (t2 t) = B at *
  generalize An L g σ (t2 (t + k)) = D at *
  refine le_cancel _ _ B ratR.one one_pos B1 ?_
  have u1 := le_mulE _ _ _ eX c1'
  have u2 := le_mulE _ _ _ eT c2
  have u3 := le_mulE _ _ _ eD h
  have v1 : Le (fun q => ratR.mul (B q) (sq X q)) (fun q => ratR.mul (A q) (ratR.mul (X q) (F q))) := le_cg _ _ _ _ (fun q => by
    show ratR.mul (X q) (ratR.mul (X q) (B q)) = ratR.mul (B q) (ratR.mul (X q) (X q))
    generalize X q = x
    generalize B q = b
    lib_ring) (fun q => by
    show ratR.mul (X q) (ratR.mul (A q) (F q)) = ratR.mul (A q) (ratR.mul (X q) (F q))
    generalize X q = x
    generalize A q = a
    generalize F q = f
    lib_ring) u1
  have v2 : Le (fun q => ratR.mul (A q) (ratR.mul (X q) (F q))) (fun q => ratR.mul (D q) (sq A q)) := le_cg _ _ _ _ (fun _ => rfl) (fun q => by
    show ratR.mul (A q) (ratR.mul (A q) (D q)) = ratR.mul (D q) (ratR.mul (A q) (A q))
    generalize A q = a
    generalize D q = d
    lib_ring) u2
  have v3 : Le (fun q => ratR.mul (D q) (sq A q)) (fun q => ratR.mul (B q) (cm c D q)) := le_cg _ _ _ _ (fun _ => rfl) (fun q => by
    show ratR.mul (D q) (ratR.mul c (B q)) = ratR.mul (B q) (ratR.mul c (D q))
    generalize B q = b
    generalize D q = d
    lib_ring) u3
  exact le_tran _ _ _ v1 (le_tran _ _ _ v2 v3)

/-! ## the decay -/

/-- 2 x (1 + x) for x = 8.445 e -/
theorem num (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 100)) :
    ratO.le (ratR.add (ratR.mul (ratR.mul (l 84450) e) (ratR.add ratR.one (ratR.mul (l 84450) e))) (ratR.mul (ratR.mul (l 84450) e) (ratR.add ratR.one (ratR.mul (l 84450) e)))) (ratR.mul (l 184000) e) := by
  have k : ratO.le (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (l 84450) (ratR.add ratR.one (ratR.mul (l 84450) (l 100))))) (l 184000) :=
    le_dec (.mul (.add .o .o) (.mul (.l 84450) (.add .o (.mul (.l 84450) (.l 100))))) (.l 184000) (by decide +kernel)
  have p := lnn 84450
  have two : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := LimLe.two_pos.1
  have a := ratO.mul_nonneg _ _ he (UVRec.to_sub ratR ratO _ _ k)
  have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ two (ratO.mul_nonneg _ _ he (SphPos.sq0 (l 84450)))) (UVRec.to_sub ratR ratO _ _ h1)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize l 84450 = u
  generalize l 100 = v
  generalize l 184000 = w
  lib_ring

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

/-- the slice of the cube twice as large -/
abbrev Lq (r : Nat) : Tr := (sd (dd r), sd (dd r), sd (dd r))

/-- **decay in the cube, from the four losses** -/
theorem corr_lz (r : Nat) (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 100)) (h : Lz g (r, r, r, r) e e e e) (m m' : Nat) (hm : m + m' = 4 * r + 2)
    (l1 l2 : Ob) (o1 : Ok (Lq r) m l1) (o2 : Ok (Lq r) m' l2) :
    Le (Dc (Lq r) g s0 m r (t1 (dd (dd r))) l1 l2) (cm (ratR.mul (l 184000) e) (sq (An (Lq r) g s0 (t1 (dd (dd r)))))) ∧
      Le (fun q => ratR.neg (Dc (Lq r) g s0 m r (t1 (dd (dd r))) l1 l2 q)) (cm (ratR.mul (l 184000) e) (sq (An (Lq r) g s0 (t1 (dd (dd r)))))) := by
  have hL : 1 < (Lq r).1 ∧ 1 < (Lq r).2.1 ∧ 1 < (Lq r).2.2 := ⟨sd_big _, sd_big _, sd_big _⟩
  have x0 : ratO.le ratR.zero (ratR.mul (l 84450) e) := ratO.mul_nonneg _ _ (lnn _) he
  have q := quart_an g hg r e he h1 h
  have hn : t1 (dd (dd r)) = m + (r + r + 1) + 1 + (m' + (r + r + 1) + 1) + 1 := by
    rw [show m + (r + r + 1) + 1 + (m' + (r + r + 1) + 1) + 1 = m + m' + (r + r + 1 + 1 + (r + r + 1 + 1)) + 1 by lib_nat, hm]
    show r + r + 1 + (r + r + 1) + 1 + (r + r + 1 + (r + r + 1) + 1) + 1 = _
    lib_nat
  have c := corr_box (Lq r) g s0 hg s0_ab hL m m' r r (dd (dd r)) l1 l2 o1 o2 hn (r + m + m' + 3) (r + m + m' + 3) (by lib_nat) (by lib_nat) _ _ x0 x0 q q
  have nb : Nb (sq (An (Lq r) g s0 (t1 (dd (dd r))))) := ClosedStep.nb_sq _ ⟨an_bd (Lq r) g s0 hg s0_ab _, fun q => ratO.le_trans _ _ _ one_nn (SideLim.an_ge (Lq r) g s0 hL _ q)⟩
  have w := cm_mono _ _ (num e he h1) _ nb
  exact ⟨le_tran _ _ _ c.1 w, le_tran _ _ _ c.2 w⟩

/-- **decay after a closed box** -/
theorem corr_dec (n : Nat) (h : Start g (n, n, n, n)) (j r : Nat) (hr : r = ClosedCyc.dn n j) (m m' : Nat) (hm : m + m' = 4 * r + 2) (l1 l2 : Ob) (o1 : Ok (Lq r) m l1) (o2 : Ok (Lq r) m' l2) :
    Le (Dc (Lq r) g s0 m r (t1 (dd (dd r))) l1 l2) (cm (ratR.mul (l 184000) (ep j)) (sq (An (Lq r) g s0 (t1 (dd (dd r)))))) ∧
      Le (fun q => ratR.neg (Dc (Lq r) g s0 m r (t1 (dd (dd r))) l1 l2 q)) (cm (ratR.mul (l 184000) (ep j)) (sq (An (Lq r) g s0 (t1 (dd (dd r)))))) := by
  subst hr
  exact corr_lz g hg _ (ep j) (ep_nn j) (ep_le j) (exp_loss g hg n h j) m m' hm l1 l2 o1 o2

end

/-- **small β, no further hypothesis** -/
theorem corr_small : ∃ G0, Pos ratR ratO G0 ∧ ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 → ∃ n, ∀ j r, r = ClosedCyc.dn n j → ∀ m m', m + m' = 4 * r + 2 →
    ∀ l1 l2, Ok (Lq r) m l1 → Ok (Lq r) m' l2 → Le (Dc (Lq r) g s0 m r (t1 (dd (dd r))) l1 l2) (cm (ratR.mul (l 184000) (ep j)) (sq (An (Lq r) g s0 (t1 (dd (dd r)))))) ∧
      Le (fun q => ratR.neg (Dc (Lq r) g s0 m r (t1 (dd (dd r))) l1 l2 q)) (cm (ratR.mul (l 184000) (ep j)) (sq (An (Lq r) g s0 (t1 (dd (dd r)))))) := by
  obtain ⟨G0, p0, k, h⟩ := RateLoc.one_small'
  refine ⟨G0, p0, fun g hg hl => ?_⟩
  obtain ⟨n0, _, o⟩ := BandReach.one_of_ls g k (h g hg hl)
  exact ⟨_, fun j r hr m m' hm l1 l2 o1 o2 => corr_dec g hg _ (FallIff.one_sym g hg n0 o) j r hr m m' hm l1 l2 o1 o2⟩

end CorrDec

#print axioms CorrDec.quart
#print axioms CorrDec.loss_mono
#print axioms CorrDec.corr_dec
#print axioms CorrDec.corr_small
