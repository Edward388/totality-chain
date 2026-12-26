/-
  ym/CorrBox — T45, CL3, connected correlations, step 12c: two products of plaquettes in the lattice box.
  l1 is a product of plaquettes at the times 0, ..., m, l2 one at the times 0, ..., m', and l1 · l2 the product with l2 moved behind l1 with
  2 p + 2 free steps between them; 2 r + 2 free steps are left on the other side of the period, which has n0 + 1 steps.  An (n) is the
  partition function with n + 1 time steps, An (t1 p) the one with 2 p + 2.
    obs_tr     the bound of ym/CorrTr for the normalised traces
    corr_an    in the limit of the truncation, |N Z − T1 T2| ≤ (An(t1 p)² − An(t2 p)) An(t1 g1) + the same with r
    cv         the partition functions at even time sides are log-convex
    term       if An(t1 p)² ≤ (1 + ε) An(t2 p) then the first term is at most ε (1 + ε) An(n0)²
    corr_box   **if the losses of the boxes with 2 p + 2 and 2 r + 2 time steps are at most ε and ε', then
               |N Z − T1 T2| ≤ (ε (1 + ε) + ε' (1 + ε')) Z²**, so the connected correlation is at most ε (1 + ε) + ε' (1 + ε')
  The constant does not depend on the slice, on the coupling or on the number of plaquettes.  The losses are hypotheses here.
  Lean 4 core only, no axioms.
-/
import ym.CorrTr
import ym.ObsRPSum
import ym.ObsMean

namespace CorrBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos SliceKer LatKer BoxKer TimeLay TrunProd TrBox LimLe GSeq BoxIter
open RadMom (ab ab_add)
open ExpRat (cfQ)
open OpPow (Dom)
open ObsRefl (ve_tr ve_sm)
open BoxDbl (b2 Vm An ta' ta_cl an_bd vsy bd_const)
open ClosedStep (cm sq le_cg cm_le)
open InPlane (Eb eb_nb eb_mul le_mulE dT dt_cl neg_cl bd_neg pr_two)
open PairBox (t1 t2)
open MultiIns (Pc)
open ObsBox (Ob Ok Wo wo_dom ot oq obs_cl)
open ObsRP (mg mg_ch sh)
open RepKer (Nk nk_as)

/-! ## numbers -/

/-- the weights of the orders of truncation -/
theorem scl (w x1 y1 x2 y2 a z b c A1 B1 T1 A2 B2 T2 : Q) (e1 : ratR.mul w w = ratR.mul (ratR.mul x1 x1) y1) (e2 : ratR.mul w w = ratR.mul (ratR.mul x2 x2) y2)
    (h : ab ratR ratO (ratR.add (ratR.mul a z) (ratR.neg (ratR.mul b c)))
      (ratR.add (ratR.mul (ratR.add (ratR.mul A1 A1) (ratR.neg B1)) T1) (ratR.mul (ratR.add (ratR.mul A2 A2) (ratR.neg B2)) T2))) :
    ab ratR ratO (ratR.add (ratR.mul (ratR.mul w a) (ratR.mul w z)) (ratR.neg (ratR.mul (ratR.mul w b) (ratR.mul w c))))
      (ratR.add (ratR.mul (ratR.add (ratR.mul (ratR.mul x1 A1) (ratR.mul x1 A1)) (ratR.neg (ratR.mul (ratR.mul x1 x1) B1))) (ratR.mul y1 T1))
        (ratR.mul (ratR.add (ratR.mul (ratR.mul x2 A2) (ratR.mul x2 A2)) (ratR.neg (ratR.mul (ratR.mul x2 x2) B2))) (ratR.mul y2 T2))) := by
  have q := HomPos.ab_mul2 _ _ _ _ (GramCorr.self _ (SphPos.sq0 w)) h
  have l : ratR.mul (ratR.mul w w) (ratR.add (ratR.mul a z) (ratR.neg (ratR.mul b c))) = ratR.add (ratR.mul (ratR.mul w a) (ratR.mul w z)) (ratR.neg (ratR.mul (ratR.mul w b) (ratR.mul w c))) := by lib_ring
  have r : ∀ X Y : Q, ratR.mul (ratR.mul w w) (ratR.add X Y) = ratR.add (ratR.mul (ratR.mul (ratR.mul x1 x1) y1) X) (ratR.mul (ratR.mul (ratR.mul x2 x2) y2) Y) := fun X Y => by
    rw [← e1, ← e2]
    lib_ring
  rw [l, r] at q
  have s : ∀ x y A B T : Q, ratR.mul (ratR.mul (ratR.mul x x) y) (ratR.mul (ratR.add (ratR.mul A A) (ratR.neg B)) T) =
      ratR.mul (ratR.add (ratR.mul (ratR.mul x A) (ratR.mul x A)) (ratR.neg (ratR.mul (ratR.mul x x) B))) (ratR.mul y T) := fun x y A B T => by lib_ring
  rw [s, s] at q
  exact q

theorem sc4 (x y u v a b c d : Q) (e : ratR.mul x y = ratR.mul u v) (h0 : ratO.le ratR.zero (ratR.mul x y)) (h : ratO.le (ratR.mul a b) (ratR.mul c d)) :
    ratO.le (ratR.mul (ratR.mul x a) (ratR.mul y b)) (ratR.mul (ratR.mul u c) (ratR.mul v d)) := by
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ h0 h) (R2aAbs.leq ratR ratO _ _ ?_))
  rw [e]
  lib_ring

theorem wpr (c : Q) (a b d e : Nat) (h : a + b = d + e) : ratR.mul (pr (fun _ => c) a) (pr (fun _ => c) b) = ratR.mul (pr (fun _ => c) d) (pr (fun _ => c) e) := by
  rw [← pr_add, ← pr_add, h]

/-! ## the traces -/

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- both insertions -/
theorem nk_wx (q m m' p' r' : Nat) (l1 l2 : Ob) (h1 : Ok L m l1) :
    tr (Sl L) (Nk (Sl L) (kp (Sl L) (Vm L g σ q) p') (kp (Sl L) (Vm L g σ q) r') (Pc (Sl L) (Wo L g σ q l1) m) (Pc (Sl L) (Wo L g σ q l2) m')) =
      tr (Sl L) (cmp (Sl L) (Pc (Sl L) (Wo L g σ q (mg m p' l1 l2)) (m + 1 + (p' + 1 + m'))) (kp (Sl L) (Vm L g σ q) r')) :=
  tr_ext _ _ _ (ve_tr _ _ _ _ (ve_sm _ _ _ (nk_as (Sl L) _ _ _ _)) (cmp_ext _ _ _ _ _ (mg_ch L g σ q m p' m' l1 l2 h1) (ve_refl _ _)))

theorem vdom (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (q : Nat) : Dom (Sl L) (Vm L g σ q) (Vm L g σ q) := fun x y hx hy ux uy =>
  GramCorr.self _ (RadMom.ab_nn ratR ratO _ _ (wo_dom L g σ hσ q 0 [] (fun _ h => nomatch h) 0 x y hx hy ux uy))

theorem mg_ok (m m' p' : Nat) (l1 l2 : Ob) (h1 : Ok L m l1) (h2 : Ok L m' l2) : Ok L (m + 1 + (p' + 1 + m')) (mg m p' l1 l2) := by
  refine ObsRPSum.app_ok L _ _ ?_ _ (ObsRPSum.ok_up L m _ ?_ _ h1)
  · have a := ObsRPSum.sh_ok L (m + 1 + (p' + 1)) m' l2 h2
    rw [show m + 1 + (p' + 1) + m' = m + 1 + (p' + 1 + m') from Nat.add_assoc _ _ _] at a
    exact a
  · exact Nat.le_trans (Nat.le_succ m) (Nat.le_add_right _ _)

section
variable (m m' p r n0 g1 g2 : Nat) (l1 l2 : Ob) (h1 : Ok L m l1) (h2 : Ok L m' l2) (hn : n0 = m + (p + p + 1) + 1 + (m' + (r + r + 1) + 1) + 1)
  (e1 : g1 = m' + (r + r + 1) + 1 + m + 1) (e2 : g2 = m + (p + p + 1 + m' + 1) + 1)
include h1 h2 hn e1 e2

theorem obs_tr (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (s : Nat) :
    ab ratR ratO (ratR.add (ratR.mul (ot L g σ (r + r + 1) (m + 1 + (p + p + 1 + 1 + m')) (mg m (p + p + 1) l1 l2) s) (ta' L g σ n0 s))
        (ratR.neg (ratR.mul (ot L g σ (r + r + 1 + (m + (p + p + 1) + 1) + 1) m' l2 s) (ot L g σ (p + p + 1 + (m' + (r + r + 1) + 1) + 1) m l1 s))))
      (ratR.add (ratR.mul (dT L g σ p s) (ta' L g σ (t1 g1) s)) (ratR.mul (dT L g σ r s) (ta' L g σ (t1 g2) s))) := by
  have q := CorrTr.corr_tr (Sl L) (Vm L g σ s) (vsy L g σ s) (vdom L g σ hσ s) (Pc (Sl L) (Wo L g σ s l1) m) (Pc (Sl L) (Wo L g σ s l2) m') m m' p r
    (MultiIns.pc_dom (Sl L) (Vm L g σ s) m _ (fun j _ => wo_dom L g σ hσ s m l1 h1 j)) (MultiIns.pc_dom (Sl L) (Vm L g σ s) m' _ (fun j _ => wo_dom L g σ hσ s m' l2 h2 j)) g1 g2 e1 e2
  rw [nk_wx L g σ s m m' _ _ l1 l2 h1, ← hn] at q
  have k1 : r + r + 1 + 1 + (m + 1 + (p + p + 1 + 1 + m')) + 1 = n0 + 1 := by
    rw [hn]
    lib_nat
  have k2 : r + r + 1 + (m + (p + p + 1) + 1) + 1 + 1 + m' + 1 = n0 + 1 := by
    rw [hn]
    lib_nat
  have k3 : p + p + 1 + (m' + (r + r + 1) + 1) + 1 + 1 + m + 1 = n0 + 1 := by
    rw [hn]
    lib_nat
  have w1 : ratR.mul (pr (fun _ => cfQ (od s)) (n0 + 1)) (pr (fun _ => cfQ (od s)) (n0 + 1)) =
      ratR.mul (ratR.mul (pr (fun _ => cfQ (od s)) (t1 p + 1)) (pr (fun _ => cfQ (od s)) (t1 p + 1))) (pr (fun _ => cfQ (od s)) (t1 g1 + 1)) := by
    rw [← pr_add, ← pr_add, ← pr_add]
    refine congrArg (pr _) ?_
    rw [hn, e1]
    show _ = p + p + 1 + 1 + (p + p + 1 + 1) + (m' + (r + r + 1) + 1 + m + 1 + (m' + (r + r + 1) + 1 + m + 1) + 1 + 1)
    lib_nat
  have w2 : ratR.mul (pr (fun _ => cfQ (od s)) (n0 + 1)) (pr (fun _ => cfQ (od s)) (n0 + 1)) =
      ratR.mul (ratR.mul (pr (fun _ => cfQ (od s)) (t1 r + 1)) (pr (fun _ => cfQ (od s)) (t1 r + 1))) (pr (fun _ => cfQ (od s)) (t1 g2 + 1)) := by
    rw [← pr_add, ← pr_add, ← pr_add]
    refine congrArg (pr _) ?_
    rw [hn, e2]
    show _ = r + r + 1 + 1 + (r + r + 1 + 1) + (m + (p + p + 1 + m' + 1) + 1 + (m + (p + p + 1 + m' + 1) + 1) + 1 + 1)
    lib_nat
  have f := scl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w1 w2 q
  unfold dT ot ta'
  rw [k1, k2, k3, pr_two _ (t1 p), pr_two _ (t1 r)]
  exact f

/-- N Z − T1 T2 in the box -/
def Dc : Sq := fun q => ratR.add (ratR.mul (oq L g σ n0 (mg m (p + p + 1) l1 l2) q) (An L g σ n0 q)) (ratR.neg (ratR.mul (oq L g σ n0 l2 q) (oq L g σ n0 l1 q)))
/-- one term of the bound -/
def Tm (p g1 : Nat) : Sq := fun q => ratR.mul (ratR.add (ratR.mul (An L g σ (t1 p) q) (An L g σ (t1 p) q)) (ratR.neg (An L g σ (t2 p) q))) (An L g σ (t1 g1) q)

variable (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)
include hg hσ

/-- **the bound in the box** -/
theorem corr_an : Le (Dc L g σ m p n0 l1 l2) (fun q => ratR.add (Tm L g σ p g1 q) (Tm L g σ r g2 q)) ∧
    Le (fun q => ratR.neg (Dc L g σ m p n0 l1 l2 q)) (fun q => ratR.add (Tm L g σ p g1 q) (Tm L g σ r g2 q)) := by
  have ok := mg_ok L m m' (p + p + 1) l1 l2 h1 h2
  have c1 := obs_cl L g σ hg hσ (r + r + 1) (m + 1 + (p + p + 1 + 1 + m')) _ ok
  have c2 := obs_cl L g σ hg hσ (r + r + 1 + (m + (p + p + 1) + 1) + 1) m' l2 h2
  have c3 := obs_cl L g σ hg hσ (p + p + 1 + (m' + (r + r + 1) + 1) + 1) m l1 h1
  rw [show r + r + 1 + 1 + (m + 1 + (p + p + 1 + 1 + m')) = n0 by rw [hn]; lib_nat] at c1
  rw [show r + r + 1 + (m + (p + p + 1) + 1) + 1 + 1 + m' = n0 by rw [hn]; lib_nat] at c2
  rw [show p + p + 1 + (m' + (r + r + 1) + 1) + 1 + 1 + m = n0 by rw [hn]; lib_nat] at c3
  have m1 : m + 1 + (p + p + 1 + 1 + m') ≤ n0 := by
    rw [hn, show m + (p + p + 1) + 1 + (m' + (r + r + 1) + 1) + 1 = m + 1 + (p + p + 1 + 1 + m') + (r + r + 1 + 1) by lib_nat]
    exact Nat.le_add_right _ _
  have m2 : m' ≤ n0 := Nat.le_trans (Nat.le_trans (Nat.le_add_left m' (p + p + 1 + 1)) (Nat.le_add_left _ (m + 1))) m1
  have m3 : m ≤ n0 := Nat.le_trans (Nat.le_trans (Nat.le_succ m) (Nat.le_add_right (m + 1) _)) m1
  have b1 := ObsMean.oq_bd L g σ hg hσ n0 _ m1 _ ok
  have b2' := ObsMean.oq_bd L g σ hg hσ n0 _ m2 _ h2
  have b3 := ObsMean.oq_bd L g σ hg hσ n0 _ m3 _ h1
  have bn := an_bd L g σ hg hσ
  have tc := ta_cl L g σ hg hσ
  have dB : ∀ b, Bd (fun q => ratR.add (ratR.mul (An L g σ (t1 b) q) (An L g σ (t1 b) q)) (ratR.neg (An L g σ (t2 b) q))) := fun b => bd_add _ _ (bd_mul _ _ (bn _) (bn _)) (bd_neg _ (bn _))
  have cl := add_cl _ _ _ _ (mul_cl _ _ _ _ c1 (tc n0) b1 (bn _)) (neg_cl _ _ (mul_cl _ _ _ _ c2 c3 b2' b3))
  have cr := add_cl _ _ _ _ (mul_cl _ _ _ _ (dt_cl L g σ hg hσ p) (tc (t1 g1)) (dB p) (bn _)) (mul_cl _ _ _ _ (dt_cl L g σ hg hσ r) (tc (t1 g2)) (dB r) (bn _))
  have k := obs_tr L g σ m m' p r n0 g1 g2 l1 l2 h1 h2 hn e1 e2 hσ
  exact ⟨le_tr _ _ _ _ (fun s => (k s).1) cl cr, le_tr _ _ _ _ (fun s => (k s).2) (neg_cl _ _ cl) cr⟩

end

/-! ## the losses -/

variable (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)
include hg hσ

/-- **the partition functions at even time sides** -/
theorem cv (i d k : Nat) : Le (fun q => ratR.mul (An L g σ (t1 (i + k)) q) (An L g σ (t1 (i + d)) q)) (fun q => ratR.mul (An L g σ (t1 i) q) (An L g σ (t1 (i + d + k)) q)) := by
  have tc := ta_cl L g σ hg hσ
  have bn := an_bd L g σ hg hσ
  refine le_tr _ _ _ _ (fun s => ?_) (mul_cl _ _ _ _ (tc (t1 (i + k))) (tc (t1 (i + d))) (bn _) (bn _)) (mul_cl _ _ _ _ (tc (t1 i)) (tc (t1 (i + d + k))) (bn _) (bn _))
  refine sc4 _ _ _ _ _ _ _ _ (wpr _ _ _ _ _ ?_) (ratO.mul_nonneg _ _ (BoxDbl.pr_pos _ (BoxDbl.cf_pos (od s)) _).1 (BoxDbl.pr_pos _ (BoxDbl.cf_pos (od s)) _).1)
    (CorrTr.zt_conv (Sl L) (Vm L g σ s) (vsy L g σ s) i d k)
  show i + k + (i + k) + 1 + 1 + (i + d + (i + d) + 1 + 1) = i + i + 1 + 1 + (i + d + k + (i + d + k) + 1 + 1)
  lib_nat

/-- **one term against the partition function** -/
theorem term (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (p d n : Nat) (ε : Q) (hε : ratO.le ratR.zero ε) (hA : Le (sq (An L g σ (t1 p))) (cm (ratR.add ratR.one ε) (An L g σ (t2 p))))
    (e : p + d + (p + 1) + (p + 1) = t1 n) : Le (Tm L g σ p (p + d)) (cm (ratR.mul ε (ratR.add ratR.one ε)) (sq (An L g σ (t1 n)))) := by
  have bn := an_bd L g σ hg hσ
  have an1 : ∀ n q, ratO.le ratR.one (An L g σ (n + 1) q) := fun n q => SideLim.an_ge L g σ hL n q
  have eA : ∀ n, Eb (An L g σ (n + 1)) := fun n => eb_nb _ ⟨bn _, fun q => ratO.le_trans _ _ _ one_nn (an1 n q)⟩
  have ε1 : ratO.le ratR.zero (ratR.add ratR.one ε) := LimLe.add_nn _ _ one_nn hε
  have c1 := cv L g σ hg hσ p d (p + 1)
  have c2 := cv L g σ hg hσ p (d + (p + 1)) (p + 1)
  have s4 := BoxDbl.an_dbl L g σ hg hσ n
  have ix : An L g σ (t1 (p + (d + (p + 1)) + (p + 1))) = An L g σ (n + n + 1 + (n + n + 1) + 1) := congrArg (fun i => An L g σ (t1 i)) ((show p + (d + (p + 1)) + (p + 1) = p + d + (p + 1) + (p + 1) by lib_nat).trans e)
  have ix2 : An L g σ (t1 (p + (d + (p + 1)))) = An L g σ (t1 (p + d + (p + 1))) := congrArg (fun i => An L g σ (t1 i)) (show p + (d + (p + 1)) = p + d + (p + 1) by lib_nat)
  rw [ix, ix2] at c2
  have d0 : Le (fun q => ratR.add (ratR.mul (An L g σ (t1 p) q) (An L g σ (t1 p) q)) (ratR.neg (An L g σ (t2 p) q))) (cm ε (An L g σ (t2 p))) := by
    refine le_cg _ _ _ _ (fun _ => rfl) (fun q => ?_) (le_add _ _ _ _ hA (le_ref (fun q => ratR.neg (An L g σ (t2 p) q))))
    show ratR.add (ratR.mul (ratR.add ratR.one ε) (An L g σ (t2 p) q)) (ratR.neg (An L g σ (t2 p) q)) = ratR.mul ε (An L g σ (t2 p) q)
    generalize An L g σ (t2 p) q = x
    lib_ring
  have s1 := le_mulE _ _ _ (eA (p + d + (p + d))) d0
  have s2 := cm_le ε hε _ _ c1
  have s3 : Le (fun q => ratR.mul (An L g σ (t1 p) q) (An L g σ (t1 (p + d + (p + 1))) q)) (cm (ratR.add ratR.one ε) (An L g σ (n + n + 1 + (n + n + 1) + 1))) := by
    refine le_cancel _ _ (An L g σ (t1 p)) ratR.one one_pos (an1 (p + p)) ?_
    have u1 := le_mulE _ _ _ (eA (p + d + (p + 1) + (p + d + (p + 1)))) hA
    have u2 := cm_le _ ε1 _ _ c2
    refine le_tran _ _ _ (le_cg _ _ _ _ (fun q => ?_) (fun q => ?_) u1) (le_cg _ _ _ _ (fun _ => rfl) (fun q => ?_) u2)
    · show ratR.mul (An L g σ (t1 (p + d + (p + 1))) q) (ratR.mul (An L g σ (t1 p) q) (An L g σ (t1 p) q)) = _
      generalize An L g σ (t1 (p + d + (p + 1))) q = x
      generalize An L g σ (t1 p) q = y
      lib_ring
    · show ratR.mul (An L g σ (t1 (p + d + (p + 1))) q) (ratR.mul (ratR.add ratR.one ε) (An L g σ (t2 p) q)) =
        ratR.mul (ratR.add ratR.one ε) (ratR.mul (An L g σ (t2 p) q) (An L g σ (t1 (p + d + (p + 1))) q))
      generalize An L g σ (t1 (p + d + (p + 1))) q = x
      generalize An L g σ (t2 p) q = y
      lib_ring
    · show ratR.mul (ratR.add ratR.one ε) (ratR.mul (An L g σ (t1 p) q) (An L g σ (n + n + 1 + (n + n + 1) + 1) q)) = ratR.mul (An L g σ (t1 p) q) (ratR.mul (ratR.add ratR.one ε) (An L g σ (n + n + 1 + (n + n + 1) + 1) q))
      generalize An L g σ (n + n + 1 + (n + n + 1) + 1) q = x
      generalize An L g σ (t1 p) q = y
      lib_ring
  have s5 := cm_le ε hε _ _ (le_tran _ _ _ s3 (cm_le _ ε1 _ _ s4))
  refine le_tran _ _ _ (le_cg _ _ _ _ (fun q => ratR.mul_comm _ _) (fun q => ?_) s1) (le_tran _ _ _ s2 (le_cg _ _ _ _ (fun _ => rfl) (fun q => ?_) s5))
  · show ratR.mul (An L g σ (t1 (p + d)) q) (ratR.mul ε (An L g σ (t2 p) q)) = ratR.mul ε (ratR.mul (An L g σ (t2 p) q) (An L g σ (t1 (p + d)) q))
    generalize An L g σ (t1 (p + d)) q = x
    generalize An L g σ (t2 p) q = y
    lib_ring
  · exact (ratR.mul_assoc _ _ _).symm

/-- **the connected correlation of two products of plaquettes in the box** -/
theorem corr_box (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (m m' p r n : Nat) (l1 l2 : Ob) (h1 : Ok L m l1) (h2 : Ok L m' l2) (hn : t1 n = m + (p + p + 1) + 1 + (m' + (r + r + 1) + 1) + 1)
    (d d' : Nat) (e1 : p + d = m' + (r + r + 1) + 1 + m + 1) (e2 : r + d' = m + (p + p + 1 + m' + 1) + 1) (ε ε' : Q) (hε : ratO.le ratR.zero ε) (hε' : ratO.le ratR.zero ε')
    (hA : Le (sq (An L g σ (t1 p))) (cm (ratR.add ratR.one ε) (An L g σ (t2 p)))) (hA' : Le (sq (An L g σ (t1 r))) (cm (ratR.add ratR.one ε') (An L g σ (t2 r)))) :
    Le (Dc L g σ m p (t1 n) l1 l2) (cm (ratR.add (ratR.mul ε (ratR.add ratR.one ε)) (ratR.mul ε' (ratR.add ratR.one ε'))) (sq (An L g σ (t1 n)))) ∧
      Le (fun q => ratR.neg (Dc L g σ m p (t1 n) l1 l2 q)) (cm (ratR.add (ratR.mul ε (ratR.add ratR.one ε)) (ratR.mul ε' (ratR.add ratR.one ε'))) (sq (An L g σ (t1 n)))) := by
  have c := corr_an L g σ m m' p r (t1 n) (p + d) (r + d') l1 l2 h1 h2 hn e1 e2 hg hσ
  have a1 := term L g σ hg hσ hL p d n ε hε hA (by
    rw [e1, hn]
    lib_nat)
  have a2 := term L g σ hg hσ hL r d' n ε' hε' hA' (by
    rw [e2, hn]
    lib_nat)
  have s := le_cg _ _ _ (cm (ratR.add (ratR.mul ε (ratR.add ratR.one ε)) (ratR.mul ε' (ratR.add ratR.one ε'))) (sq (An L g σ (t1 n)))) (fun _ => rfl) (fun q => by
    show ratR.add (ratR.mul (ratR.mul ε (ratR.add ratR.one ε)) (sq (An L g σ (t1 n)) q)) (ratR.mul (ratR.mul ε' (ratR.add ratR.one ε')) (sq (An L g σ (t1 n)) q)) =
      ratR.mul (ratR.add (ratR.mul ε (ratR.add ratR.one ε)) (ratR.mul ε' (ratR.add ratR.one ε'))) (sq (An L g σ (t1 n)) q)
    generalize sq (An L g σ (t1 n)) q = x
    lib_ring) (le_add _ _ _ _ a1 a2)
  exact ⟨le_tran _ _ _ c.1 s, le_tran _ _ _ c.2 s⟩

end

end CorrBox

#print axioms CorrBox.obs_tr
#print axioms CorrBox.corr_an
#print axioms CorrBox.cv
#print axioms CorrBox.term
#print axioms CorrBox.corr_box
