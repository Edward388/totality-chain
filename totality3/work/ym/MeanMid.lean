/-
  ym/MeanMid — T45, CL3, boxes with general sides, step 13b: the means of a product of plaquettes at two arbitrary even time sides.
    pair_id    with W an insertion on m + 1 steps, the identity of ym/RepKer with powers of the step kernel of different lengths a, b in the
               place of the second observable:  tr(W K_a') z_b − z_a tr(W K_b') = y1 + y2
    y1_bd, y2_bd   y1² ≤ (z(2p+2)² − z(4p+4))² z(..) z(..), and the same with r
    mean_two   **if the losses of the boxes with 2 p + 2 and 2 r + 2 time steps are at most 1 + ε and 1 + ε', then for the time sides
               n1, n2 which leave 2 p + 2 steps before and 2 r + 2 steps after a common point, the means of every product of plaquettes in
               m + 1 steps differ by at most ε (1 + ε) + ε' (1 + ε')**
  There is no condition on the ratio of the two time sides, and no constant depends on the slice, on the coupling or on the number of
  plaquettes.  The losses are hypotheses here.  Lean 4 core only, no axioms.
-/
import ym.SideMid
import ym.MeanStep

namespace MeanMid

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos SliceKer LatKer BoxKer TimeLay TrunProd TrBox LimLe GSeq BoxIter
open RadMom (ab ab_add)
open YMChain (Pos)
open ExpRat (cfQ)
open OpPow (Dom dom_cmp pow_dom sqk cmp_sy)
open StepPair (tr_cyc hf_nn)
open WedgeLoss (hf hf2 wd wd_cmp wd_tr wd_sym)
open GramCorr (Gp)
open LocIns (Sw sw_sy sw_tr sw_dom)
open ObsRefl (ve_tr ve_sm)
open RepKer (tn tn_cmp tn_tr tn_val A1 E1 E2 Nk corr_id)
open RepBd (form ip_k tn_dom a1_dom dom_ve kp_dd)
open CorrTr (zt Gz gp_z gz_nn zt_nn nk_ext nk_u nk_w kk)
open BoxDbl (b2 Vm An ta' ta_cl an_bd vsy pr_pos cf_pos eq_ref)
open ClosedStep (cm sq le_cg cm_le Nb nb_sq nb_cm)
open InPlane (Eb eb_cl eb_nb eb_mul le_mulE dT dt_cl dt_nn ta_nn neg_cl bd_neg pr_two)
open PairBox (t1 t2)
open MultiIns (Pc)
open ObsBox (Ob Ok Wo wo_dom ot oq obs_cl)
open MeanStep (Me)

/-! ## the kernels -/

section
variable (S : Nat)

theorem tn_sy2 (G H : MP) (hG : Sy S G) (hH : Sy S H) : Sy (S + S) (tn S G H) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := WedgeLoss.spl S p hp up
  obtain ⟨y, y', e', hy, hy', uy, uy'⟩ := WedgeLoss.spl S q hq uq
  rw [e, e', tn_val S G H x x' y y' hx hx' hy hy', tn_val S G H y y' x x' hy hy' hx hx', hG x y hx hy ux uy, hH x' y' hx' hy' ux' uy']

/-- a kernel dominated by a product of two kernels against an antisymmetric square -/
theorem wd_two (k M G H : MP) (hk : Sy S k) (hG : Sy S G) (hH : Sy S H) (hd : Dom (S + S) M (tn S G H)) :
    ratO.le (ratR.mul (tr (S + S) (cmp (S + S) M (wd S (cmp S k k)))) (tr (S + S) (cmp (S + S) M (wd S (cmp S k k)))))
      (ratR.mul (ratR.mul (ratR.mul hf (Gp S (cmp S k k))) (ratR.mul hf (Gp S (cmp S k k)))) (ratR.mul (tr S (cmp S G G)) (tr S (cmp S H H)))) := by
  have hw := wd_sym S k hk
  have hT := tn_sy2 S G H hG hH
  have c := wd_cmp S k k
  have q := pow_dom (S + S) (S + S) (wd S k) (Sw (S + S) M) (tn S G H) (sw_sy (S + S) M) (sw_dom (S + S) M (tn S G H) hT hd) 0
  rw [form (S + S) (wd S k) (Sw (S + S) M) hw (sw_sy (S + S) M), sw_tr (S + S) M _ (cmp_sy (S + S) (wd S k) hw), ip_k (S + S) (wd S k) hw,
    tr_ext _ _ _ c, wd_tr S (cmp S k k) (cmp_sy S k hk), tr_ext _ _ _ (cmp_ext _ _ _ _ _ (ve_refl _ M) c)] at q
  have t : tr (S + S) (sqk (S + S) (tn S G H) (0 + 1)) = ratR.mul (tr S (cmp S G G)) (tr S (cmp S H H)) := (tr_ext _ _ _ (tn_cmp S G H G H)).trans (tn_tr S _ _)
  rw [t] at q
  exact q

variable (V : MP) (hV : Sy S V) (hD : Dom S V V)

/-- the kernel of 2 p + 2 steps as a square -/
abbrev Kq (p : Nat) : MP := cmp S (kp S V p) (kp S V p)

/-- the two terms -/
def y1 (W : MP) (m p r a b : Nat) : Q := ratR.mul (ratR.add ratR.one ratR.one) (E1 S W (kp S V m) (Kq S V p) (kp S V a) (kp S V b) (Kq S V r))
def y2 (W : MP) (m p r a b : Nat) : Q := ratR.mul (ratR.add ratR.one ratR.one) (E2 S W (kp S V m) (Kq S V p) (kp S V a) (kp S V b) (Kq S V r))

/-- **the identity** -/
theorem pair_id (W : MP) (m p r a b : Nat) :
    ratR.add (ratR.mul (tr S (cmp S W (kp S V (p + p + 1 + (a + (r + r + 1) + 1) + 1)))) (zt S V (m + (p + p + 1) + 1 + (b + (r + r + 1) + 1) + 1)))
        (ratR.neg (ratR.mul (zt S V (m + (p + p + 1) + 1 + (a + (r + r + 1) + 1) + 1)) (tr S (cmp S W (kp S V (p + p + 1 + (b + (r + r + 1) + 1) + 1)))))) =
      ratR.add (y1 S V W m p r a b) (y2 S V W m p r a b) := by
  have i := corr_id S W (kp S V m) (Kq S V p) (kp S V a) (kp S V b) (Kq S V r)
  have n := fun W X => nk_ext S _ _ _ _ W X (kk S V p p) (kk S V r r)
  rw [n, n, n, n, nk_w, nk_u, nk_u, nk_w] at i
  unfold y1 y2
  rw [i]
  generalize E1 S W (kp S V m) (Kq S V p) (kp S V a) (kp S V b) (Kq S V r) = u
  generalize E2 S W (kp S V m) (Kq S V p) (kp S V a) (kp S V b) (Kq S V r) = v
  lib_ring

/-- twice a half -/
theorem dbh (x G T : Q) (h : ratO.le (ratR.mul x x) (ratR.mul (ratR.mul (ratR.mul hf G) (ratR.mul hf G)) T)) :
    ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) x) (ratR.mul (ratR.add ratR.one ratR.one) x)) (ratR.mul (ratR.mul G G) T) := by
  have a := LimLe.le_mulr _ _ _ (SphPos.sq0 (ratR.add ratR.one ratR.one)) h
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_))
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add hf hf) (ratR.add hf hf)) (ratR.mul (ratR.mul G G) T)) ?_ ?_
  · generalize hf = f
    lib_ring
  · rw [hf2]
    lib_ring

variable (W : MP) (m p r a b : Nat) (hW : Dom S W (kp S V m))
include hV hD hW

theorem y1_bd (ga gb : Nat) (ea : ga = a + (r + r + 1) + 1 + m + 1) (eb : gb = b + (r + r + 1) + 1 + m + 1) :
    ratO.le (ratR.mul (y1 S V W m p r a b) (y1 S V W m p r a b)) (ratR.mul (ratR.mul (Gz S V p) (Gz S V p)) (ratR.mul (zt S V (ga + ga + 1)) (zt S V (gb + gb + 1)))) := by
  have K := kp_dd S V hD
  have Y := kp_sym S V hV
  have dr : Dom S (Kq S V r) (Kq S V r) := dom_cmp S _ _ _ _ (K r) (K r)
  have s := fun n n' => ve_sm S _ _ (kp_add S V n' n)
  have r0 := ve_refl S
  have e : ∀ c, VE S (cmp S (cmp S (kp S V c) (Kq S V r)) (kp S V m)) (kp S V (c + (r + r + 1) + 1 + m + 1)) := fun c =>
    ve_tr S _ _ _ (cmp_ext S _ _ _ _ (ve_tr S _ _ _ (cmp_ext S _ _ _ _ (r0 _) (s r r)) (s c (r + r + 1))) (r0 _)) (s (c + (r + r + 1) + 1) m)
  have t : E1 S W (kp S V m) (Kq S V p) (kp S V a) (kp S V b) (Kq S V r) =
      tr (S + S) (cmp (S + S) (cmp (S + S) (tn S (cmp S (kp S V a) (Kq S V r)) (cmp S (kp S V b) (Kq S V r))) (A1 S W (kp S V m))) (wd S (Kq S V p))) := by
    unfold E1
    rw [tr_cyc]
    exact tr_ext _ _ _ (ve_sm _ _ _ (assoc (S + S) _ _ _))
  have q := wd_two S (kp S V p) (cmp (S + S) (tn S (cmp S (kp S V a) (Kq S V r)) (cmp S (kp S V b) (Kq S V r))) (A1 S W (kp S V m))) (kp S V ga) (kp S V gb) (Y p) (Y ga) (Y gb) (by
    refine dom_ve (S + S) _ _ _ (dom_cmp (S + S) _ _ _ _ (tn_dom S _ _ _ _ (dom_cmp S _ _ _ _ (K a) dr) (dom_cmp S _ _ _ _ (K b) dr)) (a1_dom S W (kp S V m) hW (K m))) ?_
    refine ve_tr _ _ _ _ (tn_cmp S _ _ _ _) (fun u v hu hv uu uv => ?_)
    obtain ⟨x, x', e1, hx, hx', ux, ux'⟩ := WedgeLoss.spl S u hu uu
    obtain ⟨y, y', e2, hy, hy', uy, uy'⟩ := WedgeLoss.spl S v hv uv
    rw [e1, e2, tn_val S _ _ x x' y y' hx hx' hy hy', tn_val S _ _ x x' y y' hx hx' hy hy', e a x y hx hy ux uy, e b x' y' hx' hy' ux' uy', ← ea, ← eb])
  rw [← t, gp_z S V hV p, tr_ext S _ _ (kk S V ga ga), tr_ext S _ _ (kk S V gb gb)] at q
  exact dbh _ _ _ q

theorem y2_bd (ga gb : Nat) (ea : ga = m + (p + p + 1 + a + 1) + 1) (eb : gb = m + (p + p + 1 + b + 1) + 1) :
    ratO.le (ratR.mul (y2 S V W m p r a b) (y2 S V W m p r a b)) (ratR.mul (ratR.mul (Gz S V r) (Gz S V r)) (ratR.mul (zt S V (ga + ga + 1)) (zt S V (gb + gb + 1)))) := by
  have K := kp_dd S V hD
  have Y := kp_sym S V hV
  have dp : Dom S (Kq S V p) (Kq S V p) := dom_cmp S _ _ _ _ (K p) (K p)
  have s := fun n n' => ve_sm S _ _ (kp_add S V n' n)
  have r0 := ve_refl S
  have e : ∀ c, VE S (cmp S (kp S V m) (cmp S (Kq S V p) (kp S V c))) (kp S V (m + (p + p + 1 + c + 1) + 1)) := fun c =>
    ve_tr S _ _ _ (cmp_ext S _ _ _ _ (r0 _) (ve_tr S _ _ _ (cmp_ext S _ _ _ _ (s p p) (r0 _)) (s (p + p + 1) c))) (s m (p + p + 1 + c + 1))
  have q := wd_two S (kp S V r) (cmp (S + S) (A1 S W (kp S V m)) (tn S (cmp S (Kq S V p) (kp S V a)) (cmp S (Kq S V p) (kp S V b)))) (kp S V ga) (kp S V gb) (Y r) (Y ga) (Y gb) (by
    refine dom_ve (S + S) _ _ _ (dom_cmp (S + S) _ _ _ _ (a1_dom S W (kp S V m) hW (K m)) (tn_dom S _ _ _ _ (dom_cmp S _ _ _ _ dp (K a)) (dom_cmp S _ _ _ _ dp (K b)))) ?_
    refine ve_tr _ _ _ _ (tn_cmp S _ _ _ _) (fun u v hu hv uu uv => ?_)
    obtain ⟨x, x', e1, hx, hx', ux, ux'⟩ := WedgeLoss.spl S u hu uu
    obtain ⟨y, y', e2, hy, hy', uy, uy'⟩ := WedgeLoss.spl S v hv uv
    rw [e1, e2, tn_val S _ _ x x' y y' hx hx' hy hy', tn_val S _ _ x x' y y' hx hx' hy hy', e a x y hx hy ux uy, e b x' y' hx' hy' ux' uy', ← ea, ← eb])
  rw [gp_z S V hV r, tr_ext S _ _ (kk S V ga ga), tr_ext S _ _ (kk S V gb gb)] at q
  exact dbh _ _ _ q

end

/-! ## the limit -/

theorem le_root0 (a b : Sq) (hb : ∀ m, ratO.le ratR.zero (b m)) (h : Le (sq a) (sq b)) : Le a b := fun δ hδ => by
  obtain ⟨m, hm⟩ := h (ratR.mul δ δ) (HomPos.pos_mul _ _ hδ hδ)
  refine ⟨m, fun i => CorrAny.of_sq _ _ (LimLe.add_nn _ _ (hb _) hδ.1) (ratO.le_trans _ _ _ (hm i) ?_)⟩
  have u := ratO.mul_nonneg _ _ hδ.1 (hb (m + i))
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ u u) (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.add (ratR.mul (ratR.add (b (m + i)) δ) (ratR.add (b (m + i)) δ)) (ratR.neg (ratR.add (ratR.mul (b (m + i)) (b (m + i))) (ratR.mul δ δ)))
  generalize b (m + i) = x
  lib_ring

/-- the square of a sequence below a product of two -/
theorem le_geo (y P R A B : Sq) (c : Q) (hc : ratO.le ratR.zero c) (nA : Nb A) (nB : Nb B) (eP : Eb P) (h : ∀ s, ratO.le (ratR.mul (y s) (y s)) (ratR.mul (P s) (R s)))
    (hP : Le P (cm c (sq A))) (hR : Le R (cm c (sq B))) : Le y (cm c (fun s => ratR.mul (A s) (B s))) ∧ Le (fun s => ratR.neg (y s)) (cm c (fun s => ratR.mul (A s) (B s))) := by
  have k1 := le_mulE _ _ _ eP hR
  have nB' := nb_cm c hc _ (nb_sq _ nB)
  have k2 := le_mul _ _ _ nB'.bd nB'.nn hP
  have k3 : Le (sq y) (sq (cm c (fun s => ratR.mul (A s) (B s)))) := le_tran _ _ _ (le_of _ _ h) (le_tran _ _ _ k1 (le_cg _ _ _ _ (fun s => ratR.mul_comm _ _) (fun s => by
    show ratR.mul (ratR.mul c (ratR.mul (B s) (B s))) (ratR.mul c (ratR.mul (A s) (A s))) = ratR.mul (ratR.mul c (ratR.mul (A s) (B s))) (ratR.mul c (ratR.mul (A s) (B s)))
    lib_ring) k2))
  have nn : ∀ s, ratO.le ratR.zero (cm c (fun s => ratR.mul (A s) (B s)) s) := fun s => ratO.mul_nonneg _ _ hc (ratO.mul_nonneg _ _ (nA.nn s) (nB.nn s))
  exact ⟨le_root0 _ _ nn k3, le_root0 _ _ nn (le_cg _ _ _ _ (fun s => by
    show ratR.mul (y s) (y s) = ratR.mul (ratR.neg (y s)) (ratR.neg (y s))
    lib_ring) (fun _ => rfl) k3)⟩

theorem dsm (a b c : Q) : ratR.mul a (ratR.add b c) = ratR.add (ratR.mul a b) (ratR.mul a c) := by lib_ring

theorem wdi (x y A B C D : Q) : ratR.add (ratR.mul (ratR.mul x A) (ratR.mul y B)) (ratR.neg (ratR.mul (ratR.mul x C) (ratR.mul y D))) =
    ratR.mul (ratR.mul x y) (ratR.add (ratR.mul A B) (ratR.neg (ratR.mul C D))) := by lib_ring

/-- the weights -/
theorem wgt (wa wb x ga gb y G Ta Tb : Q) (e1 : ratR.mul wa wa = ratR.mul (ratR.mul x x) ga) (e2 : ratR.mul wb wb = ratR.mul (ratR.mul x x) gb)
    (h : ratO.le (ratR.mul y y) (ratR.mul (ratR.mul G G) (ratR.mul Ta Tb))) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul wa wb) y) (ratR.mul (ratR.mul wa wb) y))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul x x) G) (ratR.mul ga Ta)) (ratR.mul (ratR.mul (ratR.mul x x) G) (ratR.mul gb Tb))) := by
  have a := LimLe.le_mulr _ _ _ (SphPos.sq0 (ratR.mul wa wb)) h
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_))
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.mul wa wa) (ratR.mul wb wb)) (ratR.mul (ratR.mul G G) (ratR.mul Ta Tb))) (by lib_ring) ?_
  rw [e1, e2]
  lib_ring

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2)

theorem dt_z (p s : Nat) : dT L g σ p s = ratR.mul (ratR.mul (pr (fun _ => cfQ (od s)) (t1 p + 1)) (pr (fun _ => cfQ (od s)) (t1 p + 1))) (Gz (Sl L) (Vm L g σ s) p) := by
  unfold dT ta' Gz
  rw [pr_two _ (t1 p)]
  show _ = ratR.mul _ (ratR.add (ratR.mul (tr (Sl L) (kp (Sl L) (Vm L g σ s) (t1 p))) (tr (Sl L) (kp (Sl L) (Vm L g σ s) (t1 p)))) (ratR.neg (tr (Sl L) (kp (Sl L) (Vm L g σ s) (t1 (t1 p))))))
  generalize pr (fun _ => cfQ (od s)) (t1 p + 1) = x
  generalize tr (Sl L) (kp (Sl L) (Vm L g σ s) (t1 p)) = y
  generalize tr (Sl L) (kp (Sl L) (Vm L g σ s) (t1 (t1 p))) = z
  lib_ring

include hg hσ hL

/-- one term of the bound at every order of truncation, and its limit -/
theorem side_t (p d n : Nat) (ε : Q) (hε : ratO.le ratR.zero ε) (hA : Le (sq (An L g σ (t1 p))) (cm (ratR.add ratR.one ε) (An L g σ (t2 p)))) (e : p + d + (p + 1) + (p + 1) = t1 n) :
    Eb (fun s => ratR.mul (dT L g σ p s) (ta' L g σ (t1 (p + d)) s)) ∧ Le (fun s => ratR.mul (dT L g σ p s) (ta' L g σ (t1 (p + d)) s)) (cm (ratR.mul ε (ratR.add ratR.one ε)) (sq (An L g σ (t1 n)))) := by
  have bn := an_bd L g σ hg hσ
  have dB : Bd (fun q => ratR.add (ratR.mul (An L g σ (t1 p) q) (An L g σ (t1 p) q)) (ratR.neg (An L g σ (t2 p) q))) := bd_add _ _ (bd_mul _ _ (bn _) (bn _)) (bd_neg _ (bn _))
  have c := mul_cl _ _ _ _ (dt_cl L g σ hg hσ p) (ta_cl L g σ hg hσ (t1 (p + d))) dB (bn _)
  exact ⟨eb_cl _ _ c (bd_mul _ _ dB (bn _)) (fun s => ratO.mul_nonneg _ _ (dt_nn L g σ p s) (ta_nn L g σ (p + d) s)),
    le_tran _ _ _ (le_tr _ _ _ _ (fun _ => ratO.le_refl _) (eq_ref _) c) (CorrBox.term L g σ hg hσ hL p d n ε hε hA e)⟩

/-- **the means at two time sides** -/
theorem mean_two (w : Ob) (m p r a b na nb : Nat) (hw : Ok L m w) (ha : t1 na = m + (p + p + 1) + 1 + (a + (r + r + 1) + 1) + 1) (hb : t1 nb = m + (p + p + 1) + 1 + (b + (r + r + 1) + 1) + 1)
    (da db da' db' : Nat) (e1 : p + da = a + (r + r + 1) + 1 + m + 1) (e2 : p + db = b + (r + r + 1) + 1 + m + 1)
    (e1' : r + da' = m + (p + p + 1 + a + 1) + 1) (e2' : r + db' = m + (p + p + 1 + b + 1) + 1) (ε ε' : Q) (hε : ratO.le ratR.zero ε) (hε' : ratO.le ratR.zero ε')
    (hA : Le (sq (An L g σ (t1 p))) (cm (ratR.add ratR.one ε) (An L g σ (t2 p)))) (hA' : Le (sq (An L g σ (t1 r))) (cm (ratR.add ratR.one ε') (An L g σ (t2 r)))) :
    Me (oq L g σ (t1 na) w) (An L g σ (t1 na)) (oq L g σ (t1 nb) w) (An L g σ (t1 nb)) (ratR.add (ratR.mul ε (ratR.add ratR.one ε)) (ratR.mul ε' (ratR.add ratR.one ε'))) := by
  have bn := an_bd L g σ hg hσ
  have tc := ta_cl L g σ hg hσ
  have N : ∀ n, Nb (An L g σ (n + 1)) := fun n => ⟨bn _, fun q => ratO.le_trans _ _ _ one_nn (SideLim.an_ge L g σ hL n q)⟩
  have c0 : ∀ x : Q, ratO.le ratR.zero x → ratO.le ratR.zero (ratR.mul x (ratR.add ratR.one x)) := fun x hx => ratO.mul_nonneg _ _ hx (LimLe.add_nn _ _ one_nn hx)
  let W : Nat → MP := fun s => Pc (Sl L) (Wo L g σ s w) m
  let u : Nat → Nat → Q := fun n s => pr (fun _ => cfQ (od s)) (n + 1)
  let Y1 : Sq := fun s => ratR.mul (ratR.mul (u (t1 na) s) (u (t1 nb) s)) (y1 (Sl L) (Vm L g σ s) (W s) m p r a b)
  let Y2 : Sq := fun s => ratR.mul (ratR.mul (u (t1 na) s) (u (t1 nb) s)) (y2 (Sl L) (Vm L g σ s) (W s) m p r a b)
  have dW : ∀ s, Dom (Sl L) (W s) (kp (Sl L) (Vm L g σ s) m) := fun s => MultiIns.pc_dom (Sl L) (Vm L g σ s) m _ (fun j _ => wo_dom L g σ hσ s m w hw j)
  -- the weights
  have uw : ∀ (n q G s : Nat), n + 1 + (n + 1) = t1 q + 1 + (t1 q + 1) + (t1 G + 1) → ratR.mul (u n s) (u n s) = ratR.mul (ratR.mul (u (t1 q) s) (u (t1 q) s)) (u (t1 G) s) := fun n q G s h => by
    show ratR.mul (pr _ _) (pr _ _) = ratR.mul (ratR.mul (pr _ _) (pr _ _)) (pr _ _)
    rw [← pr_add, ← pr_add, ← pr_add, h]
  have i1 : ∀ c n d, t1 n = m + (p + p + 1) + 1 + (c + (r + r + 1) + 1) + 1 → p + d = c + (r + r + 1) + 1 + m + 1 → t1 n + 1 + (t1 n + 1) = t1 p + 1 + (t1 p + 1) + (t1 (p + d) + 1) := fun c n d h h' => by
    rw [h, h']
    show _ = p + p + 1 + 1 + (p + p + 1 + 1) + (c + (r + r + 1) + 1 + m + 1 + (c + (r + r + 1) + 1 + m + 1) + 1 + 1)
    lib_nat
  have i2 : ∀ c n d, t1 n = m + (p + p + 1) + 1 + (c + (r + r + 1) + 1) + 1 → r + d = m + (p + p + 1 + c + 1) + 1 → t1 n + 1 + (t1 n + 1) = t1 r + 1 + (t1 r + 1) + (t1 (r + d) + 1) := fun c n d h h' => by
    rw [h, h']
    show _ = r + r + 1 + 1 + (r + r + 1 + 1) + (m + (p + p + 1 + c + 1) + 1 + (m + (p + p + 1 + c + 1) + 1) + 1 + 1)
    lib_nat
  have j1 : ∀ c n d, t1 n = m + (p + p + 1) + 1 + (c + (r + r + 1) + 1) + 1 → p + d = c + (r + r + 1) + 1 + m + 1 → p + d + (p + 1) + (p + 1) = t1 n := fun c n d h h' => by
    rw [h, h']
    lib_nat
  have j2 : ∀ c n d, t1 n = m + (p + p + 1) + 1 + (c + (r + r + 1) + 1) + 1 → r + d = m + (p + p + 1 + c + 1) + 1 → r + d + (r + 1) + (r + 1) = t1 n := fun c n d h h' => by
    rw [h, h']
    lib_nat
  have pa := side_t L g σ hg hσ hL p da na ε hε hA (j1 a na da ha e1)
  have pb := side_t L g σ hg hσ hL p db nb ε hε hA (j1 b nb db hb e2)
  have ra := side_t L g σ hg hσ hL r da' na ε' hε' hA' (j2 a na da' ha e1')
  have rb := side_t L g σ hg hσ hL r db' nb ε' hε' hA' (j2 b nb db' hb e2')
  have G1 := le_geo Y1 _ _ _ _ _ (c0 ε hε) (N (na + na)) (N (nb + nb)) pa.1 (fun s => by
    have q := wgt _ _ _ _ _ _ _ _ _ (uw (t1 na) p (p + da) s (i1 a na da ha e1)) (uw (t1 nb) p (p + db) s (i1 b nb db hb e2))
      (y1_bd (Sl L) (Vm L g σ s) (vsy L g σ s) (CorrBox.vdom L g σ hσ s) (W s) m p r a b (dW s) (p + da) (p + db) e1 e2)
    rw [dt_z]
    exact q) pa.2 pb.2
  have G2 := le_geo Y2 _ _ _ _ _ (c0 ε' hε') (N (na + na)) (N (nb + nb)) ra.1 (fun s => by
    have q := wgt _ _ _ _ _ _ _ _ _ (uw (t1 na) r (r + da') s (i2 a na da' ha e1')) (uw (t1 nb) r (r + db') s (i2 b nb db' hb e2'))
      (y2_bd (Sl L) (Vm L g σ s) (vsy L g σ s) (CorrBox.vdom L g σ hσ s) (W s) m p r a b (dW s) (r + da') (r + db') e1' e2')
    rw [dt_z]
    exact q) ra.2 rb.2
  -- the difference
  have ca := obs_cl L g σ hg hσ (p + p + 1 + (a + (r + r + 1) + 1) + 1) m w hw
  have cb := obs_cl L g σ hg hσ (p + p + 1 + (b + (r + r + 1) + 1) + 1) m w hw
  have k : ∀ c n, t1 n = m + (p + p + 1) + 1 + (c + (r + r + 1) + 1) + 1 → p + p + 1 + (c + (r + r + 1) + 1) + 1 + 1 + m = t1 n := fun c n h => by
    rw [h]
    lib_nat
  rw [k a na ha] at ca
  rw [k b nb hb] at cb
  have mle : ∀ c n, t1 n = m + (p + p + 1) + 1 + (c + (r + r + 1) + 1) + 1 → m ≤ t1 n := fun c n h => by
    rw [← k c n h]
    exact Nat.le_add_left _ _
  have ba := ObsMean.oq_bd L g σ hg hσ (t1 na) m (mle a na ha) w hw
  have bb := ObsMean.oq_bd L g σ hg hσ (t1 nb) m (mle b nb hb) w hw
  have D : ∀ s, ratR.add (ratR.mul (ot L g σ (p + p + 1 + (a + (r + r + 1) + 1) + 1) m w s) (ta' L g σ (t1 nb) s)) (ratR.neg (ratR.mul (ta' L g σ (t1 na) s) (ot L g σ (p + p + 1 + (b + (r + r + 1) + 1) + 1) m w s))) =
      ratR.add (Y1 s) (Y2 s) := fun s => by
    have q := pair_id (Sl L) (Vm L g σ s) (W s) m p r a b
    rw [← ha, ← hb] at q
    unfold ot ta'
    rw [k a na ha, k b nb hb]
    show _ = ratR.add (ratR.mul _ (y1 (Sl L) (Vm L g σ s) (W s) m p r a b)) (ratR.mul _ (y2 (Sl L) (Vm L g σ s) (W s) m p r a b))
    refine Eq.trans ?_ (dsm _ _ _)
    rw [← q]
    exact wdi _ _ _ _ _ _
  have cl := add_cl _ _ _ _ (mul_cl _ _ _ _ ca (tc (t1 nb)) ba (bn _)) (neg_cl _ _ (mul_cl _ _ _ _ (tc (t1 na)) cb (bn _) bb))
  have s1 := le_tran _ _ _ (le_tr _ _ _ _ (fun s => R2aAbs.leq ratR ratO _ _ (D s)) cl (eq_ref _)) (le_add _ _ _ _ G1.1 G2.1)
  have s2 := le_tran _ _ _ (le_tr _ _ _ _ (fun s => R2aAbs.leq ratR ratO _ _ (congrArg ratR.neg (D s))) (neg_cl _ _ cl) (eq_ref _)) (le_cg _ _ _ _ (fun s => by
    show ratR.add (ratR.neg (Y1 s)) (ratR.neg (Y2 s)) = ratR.neg (ratR.add (Y1 s) (Y2 s))
    generalize Y1 s = x
    generalize Y2 s = y
    lib_ring) (fun _ => rfl) (le_add _ _ _ _ G1.2 G2.2))
  constructor
  · refine le_cg _ _ _ _ (fun s => ?_) (fun s => ?_) (le_add _ _ _ _ s1 (le_ref (fun s => ratR.mul (oq L g σ (t1 nb) w s) (An L g σ (t1 na) s))))
    · generalize An L g σ (t1 na) s = A
      generalize An L g σ (t1 nb) s = B
      lib_ring
    · show ratR.add (ratR.add (ratR.mul _ (ratR.mul (An L g σ (t1 na) s) (An L g σ (t1 nb) s))) (ratR.mul _ (ratR.mul (An L g σ (t1 na) s) (An L g σ (t1 nb) s)))) _ = _
      generalize An L g σ (t1 na) s = A
      generalize An L g σ (t1 nb) s = B
      lib_ring
  · refine le_cg _ _ _ _ (fun s => ?_) (fun s => ?_) (le_add _ _ _ _ s2 (le_ref (fun s => ratR.mul (oq L g σ (t1 na) w s) (An L g σ (t1 nb) s))))
    · generalize An L g σ (t1 na) s = A
      generalize An L g σ (t1 nb) s = B
      lib_ring
    · show ratR.add (ratR.add (ratR.mul _ (ratR.mul (An L g σ (t1 na) s) (An L g σ (t1 nb) s))) (ratR.mul _ (ratR.mul (An L g σ (t1 na) s) (An L g σ (t1 nb) s)))) _ = _
      generalize An L g σ (t1 na) s = A
      generalize An L g σ (t1 nb) s = B
      lib_ring

end

end MeanMid

#print axioms MeanMid.pair_id
#print axioms MeanMid.y1_bd
#print axioms MeanMid.y2_bd
#print axioms MeanMid.mean_two
