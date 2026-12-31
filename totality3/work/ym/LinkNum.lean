/-
  ym/LinkNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15du): **the partition function of the box is the mean of ym/GridCfg over the links off the tree**.
  The links of ym/GBox are numbered by their sites, those of ym/GridCfg with the tree first.  The product Haar integral does not depend on the numbering (ym/PermLink, ym/TrBox),
  it is a finite sum over configurations (ym/HaarSum), and the links of the tree can be 1 (ym/FixMean).
    B            the numbering of the links of ym/GBox by a numbering of ym/AxOne
    vals         **the partition function is the finite mean of the truncated exponential of the action**, with the links read in this numbering
    spl          a mean over v + b links is a mean over the first v and the last b
    act_l        the action is 2 λ (number of plaquettes) − λ Ad
    pf           **zn at the coupling 2 λ is the mean of fw over the links off the tree**, for every order of truncation and all exact sums of large degree
  So the partition functions of BandP are the means of ym/CellLat.  The numbers there are not chosen; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SiteNum
import ym.TrBox
import ym.KerSum
import ym.FixMean

namespace LinkNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos
open YMChain TwistGap SheetSum
open GaussSum (sm)
open CubeMono (I I_cg I_c)
open SliceGp (Un unG cfG Cf vl)
open PushProd (I_pr)
open LinkInv (Pd wn ln wn_one)
open PolyInv (Ri Li)
open ChiExp (Exa)
open HaarSum (enc enc_len enc_uc lq_enc int_sum)
open KerSum (dg_ex)
open PolyMap (dg_le)
open UnitAct (lq)
open GaugeAct (ul)
open HalfOb (Pt)
open TreeAll (Trs)
open AxOne (Sg N1)
open BoxAt (nB)
open BoxPlq (PL lb D6)
open BoxTurn (Ad ad_cg)
open BoxLow (nP)
open GridCfg (nu d4 d4_l fw de)
open FixMean (se)
open Recode (Cod)
open ExpGain (ex)
open TwistBox (St)
open GBox (InS nG ix C4 ccast Act act_ext ZG Lg zg_val lq_eq)
open GSeq (zn od)
open ExpRat (cfQ)
open SiteNum

/-! ## the numbering -/

/-- the point of a site -/
def sp (i j : Nat) (z : St) : Pt i × (Pt j × (Pt j × Pt j)) := (np i z.1, (np j z.2.1, (np j z.2.2.1, np j z.2.2.2)))
theorem sp_st (i j : Nat) (z : Pt i × (Pt j × (Pt j × Pt j))) : sp i j (st i j z) = z := by
  obtain ⟨a, b, c, d⟩ := z
  show (np i (pn i a), (np j (pn j b), (np j (pn j c), np j (pn j d)))) = _
  rw [np_pn, np_pn, np_pn, np_pn]
theorem st_sp (i j : Nat) (z : St) (h : InS (dm i j) z) : st i j (sp i j z) = z := by
  obtain ⟨a, b, c, d⟩ := z
  obtain ⟨h1, h2, h3, h4⟩ := h
  show (pn i (np i a), pn j (np j b), pn j (np j c), pn j (np j d)) = _
  rw [pn_np i a h1, pn_np j b h2, pn_np j c h3, pn_np j d h4]

theorem nj_two : ∀ j, NumSys.nj j 1 = 2 ^ j
  | 0 => rfl
  | j + 1 => by
    rw [two j]
    show NumSys.nj j 1 + NumSys.nj j 1 = _
    rw [nj_two j]

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

include S in
/-- the number of the links -/
theorem count : nG (dm i j) = T.v + S.b := by
  rw [← S.hM, Nat.add_comm 1 T.v, T.hv, OnePt.nj_mul i, OnePt.nj_mul j (NumSys.nj j (NumSys.nj j 1)), OnePt.nj_mul j (NumSys.nj j 1), nj_two, nj_two]
  show 2 ^ i * 2 ^ j * 2 ^ j * 2 ^ j * 4 = _
  generalize 2 ^ i = a
  generalize 2 ^ j = b
  lib_nat

/-- the number of a link -/
def nb (k : St × Nat) : Nat := S.σ ((1 + T.v) * k.2 + T.κ' (sp i j k.1))

/-- **the numbering with the tree first** -/
def B : Cod (St × Nat) (fun p => InS (dm i j) p.1 ∧ p.2 < 4) (T.v + S.b) where
  enc := nb S
  dec := fun l => (st i j (T.κ (S.t2 l)), S.t1 l)
  lt := fun k h => S.hb.lt k.2 _ h.2 ((N1 T).1 _)
  val := fun d h => ⟨st_in i j _, (S.hb.inv d h).1⟩
  de := fun k h => by
    obtain ⟨e1, e2⟩ := S.hb.val k.2 (T.κ' (sp i j k.1)) h.2 ((N1 T).1 _)
    show (st i j (T.κ (S.t2 (S.σ ((1 + T.v) * k.2 + T.κ' (sp i j k.1))))), S.t1 (S.σ ((1 + T.v) * k.2 + T.κ' (sp i j k.1)))) = k
    rw [e1, e2, (N1 T).2.1, st_sp i j k.1 h.1]
  ed := fun d h => by
    obtain ⟨_, h2, h3⟩ := S.hb.inv d h
    show S.σ ((1 + T.v) * S.t1 d + T.κ' (sp i j (st i j (T.κ (S.t2 d))))) = d
    rw [sp_st, (N1 T).2.2.1 _ h2]
    exact h3
end

/-! ## the integral as a finite sum -/

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (σ : St → Nat × Nat → Q) (β : Q)

/-- **the partition function as a finite mean** -/
theorem vals (m : Nat) : ∃ D0, ∀ (D : Nat) (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D →
    zn (dm i j) σ β m = I ratR (wn w (T.v + S.b)) (ln l (T.v + S.b)) (fun x => ex (od m) (Act (dm i j) σ β (fun z μ => vl ratR (T.v + S.b) x (nb S (z, μ))))) := by
  have hn := count S
  obtain ⟨H, h1, h2⟩ := TrBox.recode_ex (ccast hn (C4 (dm i j))) (B S) (LatKer.Eh (TwistBox.YL 2 β (Lg (dm i j) σ)) (od m))
  obtain ⟨D0, h3⟩ := dg_ex H
  refine ⟨D0, fun D w l hD hx => ?_⟩
  show ratR.mul (cfQ (od m)) (integN SU2 haarSU2 (nG (dm i j)) (LatKer.Eh (TwistBox.YL 2 β (Lg (dm i j) σ)) (od m))) = _
  rw [hn, ← h1, int_sum w l D hx _ H (dg_le D0 D hD _ h3), ← I_c]
  refine I_cg ratR _ _ _ _ (fun x => ?_)
  obtain ⟨c', l1, u1, g1, v1⟩ := h2 (enc _ x) (enc_len _ x) (enc_uc _ x)
  rw [v1, zg_val (dm i j) σ β (od m) c' (l1.trans hn.symm) u1, TrBox.e_norm]
  refine congrArg (ExpProdE.expR ratR cfQ (od m)) (act_ext _ _ _ _ _ (fun z μ hz hμ => ?_))
  rw [← lq_enc]
  exact lq_eq (enc _ x) c' _ _ (by
    rw [enc_len]
    exact (B S).lt (z, μ) ⟨hz, hμ⟩) (by
    rw [l1, ← hn]
    exact GBox.ix_lt _ z μ hz hμ) (g1 (z, μ) ⟨hz, hμ⟩).symm
end

/-! ## two groups of links -/

/-- a value before the others -/
def cs (a : H4 Q) (f : Nat → H4 Q) : Nat → H4 Q
  | 0 => a
  | m + 1 => f m

/-- **a mean over v + b links** -/
theorem spl (w : Un ratR → Q) (l : List (Un ratR)) (b : Nat) : ∀ (v n : Nat), v + b = n → ∀ G : (Nat → H4 Q) → Q, (∀ f g, (∀ m, f m = g m) → G f = G g) →
    I ratR (wn w n) (ln l n) (fun x => G (fun m => vl ratR n x m)) = I ratR (wn w v) (ln l v) (fun t => I ratR (wn w b) (ln l b) (fun y => G (se v (fun m => (ul v t m).1) (fun m => vl ratR b y m))))
  | 0, n, h, G, hG => by
    have e : b = n := by rw [← h, Nat.zero_add]
    subst e
    have a := I_cg ratR (wn w b) (ln l b) (fun x => G (fun m => vl ratR b x m)) (fun y => G (se 0 (fun m => (ul 0 () m).1) (fun m => vl ratR b y m))) (fun y => hG _ _ (fun m => rfl))
    rw [a]
    show _ = ratR.add (ratR.mul ratR.one (I ratR (wn w b) (ln l b) (fun y => G (se 0 (fun m => (ul 0 () m).1) (fun m => vl ratR b y m))))) ratR.zero
    generalize I ratR (wn w b) (ln l b) (fun y => G (se 0 (fun m => (ul 0 () m).1) (fun m => vl ratR b y m))) = x
    lib_ring
  | v + 1, n, h, G, hG => by
    have e : (v + b) + 1 = n := by
      rw [← h]
      lib_nat
    subst e
    refine (I_pr ratR w l (wn w (v + b)) (ln l (v + b)) (fun x : Un ratR × Cf ratR (v + b) => G (fun m => vl ratR (v + b + 1) x m))).trans (Eq.trans ?_ (I_pr ratR w l (wn w v) (ln l v)
      (fun t : Un ratR × Cf ratR v => I ratR (wn w b) (ln l b) (fun y => G (se (v + 1) (fun m => (ul (v + 1) t m).1) (fun m => vl ratR b y m))))).symm)
    refine I_cg ratR w l _ _ (fun u => ?_)
    have k := spl w l b v (v + b) rfl (fun f => G (cs u.1 f)) (fun f g hf => hG _ _ (fun m => by
      cases m with
      | zero => rfl
      | succ m => exact hf m))
    refine (I_cg ratR _ _ _ _ (fun x => hG _ _ (fun m => ?_))).trans (k.trans (I_cg ratR _ _ _ _ (fun t => I_cg ratR _ _ _ _ (fun y => hG _ _ (fun m => ?_)))))
    · cases m with
      | zero => rfl
      | succ m => rfl
    · cases m with
      | zero => rfl
      | succ m => rfl

/-! ## the action and the partition function -/

/-- **the action in the form of ym/GridCfg** -/
theorem act_l (i j : Nat) (u : St → Nat → H4 Q) (lm : Q) (σ : St → Nat × Nat → Q) (hσ : ∀ z p, σ z p = ratR.one) :
    Act (dm i j) σ (ratR.add lm lm) u = ratR.add (ratR.mul lm (ratR.add (nP i j) (nP i j))) (ratR.neg (ratR.mul lm (Ad i j (pull i j u)))) := by
  rw [act_s i j u _ σ hσ]
  have h : ratR.add (ratR.mul lm (Ad i j (pull i j u))) (ratR.add (ratR.mul lm (sm ratR (fun q => (CurlMove.plq ratR (pull i j u) q).w) (PL (nB i j) (lb i j) D6))) (ratR.mul lm (sm ratR (fun q => (CurlMove.plq ratR (pull i j u) q).w) (PL (nB i j) (lb i j) D6))))
      = ratR.mul lm (ratR.add (nP i j) (nP i j)) := sum1 lm (fun q => (CurlMove.plq ratR (pull i j u) q).w) (PL (nB i j) (lb i j) D6)
  rw [← h]
  generalize sm ratR (fun q => (CurlMove.plq ratR (pull i j u) q).w) (PL (nB i j) (lb i j) D6) = x
  generalize Ad i j (pull i j u) = y
  lib_ring

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (σ : St → Nat × Nat → Q) (hσ : ∀ z p, σ z p = ratR.one) (lm : Q)

include hσ in
/-- **the partition function is the mean over the links off the tree** -/
theorem pf (m : Nat) : ∃ D0, ∀ (D : Nat) (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D →
    (∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) → sm ratR w l = ratR.one →
    zn (dm i j) σ (ratR.add lm lm) m = I ratR (wn w S.b) (ln l S.b) (fw S (od m) lm (ratR.mul lm (ratR.add (nP i j) (nP i j)))) := by
  obtain ⟨D1, h1⟩ := vals S σ (ratR.add lm lm) m
  refine ⟨D1 + de 4 (od m + 1), fun D w l hD hx hq w1 => ?_⟩
  rw [h1 D w l (Nat.le_trans (Nat.le_add_right _ _) hD) hx,
    ← FixMean.full S w l D hq (od m) lm (ratR.mul lm (ratR.add (nP i j) (nP i j))) (Nat.le_trans (Nat.le_add_left _ _) hD) w1]
  refine (spl w l S.b T.v (T.v + S.b) rfl (fun f => ex (od m) (Act (dm i j) σ (ratR.add lm lm) (fun z μ => f (nb S (z, μ))))) (fun f g h =>
    congrArg (ex (od m)) (act_ext _ _ _ _ _ (fun z μ _ _ => h _)))).trans ?_
  refine I_cg ratR _ _ _ _ (fun t => I_cg ratR _ _ _ _ (fun y => congrArg (ex (od m)) ?_))
  rw [act_l i j _ lm σ hσ]
  refine congrArg (fun a => ratR.add _ (ratR.neg (ratR.mul lm a))) (ad_cg i j _ _ (fun d z hd => ?_))
  show se T.v (fun m => (ul T.v t m).1) (fun m => vl ratR S.b y m) (S.σ ((1 + T.v) * d + T.κ' (sp i j (st i j z)))) = d4 _ d
  rw [sp_st, d4_l _ d hd]
  rfl
end

end LinkNum
#print axioms LinkNum.sp_st
#print axioms LinkNum.st_sp
#print axioms LinkNum.nj_two
#print axioms LinkNum.count
#print axioms LinkNum.vals
#print axioms LinkNum.spl
#print axioms LinkNum.act_l
#print axioms LinkNum.pf
