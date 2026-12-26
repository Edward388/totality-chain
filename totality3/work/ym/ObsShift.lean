/-
  ym/ObsShift — T45, CL3, local observables, step 10: translation invariance.
    qo_sh      the insertion of a product of plaquettes in the periodic box does not change under the shift by one site in any direction
    ts i w     the product w with every plaquette moved by one site in the direction i, a list which does not refer to a box
    tl_ts      in a box with sides larger than m + 1 the shift of the box and ts agree on products in the cube with coordinates at most m
    mo_ts      **the mean of ts i w is the mean of w**, at every order of truncation, in every such box
    mo_tk      the same for the shift by k sites
  With ym/ObsVal the infinite volume value of every product of plaquettes is invariant under translations.  Every coupling, no hypothesis
  on the box.  Lean 4 core only, no axioms.
-/
import ym.ObsVal

namespace ObsShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer Recode BoxKer StepAct LimLe GSeq
open TwistGap UnitAct
open TwistBox (St pls sg inc)
open GBox
open PlaqMean (Fl cS re4_cg act_sh pt_sh)
open BoxDbl (b2)
open ClosedStep (F0)
open ObsSwap (Oz OkS OkM oks_tl vP qo qi_val)
open ObsVal (mo)

/-- the shift in the box -/
def tl (s : St) (i : Nat) : Oz → Oz
  | [] => []
  | e :: w => (nx s e.1 i, e.2) :: tl s i w

theorem tl_ok (s : St) (i : Nat) : ∀ w : Oz, OkS s w → OkS s (tl s i w)
  | [], _ => fun _ h => nomatch h
  | e :: w, hw => fun a ha => by
    cases ha with
    | head => exact ⟨nx_in s e.1 (hw e (List.Mem.head _)).1 i, (hw e (List.Mem.head _)).2⟩
    | tail _ h => exact tl_ok s i w (oks_tl s e w hw) a h

theorem vp_sh (s : St) (σ : St → Nat × Nat → Q) (hσ : Fl s σ) (u u' : St → Nat → H4 Q) (i : Nat) (hi : i < 4) (h : ∀ y μ, InS s y → μ < 4 → u' y μ = u (nx s y i) μ) :
    ∀ w : Oz, OkS s w → vP s σ u' w = vP s σ u (tl s i w)
  | [], _ => rfl
  | e :: w, hw => by
    have h1 := hw e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have a : pt s σ ratR.one u' e.1 e.2 = pt s σ ratR.one u (nx s e.1 i) e.2 := by
      refine Eq.trans ?_ (pt_sh s σ hσ ratR.one u e.1 e.2 h1.2 i hi)
      exact congrArg (ratR.mul (ratR.mul ratR.one (σ e.1 e.2))) (re4_cg (h e.1 e.2.1 h1.1 b.1) (h _ e.2.2 (nx_in s e.1 h1.1 e.2.1) b.2) (h _ e.2.1 (nx_in s e.1 h1.1 e.2.2) b.1) (h e.1 e.2.2 h1.1 b.2))
    show ratR.mul _ (vP s σ u' w) = ratR.mul _ (vP s σ u (tl s i w))
    rw [a, vp_sh s σ hσ u u' i hi h w (oks_tl s e w hw)]

/-- **the shift of the box** -/
theorem qo_sh (s : St) (σ : St → Nat × Nat → Q) (hσ : Fl s σ) (β : Q) (w : Oz) (hw : OkS s w) (i : Nat) (hi : i < 4) (m : Nat) : qo s σ β (tl s i w) m = qo s σ β w m := by
  refine int_recode (C4 s) (cS s i) _ _ (fun c c' hc hc' uc uc' h => ?_)
  rw [qi_val s σ β m _ (tl_ok s i w hw) c hc uc, qi_val s σ β m w hw c' hc' uc']
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix s (nx s y i) μ) := fun y μ hy hμ =>
    lq_eq c c' _ _ (by
      rw [hc]
      exact ix_lt s _ _ (nx_in s y hy i) hμ) (by
      rw [hc']
      exact ix_lt s _ _ hy hμ) (h (y, μ) ⟨hy, hμ⟩).symm
  have a1 : Act s σ β (fun z μ => lq c' (ix s z μ)) = Act s σ β (fun z μ => lq c (ix s z μ)) :=
    (act_ext s σ β _ (fun y μ => lq c (ix s (nx s y i) μ)) e).trans (act_sh s σ hσ β (fun z μ => lq c (ix s z μ)) i hi)
  rw [a1, vp_sh s σ hσ (fun z μ => lq c (ix s z μ)) (fun z μ => lq c' (ix s z μ)) i hi e w hw]

/-! ## without the box -/

/-- one site further in the direction i -/
def us (z : St) : Nat → St
  | 0 => (z.1 + 1, z.2.1, z.2.2.1, z.2.2.2)
  | 1 => (z.1, z.2.1 + 1, z.2.2.1, z.2.2.2)
  | 2 => (z.1, z.2.1, z.2.2.1 + 1, z.2.2.2)
  | _ + 3 => (z.1, z.2.1, z.2.2.1, z.2.2.2 + 1)

/-- the shifted product -/
def ts (i : Nat) : Oz → Oz
  | [] => []
  | e :: w => (us e.1 i, e.2) :: ts i w

/-- all sides are larger than m + 1 -/
abbrev Big (m : Nat) (s : St) : Prop := ObsCube.Sm (m + 1) s

theorem nx_us (m : Nat) (s z : St) (hs : Big m s) (hz : InS (m + 1, m + 1, m + 1, m + 1) z) : ∀ i, nx s z i = us z i
  | 0 => congrArg (fun a => (a, z.2)) (BoxFlux.inc_low _ _ (Nat.lt_of_le_of_lt hz.1 hs.1))
  | 1 => congrArg (fun a => (z.1, a, z.2.2)) (BoxFlux.inc_low _ _ (Nat.lt_of_le_of_lt hz.2.1 hs.2.1))
  | 2 => congrArg (fun a => (z.1, z.2.1, a, z.2.2.2)) (BoxFlux.inc_low _ _ (Nat.lt_of_le_of_lt hz.2.2.1 hs.2.2.1))
  | _ + 3 => congrArg (fun a => (z.1, z.2.1, z.2.2.1, a)) (BoxFlux.inc_low _ _ (Nat.lt_of_le_of_lt hz.2.2.2 hs.2.2.2))

theorem tl_ts (m : Nat) (s : St) (hs : Big m s) (i : Nat) : ∀ w : Oz, OkM m w → tl s i w = ts i w
  | [], _ => rfl
  | e :: w, hw => by
    show (nx s e.1 i, e.2) :: tl s i w = (us e.1 i, e.2) :: ts i w
    rw [nx_us m s e.1 hs (hw e (List.Mem.head _)).1 i, tl_ts m s hs i w (oks_tl _ e w hw)]

theorem us_ok (m : Nat) (z : St) (h : InS (m + 1, m + 1, m + 1, m + 1) z) : ∀ i, InS (m + 1 + 1, m + 1 + 1, m + 1 + 1, m + 1 + 1) (us z i)
  | 0 => ⟨Nat.succ_lt_succ h.1, Nat.lt_succ_of_lt h.2.1, Nat.lt_succ_of_lt h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
  | 1 => ⟨Nat.lt_succ_of_lt h.1, Nat.succ_lt_succ h.2.1, Nat.lt_succ_of_lt h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
  | 2 => ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1, Nat.succ_lt_succ h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
  | _ + 3 => ⟨Nat.lt_succ_of_lt h.1, Nat.lt_succ_of_lt h.2.1, Nat.lt_succ_of_lt h.2.2.1, Nat.succ_lt_succ h.2.2.2⟩

theorem ts_ok (m i : Nat) : ∀ w : Oz, OkM m w → OkM (m + 1) (ts i w)
  | [], _ => fun _ h => nomatch h
  | e :: w, hw => fun a ha => by
    cases ha with
    | head => exact ⟨us_ok m e.1 (hw e (List.Mem.head _)).1 i, (hw e (List.Mem.head _)).2⟩
    | tail _ h => exact ts_ok m i w (oks_tl _ e w hw) a h

theorem big_ok (m : Nat) (s : St) (hs : Big m s) (w : Oz) (hw : OkM m w) : OkS s w :=
  ObsCube.sm_ok m s ⟨Nat.lt_of_succ_lt hs.1, Nat.lt_of_succ_lt hs.2.1, Nat.lt_of_succ_lt hs.2.2.1, Nat.lt_of_succ_lt hs.2.2.2⟩ w hw

/-- **the mean of the shifted product** -/
theorem mo_ts (g : Q) (m : Nat) (s : St) (hs : Big m s) (w : Oz) (hw : OkM m w) (i : Nat) (hi : i < 4) (q : Nat) : mo g s (ts i w) q = mo g s w q := by
  have a := qo_sh s (sg F0) (fun _ _ _ => rfl) (b2 g) w (big_ok m s hs w hw) i hi q
  rw [tl_ts m s hs i w hw] at a
  show ratR.mul (qo s (sg F0) (b2 g) (ts i w) q) _ = ratR.mul (qo s (sg F0) (b2 g) w q) _
  rw [a]

/-- k sites further -/
def tk (i : Nat) : Nat → Oz → Oz
  | 0, w => w
  | k + 1, w => ts i (tk i k w)

theorem tk_ok (m i : Nat) (w : Oz) (hw : OkM m w) : ∀ k, OkM (m + k) (tk i k w)
  | 0 => hw
  | k + 1 => ts_ok (m + k) i _ (tk_ok m i w hw k)

/-- **the shift by k sites**, in boxes with sides larger than m + k -/
theorem mo_tk (g : Q) (m : Nat) (s : St) (w : Oz) (hw : OkM m w) (i : Nat) (hi : i < 4) (q : Nat) : ∀ k, ObsCube.Sm (m + k) s → mo g s (tk i k w) q = mo g s w q
  | 0, _ => rfl
  | k + 1, hs => by
    have hs' : ObsCube.Sm (m + k) s := ⟨Nat.lt_of_succ_lt hs.1, Nat.lt_of_succ_lt hs.2.1, Nat.lt_of_succ_lt hs.2.2.1, Nat.lt_of_succ_lt hs.2.2.2⟩
    exact (mo_ts g (m + k) s hs (tk i k w) (tk_ok m i w hw k) i hi q).trans (mo_tk g m s w hw i hi q k hs')

end ObsShift

#print axioms ObsShift.qo_sh
#print axioms ObsShift.tl_ts
#print axioms ObsShift.mo_ts
#print axioms ObsShift.mo_tk
