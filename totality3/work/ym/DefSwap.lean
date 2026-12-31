/-
  ym/DefSwap — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14f): products of defects of plaquettes under the exchange of two directions.
    qd                the insertion in the box of the product of the defects 1 − w of a list of plaquettes, repetitions allowed
    vd_nn             the product is ≥ 0 when the signs are at most 1 in absolute value
    qd01, qd12, qd23  **the insertion of a list is the insertion of the exchanged list in the exchanged box**
    qd_sg             the insertion depends on the signs in the box only
  ym/ObsSwap has the same for products of the plaquettes w.  With these the chessboard inequalities in time (ym/ChessPlaq, ym/ChessTime) can be read in each of the four directions,
  once their traces are written as insertions in the box; this is not done here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ObsSwap
import ym.TrBox

namespace DefSwap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer Recode BoxKer StepAct LimLe GSeq
open TwistGap UnitAct TrFlux
open TwistBox (St pls sg YL)
open GBox
open ExpRat (cfQ)
open SU2Char (cN)
open PlaqMean (re4_cg lk em ec)
open BoxDbl (b2)
open FluxSwap (s0)
open ClosedStep (F0 sd)
open InsSwap (act_sg)
open ObsSwap (Oz OkS oks_tl xl ok01 ok12 ok23)
open RadMom (ab)

/-- the defect -/
def df1 (w : Q) : Q := ratR.add ratR.one (ratR.neg w)

/-- the value of the product -/
def vD (s : St) (σ : St → Nat × Nat → Q) (u : St → Nat → H4 Q) : Oz → Q
  | [] => ratR.one
  | e :: l => ratR.mul (df1 (pt s σ ratR.one u e.1 e.2)) (vD s σ u l)

/-- the product as a polynomial -/
def pD (s : St) (σ : St → Nat × Nat → Q) : Oz → MP
  | [] => mpC ratR.one
  | e :: l => mpMul (mpAdd (mpC ratR.one) (mpScale (ratR.neg ratR.one) [] (YL 2 ratR.one [lk s σ e.1 e.2]))) (pD s σ l)

theorem pd_val (s : St) (σ : St → Nat × Nat → Q) (c : Cf) (hc : c.length = nG s) (uc : UC c) : ∀ l : Oz, OkS s l → evC SU2.N (pD s σ l) c = vD s σ (fun z μ => lq c (ix s z μ)) l
  | [], _ => ec _ _
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have v : evC SU2.N (YL 2 ratR.one [lk s σ e.1 e.2]) c = ss (tm ratR.one (lq c)) [lk s σ e.1 e.2] := yl_val ratR.one c uc _ (fun a ha => by
      rw [hc]
      cases ha with
      | head => exact ⟨ix_lt s _ _ h1.1 b.1, ix_lt s _ _ (nx_in s _ h1.1 _) b.2, ix_lt s _ _ (nx_in s _ h1.1 _) b.1, ix_lt s _ _ h1.1 b.2⟩
      | tail _ h' => exact nomatch h')
    have d : evC SU2.N (mpAdd (mpC ratR.one) (mpScale (ratR.neg ratR.one) [] (YL 2 ratR.one [lk s σ e.1 e.2]))) c = df1 (pt s σ ratR.one (fun z μ => lq c (ix s z μ)) e.1 e.2) := by
      rw [HaarGenE.evC_add SU2, HaarGenE.evC_scale0 SU2, ec, v, ss_one]
      show ratR.add ratR.one (ratR.mul (ratR.neg ratR.one) (pt s σ ratR.one (fun z μ => lq c (ix s z μ)) e.1 e.2)) = df1 (pt s σ ratR.one (fun z μ => lq c (ix s z μ)) e.1 e.2)
      unfold df1
      generalize pt s σ ratR.one (fun z μ => lq c (ix s z μ)) e.1 e.2 = w
      lib_ring
    show evC SU2.N (mpMul _ (pD s σ l)) c = ratR.mul _ _
    rw [em, d, pd_val s σ c hc uc l (oks_tl s e l hl)]

/-- **the product is not negative** -/
theorem vd_nn (s : St) (σ : St → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) :
    ∀ l : Oz, ratO.le ratR.zero (vD s σ u l)
  | [] => one_nn
  | e :: l => ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (ObsBox.ab1 (σ e.1 e.2) _ (hσ _ _) (TrBox.re4_ab _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))).1) (vd_nn s σ hσ u hu l)

/-- the integrand -/
def dI (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) (l : Oz) : MP :=
  mpMul (mpC (ratR.mul (cfQ (od m)) (cN ratR (od m)))) (mpMul (pD s σ l) (Eh (YL 2 β (Lg s σ)) (2 * m + 1)))

/-- **the insertion of the product of the defects** -/
def qd (s : St) (σ : St → Nat × Nat → Q) (β : Q) (l : Oz) : Sq := fun m => integN SU2 haarSU2 (nG s) (dI s σ β m l)

theorem qd_val (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) (l : Oz) (hl : OkS s l) (c : Cf) (hc : c.length = nG s) (uc : UC c) :
    evC SU2.N (dI s σ β m l) c = ratR.mul (ratR.mul (cfQ (od m)) (cN ratR (od m)))
      (ratR.mul (vD s σ (fun z μ => lq c (ix s z μ)) l) (PolyJensen.E ratR (Act s σ β (fun z μ => lq c (ix s z μ))) (2 * m + 1))) := by
  unfold dI
  rw [em, em, ec, zg_val s σ β _ c hc uc, pd_val s σ c hc uc l hl]

/-! ## the exchange 01 -/

theorem dx01 (s : St) (σ : St → Nat × Nat → Q) (u u' : St → Nat → H4 Q) (h : ∀ y μ, InS s y → μ < 4 → u' y μ = u (w01 y) (s01 μ)) : ∀ l : Oz, OkS s l →
    vD s (g01 σ) u' l = vD (w01 s) σ u (xl w01 s01 l)
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have a : pt s (g01 σ) ratR.one u' e.1 e.2 = pt (w01 s) σ ratR.one u (w01 e.1) (so (s01 e.2.1) (s01 e.2.2)) :=
      Eq.trans (congrArg (ratR.mul (ratR.mul ratR.one (g01 σ e.1 e.2))) (re4_cg (h e.1 e.2.1 h1.1 b.1) (h _ e.2.2 (nx_in s e.1 h1.1 e.2.1) b.2) (h _ e.2.1 (nx_in s e.1 h1.1 e.2.2) b.1) (h e.1 e.2.2 h1.1 b.2)))
        (pt01 s σ ratR.one u e.1 e.2 b.1 b.2)
    show ratR.mul (df1 _) (vD s (g01 σ) u' l) = ratR.mul (df1 _) (vD (w01 s) σ u (xl w01 s01 l))
    rw [a, dx01 s σ u u' h l (oks_tl s e l hl)]

/-- **the insertion in the exchanged box** -/
theorem qd01 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (l : Oz) (hl : OkS s l) (m : Nat) : qd s (g01 σ) β l m = qd (w01 s) σ β (xl w01 s01 l) m := by
  unfold qd
  rw [n01 s]
  refine (int_recode (C4 s) (c01 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix (w01 s) (w01 y) (s01 μ)) := fun y μ hy hμ => by
    refine lq_eq c c' _ _ ?_ ?_ (h (y, μ) ⟨hy, hμ⟩).symm
    · rw [hc]
      exact (c01 s).lt (y, μ) ⟨hy, hμ⟩
    · rw [hc']
      exact (C4 s).lt (y, μ) ⟨hy, hμ⟩
  have a1 : Act s (g01 σ) β (fun z μ => lq c' (ix s z μ)) = Act (w01 s) σ β (fun z μ => lq c (ix (w01 s) z μ)) :=
    (act_ext s (g01 σ) β _ (fun y μ => lq c (ix (w01 s) (w01 y) (s01 μ))) e).trans (act01 s σ β (fun z μ => lq c (ix (w01 s) z μ)))
  have a2 := dx01 s σ (fun z μ => lq c (ix (w01 s) z μ)) (fun z μ => lq c' (ix s z μ)) e l hl
  rw [qd_val (w01 s) σ β m _ (ok01 s l hl) c (hc.trans (n01 s).symm) uc, qd_val s (g01 σ) β m l hl c' hc' uc', a1, a2]

/-! ## the exchange 12 -/

theorem dx12 (s : St) (σ : St → Nat × Nat → Q) (u u' : St → Nat → H4 Q) (h : ∀ y μ, InS s y → μ < 4 → u' y μ = u (w12 y) (s12 μ)) : ∀ l : Oz, OkS s l →
    vD s (g12 σ) u' l = vD (w12 s) σ u (xl w12 s12 l)
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have a : pt s (g12 σ) ratR.one u' e.1 e.2 = pt (w12 s) σ ratR.one u (w12 e.1) (so (s12 e.2.1) (s12 e.2.2)) :=
      Eq.trans (congrArg (ratR.mul (ratR.mul ratR.one (g12 σ e.1 e.2))) (re4_cg (h e.1 e.2.1 h1.1 b.1) (h _ e.2.2 (nx_in s e.1 h1.1 e.2.1) b.2) (h _ e.2.1 (nx_in s e.1 h1.1 e.2.2) b.1) (h e.1 e.2.2 h1.1 b.2)))
        (pt12 s σ ratR.one u e.1 e.2 b.1 b.2)
    show ratR.mul (df1 _) (vD s (g12 σ) u' l) = ratR.mul (df1 _) (vD (w12 s) σ u (xl w12 s12 l))
    rw [a, dx12 s σ u u' h l (oks_tl s e l hl)]

/-- **the insertion in the exchanged box** -/
theorem qd12 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (l : Oz) (hl : OkS s l) (m : Nat) : qd s (g12 σ) β l m = qd (w12 s) σ β (xl w12 s12 l) m := by
  unfold qd
  rw [n12 s]
  refine (int_recode (C4 s) (c12 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix (w12 s) (w12 y) (s12 μ)) := fun y μ hy hμ => by
    refine lq_eq c c' _ _ ?_ ?_ (h (y, μ) ⟨hy, hμ⟩).symm
    · rw [hc]
      exact (c12 s).lt (y, μ) ⟨hy, hμ⟩
    · rw [hc']
      exact (C4 s).lt (y, μ) ⟨hy, hμ⟩
  have a1 : Act s (g12 σ) β (fun z μ => lq c' (ix s z μ)) = Act (w12 s) σ β (fun z μ => lq c (ix (w12 s) z μ)) :=
    (act_ext s (g12 σ) β _ (fun y μ => lq c (ix (w12 s) (w12 y) (s12 μ))) e).trans (act12 s σ β (fun z μ => lq c (ix (w12 s) z μ)))
  have a2 := dx12 s σ (fun z μ => lq c (ix (w12 s) z μ)) (fun z μ => lq c' (ix s z μ)) e l hl
  rw [qd_val (w12 s) σ β m _ (ok12 s l hl) c (hc.trans (n12 s).symm) uc, qd_val s (g12 σ) β m l hl c' hc' uc', a1, a2]

/-! ## the exchange 23 -/

theorem dx23 (s : St) (σ : St → Nat × Nat → Q) (u u' : St → Nat → H4 Q) (h : ∀ y μ, InS s y → μ < 4 → u' y μ = u (w23 y) (s23 μ)) : ∀ l : Oz, OkS s l →
    vD s (g23 σ) u' l = vD (w23 s) σ u (xl w23 s23 l)
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have a : pt s (g23 σ) ratR.one u' e.1 e.2 = pt (w23 s) σ ratR.one u (w23 e.1) (so (s23 e.2.1) (s23 e.2.2)) :=
      Eq.trans (congrArg (ratR.mul (ratR.mul ratR.one (g23 σ e.1 e.2))) (re4_cg (h e.1 e.2.1 h1.1 b.1) (h _ e.2.2 (nx_in s e.1 h1.1 e.2.1) b.2) (h _ e.2.1 (nx_in s e.1 h1.1 e.2.2) b.1) (h e.1 e.2.2 h1.1 b.2)))
        (pt23 s σ ratR.one u e.1 e.2 b.1 b.2)
    show ratR.mul (df1 _) (vD s (g23 σ) u' l) = ratR.mul (df1 _) (vD (w23 s) σ u (xl w23 s23 l))
    rw [a, dx23 s σ u u' h l (oks_tl s e l hl)]

/-- **the insertion in the exchanged box** -/
theorem qd23 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (l : Oz) (hl : OkS s l) (m : Nat) : qd s (g23 σ) β l m = qd (w23 s) σ β (xl w23 s23 l) m := by
  unfold qd
  rw [n23 s]
  refine (int_recode (C4 s) (c23 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix (w23 s) (w23 y) (s23 μ)) := fun y μ hy hμ => by
    refine lq_eq c c' _ _ ?_ ?_ (h (y, μ) ⟨hy, hμ⟩).symm
    · rw [hc]
      exact (c23 s).lt (y, μ) ⟨hy, hμ⟩
    · rw [hc']
      exact (C4 s).lt (y, μ) ⟨hy, hμ⟩
  have a1 : Act s (g23 σ) β (fun z μ => lq c' (ix s z μ)) = Act (w23 s) σ β (fun z μ => lq c (ix (w23 s) z μ)) :=
    (act_ext s (g23 σ) β _ (fun y μ => lq c (ix (w23 s) (w23 y) (s23 μ))) e).trans (act23 s σ β (fun z μ => lq c (ix (w23 s) z μ)))
  have a2 := dx23 s σ (fun z μ => lq c (ix (w23 s) z μ)) (fun z μ => lq c' (ix s z μ)) e l hl
  rw [qd_val (w23 s) σ β m _ (ok23 s l hl) c (hc.trans (n23 s).symm) uc, qd_val s (g23 σ) β m l hl c' hc' uc', a1, a2]

/-! ## the signs -/

theorem vd_sg (s : St) (σ τ : St → Nat × Nat → Q) (h : ∀ z, InS s z → ∀ p, p ∈ pls → σ z p = τ z p) (u : St → Nat → H4 Q) : ∀ l : Oz, OkS s l → vD s σ u l = vD s τ u l
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have a : pt s σ ratR.one u e.1 e.2 = pt s τ ratR.one u e.1 e.2 := congrArg (fun t => ratR.mul (ratR.mul ratR.one t) (pl s u e.1 e.2.1 e.2.2)) (h e.1 h1.1 e.2 h1.2)
    show ratR.mul (df1 _) (vD s σ u l) = ratR.mul (df1 _) (vD s τ u l)
    rw [a, vd_sg s σ τ h u l (oks_tl s e l hl)]

theorem qd_sg (s : St) (σ τ : St → Nat × Nat → Q) (h : ∀ z, InS s z → ∀ p, p ∈ pls → σ z p = τ z p) (β : Q) (l : Oz) (hl : OkS s l) (m : Nat) :
    qd s σ β l m = qd s τ β l m := int_eq _ _ _ (fun c hc uc => by
  rw [qd_val s σ β m l hl c hc uc, qd_val s τ β m l hl c hc uc, act_sg s σ τ h, vd_sg s σ τ h _ l hl])

end DefSwap
#print axioms DefSwap.pd_val
#print axioms DefSwap.vd_nn
#print axioms DefSwap.qd_val
#print axioms DefSwap.dx01
#print axioms DefSwap.qd01
#print axioms DefSwap.dx12
#print axioms DefSwap.qd12
#print axioms DefSwap.dx23
#print axioms DefSwap.qd23
#print axioms DefSwap.vd_sg
#print axioms DefSwap.qd_sg
