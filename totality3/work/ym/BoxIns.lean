/-
  ym/BoxIns — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14g): traces with a factor in every step of time are insertions in the box.
    Fac      polynomials F j in the links of the steps j = 0, ..., n and O in the links of the box with the same product of values, of absolute value at most 1
    Kn       the product of the kernels of all the steps
    box_cl   **the normalised trace of the product of the kernels with the factors F j and the integral of O in the box have the same limit**
    wh, fac  products of halves h (1 − w) of defects of plaquettes at any times are of this kind, h + h = 1
    k_d      their box integral is h^(length) times the insertion qd of ym/DefSwap
  ym/ObsBox has this for the plaquettes w when some steps are free of factors; here every step may carry factors, as needed for the filled products of ym/ChessPlaq and ym/ChessTime.
  The chessboard inequality in the other directions is not carried out here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.DefSwap

namespace BoxIns

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer SliceTwist LatKer Recode BoxKer StepAct Unroll TimeLay TrunProd TrBox TrFlux LimLe GSeq BoxIter
open TwistGap UnitAct IntStar
open TwistBox (St inc inc_lt rg rg_lt pls YL)
open RadMom (ab ab_add)
open ExpProdE (prodR sumR expR)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open SU2Char (cN)
open GBox (nx InS nG ix C4 ccast Act pl pt act_ext lq_eq zg_val Lg)
open PlaqMean (lk re4_cg em ec)
open YMChain (Pos)
open BoxDbl (b2 Vm)
open StepIns (tw tw_val)
open TrIns (int_w cf_st pw_ab sum_ab p3 p6)
open TimeIns (tz tz_lt step_box p_mem pr_xt cat3 fe_no tr_rt)
open MultiIns (kg kg_dom Pc kq_ins)
open OpPow (Dom)
open ObsBox (wp wp_box pr_mul pr_one pr_tm ab1 beq_e ev_cond)
open ObsSwap (Oz OkS oks_tl pl_of)
open DefSwap (df1 vD qd dI qd_val)

/-! ## kernels of all the steps -/

/-- the product of the kernels K n, ..., K 0 -/
def Kn (S : Nat) (K : Nat → MP) : Nat → MP
  | 0 => K 0
  | n + 1 => cmp S (K (n + 1)) (Kn S K n)

theorem kq_ve (M S : Nat) (F K : Nat → MP) (h : ∀ k, VE S (iL M (F k)) (K k)) : ∀ n, VE S (kq M S F n) (Kn S K n)
  | 0 => h 0
  | n + 1 => cmp_ext S _ _ _ _ (h (n + 1)) (kq_ve M S F K h n)

section
variable (L : Tr) (n : Nat)

/-- **the factors of the steps and of the box** -/
structure Fac (F : Nat → MP) (O : MP) (vj : (St → Nat → H4 Q) → Nat → Q) (vo : (St → Nat → H4 Q) → Q) : Prop where
  step : ∀ (c : Cf) (hc : c.length = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3)) (k j : Nat) (e : k + j = n) (t x y : Cf)
    (ht : t.length = (L.1 * L.2.1 * L.2.2)) (hx : x.length = (L.1 * L.2.1 * L.2.2 * 3)) (hy : y.length = (L.1 * L.2.1 * L.2.2 * 3)) (ut : UC t) (ux : UC x) (uy : UC y)
    (gt1 : ∀ i, i < (L.1 * L.2.1 * L.2.2) → gt t i = gt c (j * (L.1 * L.2.1 * L.2.2) + i))
    (gt2 : ∀ i, i < (L.1 * L.2.1 * L.2.2 * 3) → gt x i = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + k * (L.1 * L.2.1 * L.2.2 * 3) + i))
    (gt3 : ∀ e, inc (n + 1) j + e = n → ∀ i, i < (L.1 * L.2.1 * L.2.2 * 3) → gt y i = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + e * (L.1 * L.2.1 * L.2.2 * 3) + i)), evC SU2.N (F j) (cat [t, x, y]) = vj (uc4 L n c) j
  prod : ∀ u, pr (fun k => vj u (n - k)) (n + 1) = vo u
  bd : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ab ratR ratO (vo u) ratR.one
  ext : ∀ u u' : St → Nat → H4 Q, (∀ z μ, InS (bx L n) z → μ < 4 → u z μ = u' z μ) → vo u = vo u'
  box : ∀ c : Cf, c.length = nG (bx L n) → UC c → evC SU2.N O c = vo (fun z μ => lq c (ix (bx L n) z μ))

variable (N : Nat) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the steps with the factors -/
def FI (F : Nat → MP) (k : Nat) : MP := mpMul (F (n - k)) (FB L n N g σ (fun _ => no) k)

theorem rt_ins (F : Nat → MP) (O : MP) (vj : (St → Nat → H4 Q) → Nat → Q) (vo : (St → Nat → H4 Q) → Q) (hF : Fac L n F O vj vo)
    (c : Cf) (hc : c.length = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3)) (uc : UC c) :
    evC SU2.N (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FI L n N g σ F) n) c = ratR.mul (vo (uc4 L n c)) (pr (fun k => PolyJensen.E ratR (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) N) (n + 1)) := by
  rw [← hF.prod (uc4 L n c), ← pr_mul]
  refine lay_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) _ n c hc uc _ (fun k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 => ?_)
  have v := (step_box L n N g σ c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3).1
  show evC SU2.N (mpMul (F (n - k)) (FB L n N g σ (fun _ => no) k)) _ = ratR.mul (vj (uc4 L n c) (n - k)) _
  rw [em, v, sub_of n k j e, hF.step c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3]
end

section
variable (L : Tr) (n : Nat) (g : Q) (σ : Tr → Nat × Nat → Q) (F : Nat → MP) (O : MP)

/-- the kernel of the step of the time j -/
def Kf (q j : Nat) : MP := kg (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) (F j)

theorem tr_ins (q : Nat) : tr (L.1 * L.2.1 * L.2.2 * 3) (kq (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FI L n (od q) g σ F) n) = tr (Sl L) (Kn (Sl L) (fun k => Kf L g σ F q (n - k)) n) :=
  tr_ext _ _ _ (kq_ve _ _ _ _ (fun k => by
    intro x y hx hy ux uy
    refine iL_ext _ _ _ _ _ (fun t ht ut => ?_)
    have f := fe_no L g σ (od q) t x y ht hx hy ut ux uy
    have cc : t ++ cat [x, y] = cat [t, x, y] := rfl
    rw [cc]
    show evC SU2.N (mpMul (F (n - k)) (Fe (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) no)) (cat [t, x, y]) = evC SU2.N (mpMul (F (n - k)) (Fk (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L))) (cat [t, x, y])
    rw [em, em, f, cat3]) n)

/-- the normalised trace -/
def nt : Sq := fun q => ratR.mul (pr (fun _ => cfQ (od q)) (n + 1)) (tr (Sl L) (Kn (Sl L) (fun k => Kf L g σ F q (n - k)) n))

/-- the integrand in the box -/
def bI (q : Nat) : MP :=
  mpMul (mpC (ratR.mul (cfQ (od q)) (cN ratR (od q)))) (mpMul O (Eh (YL 2 (b2 g) (Lg (bx L n) (sg4 L σ (fun _ => no)))) (2 * q + 1)))

/-- the integral in the box -/
def bq : Sq := fun q => integN SU2 haarSU2 (nG (bx L n)) (bI L n g σ O q)

variable (vj : (St → Nat → H4 Q) → Nat → Q) (vo : (St → Nat → H4 Q) → Q) (hF : Fac L n F O vj vo) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

set_option maxHeartbeats 2000000 in
include hg hσ hF in
/-- **the trace and the box have the same limit** -/
theorem box_cl : Eq2 (nt L n g σ F) (bq L n g σ O) := fun δ hδ => by
  have s0 : ∀ q, integN SU2 haarSU2 (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3))
      (mpMul (mpC (pr (fun _ => cfQ (od q)) (n + 1))) (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FI L n (od q) g σ F) n)) = nt L n g σ F q := fun q => by
    refine (HaarGenE.integN_smul SU2 haarSU2 _ _ _).trans (congrArg (ratR.mul (pr (fun _ => cfQ (od q)) (n + 1))) ?_)
    rw [← tr_rt]
    exact tr_ins L n g σ F q
  obtain ⟨e, he, e2⟩ := half δ hδ
  have b0 := by_nn L g hg σ hσ
  have X0 : ratO.le ratR.zero (sumR ratR (fun _ => bY L g) (n + 1)) := ExpProdTail.sumR_nn ratR ratO _ (fun _ => b0) (n + 1)
  obtain ⟨N0, h0⟩ := TruncErr.T_small (bY L g) e (to_nn _ b0) (to_nn e he.1) he.2 n
  obtain ⟨N1, h1⟩ := ExpSmall.tail_small (sumR ratR (fun _ => bY L g) (n + 1)) e (to_nn _ X0) (to_nn e he.1) he.2
  refine ⟨N0 + N1, fun i => ?_⟩
  have t0 : ratO.le (Er (od (N0 + N1 + i)) (n + 1) (fun _ => bY L g)) e := by
    have a := h0 (N0 + (N1 + N1) + (i + i) + 2)
    rw [show N0 + (N0 + (N1 + N1) + (i + i) + 2) = od (N0 + N1 + i) by
      show _ = 2 * (N0 + N1 + i) + 2
      lib_nat] at a
    exact a
  have t1 : ratO.le (ratR.mul (cfQ (od (N0 + N1 + i))) (pwR ratR (sumR ratR (fun _ => bY L g) (n + 1)) (od (N0 + N1 + i)))) e := by
    have a := (h1 (N1 + (N0 + N0) + (i + i) + 2)).2
    rw [show N1 + (N1 + (N0 + N0) + (i + i) + 2) = od (N0 + N1 + i) by
      show _ = 2 * (N0 + N1 + i) + 2
      lib_nat, ExpRat.et_eq] at a
    exact a
  generalize N0 + N1 + i = q at t0 t1 ⊢
  obtain ⟨H, hH, hv⟩ := recode_ex (ccast (nB L n) (C4 (bx L n))) (cT L n) (bI L n g σ O q)
  have rr := int_w (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3))
    (mpMul (mpC (pr (fun _ => cfQ (od q)) (n + 1))) (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FI L n (od q) g σ F) n)) H
    (fun c => vo (uc4 L n c))
    (fun c => prodR ratR cfQ (od q) (fun k => Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (n + 1))
    (fun c => expR ratR cfQ (2 * q + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c))) (ratR.add e e)
    (fun c _ uc => hF.bd (uc4 L n c) (fun z μ => lq_un c _ uc))
    (fun c _ uc => by
      have xb : ∀ k, ab ratR ratO (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (bY L g) := fun k => yj_ab L n g hg σ hσ _ _ (fun z μ => lq_un c _ uc) (n - k)
      have s := step_act L n g σ (fun _ => no) (uc4 L n c) (fun k => Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (fun k j e => by
        show Yj L n g σ (fun _ => no) (uc4 L n c) (n - k) = _
        rw [sub_of n k j e])
      have p1 := RadMom.ab_le ratR ratO _ _ _ (prod_close (od q) (n + 1) _ (fun _ => bY L g) xb) t0
      have p2 := RadMom.ab_le ratR ratO _ _ _ (ab_mul2 _ _ _ _ (ab_self _ (ExpRat.cfQ_nn (od q))) (pw_ab _ _ (sum_ab _ _ xb (n + 1)) (od q))) t1
      have w := ab_add ratR ratO _ _ _ _ p1 p2
      unfold Er at w
      rw [s] at w
      have l' : expR ratR cfQ (od q) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) =
        ratR.add (expR ratR cfQ (2 * q + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c))) (ratR.mul (cfQ (od q)) (pwR ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) (od q))) := rfl
      rw [l'] at w
      revert w
      generalize prodR ratR cfQ (od q) (fun k => Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (n + 1) = x1
      generalize expR ratR cfQ (2 * q + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) = x2
      generalize ratR.mul (cfQ (od q)) (pwR ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) (od q)) = x3
      intro w
      rw [show ratR.add x1 (ratR.neg x2) = ratR.add (ratR.add x1 (ratR.neg (ratR.add x2 x3))) x3 by lib_ring]
      exact w)
    (fun c hc uc => by
      rw [TrBox.ev_sc, rt_ins L n (od q) g σ F O vj vo hF c hc uc, ← pr_norm]
      generalize pr (fun _ => cfQ (od q)) (n + 1) = x1
      generalize vo (uc4 L n c) = x2
      generalize pr (fun k => PolyJensen.E ratR (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (od q)) (n + 1) = x3
      show ratR.mul x1 (ratR.mul x2 x3) = ratR.mul x2 (ratR.mul x1 x3)
      lib_ring)
    (fun c hc uc => by
      obtain ⟨c', hc', uc', hk, ev⟩ := hv c hc uc
      have hc2 := hc'.trans (nB L n).symm
      have u : ∀ y μ, InS (bx L n) y → μ < 4 → lq c' (ix (bx L n) y μ) = uc4 L n c y μ := fun y μ hy hμ => by
        refine lq_eq c c' _ _ ?_ ?_ (hk (y, μ) ⟨hy, hμ⟩).symm
        · rw [hc]
          exact (cT L n).lt (y, μ) ⟨hy, hμ⟩
        · rw [hc', ← nB L n]
          exact GBox.ix_lt _ y μ hy hμ
      have a1 : Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c' (ix (bx L n) z μ)) = Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c) := act_ext _ _ _ _ _ u
      have a2 := hF.ext (fun z μ => lq c' (ix (bx L n) z μ)) (uc4 L n c) u
      rw [ev]
      unfold bI
      rw [em, em, ec, zg_val (bx L n) _ (b2 g) _ c' hc2 uc', hF.box c' hc2 uc', a1, a2, ← e_norm,
        show ratR.mul (cfQ (od q)) (cN ratR (od q)) = cfQ (2 * q + 1) from cf_st (2 * q + 1)]
      generalize cfQ (2 * q + 1) = x1
      generalize vo (uc4 L n c) = x2
      generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) (2 * q + 1) = x3
      lib_ring)
  have s2 : integN SU2 haarSU2 (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3)) H = bq L n g σ O q := by
    unfold bq
    rw [nB L n]
    exact hH
  rw [s0, s2, e2] at rr
  exact rr

end

/-! ## defects -/

section
variable (L : Tr) (n : Nat) (σ : Tr → Nat × Nat → Q) (h : Q)

/-- h (1 − A) -/
def hd (A : MP) : MP := mpMul (mpC h) (mpAdd (mpC ratR.one) (mpScale (ratR.neg ratR.one) [] A))

theorem hd_val (A : MP) (c : Cf) : evC SU2.N (hd h A) c = ratR.mul h (df1 (evC SU2.N A c)) := by
  unfold hd df1
  rw [em, ec, HaarGenE.evC_add SU2, HaarGenE.evC_scale0 SU2, ec]
  generalize evC SU2.N A c = w
  lib_ring

/-- the factor of the time j -/
def wh : Oz → Nat → MP
  | [], _ => mpC ratR.one
  | e :: l, j => mpMul (cond (Nat.beq j e.1.2.2.2) (hd h (wp L σ (e.1.1, e.1.2.1, e.1.2.2.1) e.2)) (mpC ratR.one)) (wh l j)

/-- its value -/
def vh (u : St → Nat → H4 Q) : Oz → Nat → Q
  | [], _ => ratR.one
  | e :: l, j => ratR.mul (cond (Nat.beq j e.1.2.2.2) (ratR.mul h (df1 (pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u e.1 e.2))) ratR.one) (vh u l j)

/-- the product -/
def vH (u : St → Nat → H4 Q) : Oz → Q
  | [] => ratR.one
  | e :: l => ratR.mul (ratR.mul h (df1 (pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u e.1 e.2))) (vH u l)

/-- the product in the links of the box -/
def Oh : Oz → MP
  | [] => mpC ratR.one
  | e :: l => mpMul (hd h (YL 2 ratR.one [lk (bx L n) (sg4 L σ (fun _ => no)) e.1 e.2])) (Oh l)

theorem wh_box (c : Cf) (hc : c.length = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3)) (k j : Nat) (e : k + j = n) (t x y : Cf)
    (ht : t.length = (L.1 * L.2.1 * L.2.2)) (hx : x.length = (L.1 * L.2.1 * L.2.2 * 3)) (hy : y.length = (L.1 * L.2.1 * L.2.2 * 3)) (ut : UC t) (ux : UC x) (uy : UC y)
    (gt1 : ∀ i, i < (L.1 * L.2.1 * L.2.2) → gt t i = gt c (j * (L.1 * L.2.1 * L.2.2) + i))
    (gt2 : ∀ i, i < (L.1 * L.2.1 * L.2.2 * 3) → gt x i = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + k * (L.1 * L.2.1 * L.2.2 * 3) + i))
    (gt3 : ∀ e, inc (n + 1) j + e = n → ∀ i, i < (L.1 * L.2.1 * L.2.2 * 3) → gt y i = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + e * (L.1 * L.2.1 * L.2.2 * 3) + i)) :
    ∀ l : Oz, OkS (bx L n) l → evC SU2.N (wh L σ h l j) (cat [t, x, y]) = vh L n σ h (uc4 L n c) l j
  | [], _ => ec _ _
  | a :: l, hl => by
    have h1 := hl a (List.Mem.head _)
    show evC SU2.N (mpMul (cond (Nat.beq j a.1.2.2.2) (hd h (wp L σ (a.1.1, a.1.2.1, a.1.2.2.1) a.2)) (mpC ratR.one)) (wh L σ h l j)) _ = ratR.mul _ (vh L n σ h (uc4 L n c) l j)
    rw [em, wh_box c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 l (oks_tl _ a l hl)]
    refine congrArg (fun q => ratR.mul q (vh L n σ h (uc4 L n c) l j)) (ev_cond _ _ _ _ (fun hb => ?_))
    have w := wp_box L n σ c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 (a.1.1, a.1.2.1, a.1.2.2.1) ⟨h1.1.1, h1.1.2.1, h1.1.2.2.1⟩ a.2 (pl_of a.2 h1.2)
    rw [hd_val, w, beq_e _ _ hb]
    rfl

theorem pr_vh (u : St → Nat → H4 Q) : ∀ l : Oz, OkS (bx L n) l → pr (fun k => vh L n σ h u l (n - k)) (n + 1) = vH L n σ h u l
  | [], _ => pr_one _
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    refine (pr_mul (fun k => cond (Nat.beq (n - k) e.1.2.2.2) (ratR.mul h (df1 (pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u e.1 e.2))) ratR.one) (fun k => vh L n σ h u l (n - k)) (n + 1)).trans ?_
    rw [pr_tm _ n e.1.2.2.2 (Nat.le_of_lt_succ h1.1.2.2.2), pr_vh u l (oks_tl _ e l hl)]
    rfl

variable (h0 : ratO.le ratR.zero h) (h2 : ratR.add h h = ratR.one)

include h0 h2 in
theorem hd_ab (w : Q) (hw : ab ratR ratO w ratR.one) : ab ratR ratO (ratR.mul h (df1 w)) ratR.one := by
  have a := ab_mul2 _ _ _ _ (ab_self h h0) (ab_add ratR ratO _ _ _ _ (ab_self _ one_nn) (TrBox.ab_neg w _ hw))
  rw [show ratR.mul h (ratR.add ratR.one ratR.one) = ratR.add h h by lib_ring, h2] at a
  exact a

include h0 h2 in
theorem vH_ab (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) : ∀ l : Oz, ab ratR ratO (vH L n σ h u l) ratR.one
  | [] => ab_self _ one_nn
  | e :: l => by
    have q := ab_mul2 _ _ _ _ (hd_ab h h0 h2 _ (ab1 _ _ (BoxDbl.sg4_ab L σ hσ (fun _ => no) e.1 e.2)
      (re4_ab (u e.1 e.2.1) (u (nx (bx L n) e.1 e.2.1) e.2.2) (u (nx (bx L n) e.1 e.2.2) e.2.1) (u e.1 e.2.2) (hu _ _) (hu _ _) (hu _ _) (hu _ _)))) (vH_ab hσ u hu l)
    rw [show ratR.mul ratR.one ratR.one = ratR.one from ratR.one_mul _] at q
    exact q

theorem vH_ext (u u' : St → Nat → H4 Q) (hu : ∀ z μ, InS (bx L n) z → μ < 4 → u z μ = u' z μ) : ∀ l : Oz, OkS (bx L n) l → vH L n σ h u l = vH L n σ h u' l
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have a : pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u e.1 e.2 = pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u' e.1 e.2 :=
      congrArg (ratR.mul (ratR.mul ratR.one (sg4 L σ (fun _ => no) e.1 e.2)))
        (re4_cg (hu _ _ h1.1 b.1) (hu _ _ (GBox.nx_in _ _ h1.1 _) b.2) (hu _ _ (GBox.nx_in _ _ h1.1 _) b.1) (hu _ _ h1.1 b.2))
    show ratR.mul (ratR.mul h (df1 _)) (vH L n σ h u l) = ratR.mul (ratR.mul h (df1 _)) (vH L n σ h u' l)
    rw [a, vH_ext u u' hu l (oks_tl _ e l hl)]

theorem oh_val (c : Cf) (hc : c.length = nG (bx L n)) (uc : UC c) : ∀ l : Oz, OkS (bx L n) l → evC SU2.N (Oh L n σ h l) c = vH L n σ h (fun z μ => lq c (ix (bx L n) z μ)) l
  | [], _ => ec _ _
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have v : evC SU2.N (YL 2 ratR.one [lk (bx L n) (sg4 L σ (fun _ => no)) e.1 e.2]) c = ss (tm ratR.one (lq c)) [lk (bx L n) (sg4 L σ (fun _ => no)) e.1 e.2] :=
      yl_val ratR.one c uc _ (fun a ha => by
        rw [hc]
        cases ha with
        | head => exact ⟨GBox.ix_lt _ _ _ h1.1 b.1, GBox.ix_lt _ _ _ (GBox.nx_in _ _ h1.1 _) b.2, GBox.ix_lt _ _ _ (GBox.nx_in _ _ h1.1 _) b.1, GBox.ix_lt _ _ _ h1.1 b.2⟩
        | tail _ h' => exact nomatch h')
    show evC SU2.N (mpMul _ (Oh L n σ h l)) c = ratR.mul _ _
    rw [em, hd_val, v, GBox.ss_one, oh_val c hc uc l (oks_tl _ e l hl)]
    rfl

include h0 h2 in
/-- **halves of defects are factors** -/
theorem fac (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (l : Oz) (hl : OkS (bx L n) l) : Fac L n (wh L σ h l) (Oh L n σ h l) (fun u j => vh L n σ h u l j) (fun u => vH L n σ h u l) :=
  ⟨fun c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 => wh_box L n σ h c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 l hl,
   fun u => pr_vh L n σ h u l hl, fun u hu => vH_ab L n σ h h0 h2 hσ u hu l, fun u u' hu => vH_ext L n σ h u u' hu l hl, fun c hc uc => oh_val L n σ h c hc uc l hl⟩

/-- h to the length of the list -/
def hp : Oz → Q
  | [] => ratR.one
  | _ :: l => ratR.mul h (hp l)

theorem vH_vD (u : St → Nat → H4 Q) : ∀ l : Oz, vH L n σ h u l = ratR.mul (hp h l) (vD (bx L n) (sg4 L σ (fun _ => no)) u l)
  | [] => (ratR.one_mul _).symm
  | e :: l => by
    show ratR.mul (ratR.mul h (df1 _)) (vH L n σ h u l) = ratR.mul (ratR.mul h (hp h l)) (ratR.mul (df1 _) (vD (bx L n) (sg4 L σ (fun _ => no)) u l))
    rw [vH_vD u l]
    generalize df1 (pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u e.1 e.2) = a
    generalize vD (bx L n) (sg4 L σ (fun _ => no)) u l = b
    generalize hp h l = d
    lib_ring

/-- **the box integral is the insertion of ym/DefSwap** -/
theorem k_d (g : Q) (l : Oz) (hl : OkS (bx L n) l) (q : Nat) : bq L n g σ (Oh L n σ h l) q = ratR.mul (hp h l) (qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) l q) := by
  unfold bq qd
  refine Eq.trans (int_eq _ _ _ (fun c hc uc => ?_)) (HaarGenE.integN_smul SU2 haarSU2 _ (hp h l) _)
  rw [em, ec, qd_val (bx L n) _ (b2 g) q l hl c hc uc]
  unfold bI
  rw [em, em, ec, zg_val (bx L n) _ (b2 g) _ c hc uc, oh_val L n σ h c hc uc l hl, vH_vD]
  generalize ratR.mul (cfQ (od q)) (cN ratR (od q)) = a
  generalize hp h l = b
  generalize vD (bx L n) (sg4 L σ (fun _ => no)) (fun z μ => lq c (ix (bx L n) z μ)) l = d
  generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (2 * q + 1) = f
  lib_ring
end

end BoxIns
#print axioms BoxIns.kq_ve
#print axioms BoxIns.rt_ins
#print axioms BoxIns.tr_ins
#print axioms BoxIns.box_cl
#print axioms BoxIns.hd_val
#print axioms BoxIns.wh_box
#print axioms BoxIns.pr_vh
#print axioms BoxIns.hd_ab
#print axioms BoxIns.vH_ab
#print axioms BoxIns.vH_ext
#print axioms BoxIns.oh_val
#print axioms BoxIns.fac
#print axioms BoxIns.vH_vD
#print axioms BoxIns.k_d
