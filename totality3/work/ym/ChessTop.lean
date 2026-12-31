/-
  ym/ChessTop — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14p): **the size of the filled mean of ym/ChessFour**.
    top    (β^m / m!)^E ⟨Π s^m over a grid of E plaquettes⟩ ≤ ex(X) + ε at all large orders, X the largest value of the action, not normalised
    fill   **so (β^m / m!)^E ⟨Π s^m⟩ ≤ ((κ + 1)²)^(number of links) Z in the limit**, κ ≥ 96 β, by ym/BoxBump
  Here s = 1 − w is the defect of a plaquette, and every plaquette of the grid occurs once.  Every factor (β s)^m / m! is at most the exponential of β s, which the action pays.
  The root of the inequality is not taken here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridSum
import ym.BoxBump
import ym.ChessFour

namespace ChessTop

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
open GBox (stG)
open UVRec (to_sub of_cert nn_add)
open ExpGain (ex ex_nn)
open ExpBump (o1 pe se pw0 many se_ab)
open FluxSwap (s0 s0_ab)
open ObsSwap (Oz OkS)
open DefSwap (vD vd_sg)
open ChessEvn (qe qe_val qe_nil)
open GridLst (gr Al ok_gr)
open GridSum
open ActNear (K X act_k k_nn)
open BoxBump (act_ab x_nn ex_ev zlow)

/-! ## the exponents of a list -/

section
variable (s : St) (β : Q) (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) (hβ : ratO.le ratR.zero β)

theorem xs_len : ∀ l : Oz, (xs s β u l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (xs_len l)

include hu hβ in
theorem xs_bd : ∀ (l : Oz) (a : Q), a ∈ xs s β u l → ratO.le ratR.zero a ∧ ratO.le a (ratR.add β β)
  | [], _, h => nomatch h
  | e :: l, a, h => by
    cases h with
    | tail _ h => exact xs_bd l a h
    | head =>
      refine ⟨ratO.mul_nonneg _ _ hβ (de_nn s u hu e), ?_⟩
      have r := re4_ab _ _ _ _ (hu e.1 e.2.1) (hu (nx s e.1 e.2.1) e.2.2) (hu (nx s e.1 e.2.2) e.2.1) (hu e.1 e.2.2)
      rw [de_pl]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hβ (to_sub ratR ratO _ _ r.2)) (Eq.symm ?_)
      show ratR.mul β (ratR.add ratR.one (ratR.neg (ratR.neg (GBox.pl s u e.1 e.2.1 e.2.2)))) = _
      generalize GBox.pl s u e.1 e.2.1 e.2.2 = w
      lib_ring

theorem se_nn : ∀ l : List Q, (∀ a, a ∈ l → ratO.le ratR.zero a) → ratO.le ratR.zero (se l)
  | [], _ => ratO.le_refl _
  | a :: l, h => nn_add ratR ratO _ _ (h a (List.Mem.head _)) (se_nn l (fun b hb => h b (List.Mem.tail _ hb)))
end

/-! ## at a configuration -/

section
variable (a b c n : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (m : Nat) (A B C T : List Nat) (hA : Cv A a) (hB : Cv B b) (hC : Cv C c) (hT : Cv T (n + 1)) (p : Nat × Nat) (hp : p ∈ pls)

/-- the constant of one plaquette -/
def cc (β : Q) (m : Nat) : Q := ratR.mul (cfQ m) (pwR ratR β m)
/-- the number of the plaquettes -/
def En (A B C T : List Nat) (p : Nat × Nat) : Nat := (gr 1 A B C T p).length

include hβ hA hB hC hT hp in
theorem pnt (ε : Q) (hε : Pos ratR ratO ε) : ∃ N0, ∀ j (u : St → Nat → H4 Q), (∀ z μ, qn ratR (u z μ) = ratR.one) →
    ratO.le (ratR.mul (pwR ratR (cc β m) (En A B C T p)) (ratR.mul (vD (a, b, c, n + 1) ActNear.s1 u (gr m A B C T p)) (ex (od (N0 + j)) (Act (a, b, c, n + 1) ActNear.s1 β u))))
      (ratR.add (ex (od (N0 + j)) (X (a, b, c, n + 1) β)) ε) := by
  have X0 := x_nn (a, b, c, n + 1) β hβ
  have M0 := nn_add ratR ratO _ _ X0 (nn_add ratR ratO _ _ hβ hβ)
  obtain ⟨N1, h⟩ := many _ M0 (En A B C T p) ε hε
  refine ⟨N1 + m, fun j u hu => ?_⟩
  have xb := xs_bd (a, b, c, n + 1) β u hu hβ (gr 1 A B C T p)
  have ac := act_ab (a, b, c, n + 1) β hβ u hu
  have g := h (N1 + m + j + m + j + 2) (xs (a, b, c, n + 1) β u (gr 1 A B C T p)) (Act (a, b, c, n + 1) ActNear.s1 β u) (xs_len _ _ _ _)
    (fun y hy => ⟨(xb y hy).1, ratO.le_trans _ _ _ (xb y hy).2 (of_cert ratR ratO _ _ _ X0 (by
      generalize X (a, b, c, n + 1) β = t
      lib_ring))⟩)
    (RadMom.ab_le ratR ratO _ _ _ ac (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ hβ hβ) (by
      generalize X (a, b, c, n + 1) β = t
      lib_ring)))
  rw [show N1 + (N1 + m + j + m + j + 2) = od (N1 + m + j) by
    show _ = 2 * (N1 + m + j) + 2
    lib_nat] at g
  have q := pow_ex (a, b, c, n + 1) β u hu hβ m (N1 + (N1 + m + j) + j + 2) (gr 1 A B C T p)
  rw [show m + (N1 + (N1 + m + j) + j + 2) = od (N1 + m + j) by
    show _ = 2 * (N1 + m + j) + 2
    lib_nat] at q
  have sl := se_le a b c (n + 1) β u hu hβ A B C T hA hB hC hT p hp
  have s0' := se_nn _ (fun y hy => (xb y hy).1)
  have e := act_k (a, b, c, n + 1) β u
  have r := ab_exp (od (N1 + m + j)) (ratR.add (se (xs (a, b, c, n + 1) β u (gr 1 A B C T p))) (Act (a, b, c, n + 1) ActNear.s1 β u)) (X (a, b, c, n + 1) β)
    ⟨of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ sl) (by
      rw [← e]
      generalize K (a, b, c, n + 1) β u = x1
      generalize Act (a, b, c, n + 1) ActNear.s1 β u = x2
      generalize se (xs (a, b, c, n + 1) β u (gr 1 A B C T p)) = x3
      lib_ring), of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s0' (to_sub ratR ratO _ _ ac.2)) (by
      generalize X (a, b, c, n + 1) β = x1
      generalize Act (a, b, c, n + 1) ActNear.s1 β u = x2
      generalize se (xs (a, b, c, n + 1) β u (gr 1 A B C T p)) = x3
      lib_ring)⟩
  have r1 : ratO.le (ex (od (N1 + m + j)) (ratR.add (se (xs (a, b, c, n + 1) β u (gr 1 A B C T p))) (Act (a, b, c, n + 1) ActNear.s1 β u))) (ex (od (N1 + m + j)) (X (a, b, c, n + 1) β)) := r.1
  have t := ratO.mul_nonneg _ _ (ex_ev (N1 + m + j) (Act (a, b, c, n + 1) ActNear.s1 β u)) (to_sub ratR ratO _ _ q)
  rw [show vD (a, b, c, n + 1) ActNear.s1 u (gr m A B C T p) = vm (a, b, c, n + 1) u m (gr 1 A B C T p) from vm_gr (a, b, c, n + 1) u m A B C T p]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ t (to_sub ratR ratO _ _ g)) (to_sub ratR ratO _ _ r1)) (Eq.symm ?_)
  unfold cc En
  generalize ex (od (N1 + m + j)) (ratR.add (se (xs (a, b, c, n + 1) β u (gr 1 A B C T p))) (Act (a, b, c, n + 1) ActNear.s1 β u)) = y1
  generalize ex (od (N1 + m + j)) (Act (a, b, c, n + 1) ActNear.s1 β u) = y2
  generalize ex (od (N1 + m + j)) (X (a, b, c, n + 1) β) = y3
  generalize pe (od (N1 + m + j)) (xs (a, b, c, n + 1) β u (gr 1 A B C T p)) = y4
  generalize vm (a, b, c, n + 1) u m (gr 1 A B C T p) = y5
  generalize pwR ratR (ratR.mul (cfQ m) (pwR ratR β m)) (gr 1 A B C T p).length = y6
  lib_ring
end

/-! ## the mean -/

/-- the signs of the box are 1 -/
theorem sg_1 (L : Tr) (n : Nat) : ∀ z, InS (bx L n) z → ∀ p, p ∈ pls → sg4 L s0 (fun _ => no) z p = ActNear.s1 z p := fun z _ => GBox.all6 (fun p => sg4 L s0 (fun _ => no) z p = ActNear.s1 z p) rfl rfl rfl rfl rfl rfl

/-- the partition function with signs 1 -/
theorem z_eq (L : Tr) (n : Nat) (g : Q) (q : Nat) : qe L n g s0 [] q = zn (bx L n) ActNear.s1 (b2 g) q := by
  rw [qe_nil, zn_int, zn_int]
  exact int_eq _ _ _ (fun c hc uc => by
    rw [em, em, ec, zg_val (bx L n) _ (b2 g) _ c hc uc, zg_val (bx L n) _ (b2 g) _ c hc uc, InsSwap.act_sg (bx L n) _ _ (sg_1 L n)])

section
variable (a b c n : Nat) (g : Q) (hg : ratO.le ratR.zero g) (m : Nat) (A B C T : List Nat) (hA : Cv A a) (hB : Cv B b) (hC : Cv C c) (hT : Cv T (n + 1))
  (lA : Al A a) (lB : Al B b) (lC : Al C c) (lT : Al T (n + 1)) (p : Nat × Nat) (hp : p ∈ pls)

include hg hA hB hC hT lA lB lC lT hp in
theorem top (ε : Q) (hε : Pos ratR ratO ε) : ∃ N0, ∀ j,
    ratO.le (ratR.mul (pwR ratR (cc (b2 g) m) (En A B C T p)) (qe (a, b, c) n g s0 (gr m A B C T p) (N0 + j))) (ratR.add (ex (od (N0 + j)) (X (a, b, c, n + 1) (b2 g))) ε) := by
  obtain ⟨N0, h⟩ := pnt a b c n (b2 g) (BoxDbl.b2_nn g hg) m A B C T hA hB hC hT p hp ε hε
  refine ⟨N0, fun j => ?_⟩
  have ok := ok_gr m a b c (n + 1) A B C T p lA lB lC lT hp
  have k : integN SU2 haarSU2 (nG (bx (a, b, c) n)) (mpC (ratR.add (ex (od (N0 + j)) (X (a, b, c, n + 1) (b2 g))) ε)) = _ :=
    HaarE.I_const ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG (bx (a, b, c) n))) _
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (HaarGenE.integN_smul SU2 haarSU2 _ _ _).symm) (ratO.le_trans _ _ _ (int_mono _ _ (mpC (ratR.add (ex (od (N0 + j)) (X (a, b, c, n + 1) (b2 g))) ε)) (fun x hx ux => ?_)) (R2aAbs.leq ratR ratO _ _ k))
  rw [em, ec, ec, qe_val (a, b, c) n g s0 (N0 + j) _ ok x hx ux, vd_sg (bx (a, b, c) n) _ _ (sg_1 (a, b, c) n) _ _ ok, InsSwap.act_sg (bx (a, b, c) n) _ _ (sg_1 (a, b, c) n)]
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (h j (fun z μ => lq x (ix (bx (a, b, c) n) z μ)) (fun _ _ => lq_un x _ ux))
  show _ = ratR.mul _ (ratR.mul _ (expR ratR cfQ (od (N0 + j)) _))
  rw [← e_norm]
  refine congrArg (ratR.mul _) ?_
  show ratR.mul _ (ratR.mul (vD (a, b, c, n + 1) ActNear.s1 _ (gr m A B C T p)) _) = ratR.mul _ (ratR.mul _ (PolyJensen.E ratR (Act (a, b, c, n + 1) ActNear.s1 (b2 g) _) _))
  generalize vD (a, b, c, n + 1) ActNear.s1 (fun z μ => lq x (ix (bx (a, b, c) n) z μ)) (gr m A B C T p) = y1
  generalize cfQ (od (N0 + j)) = y2
  show ratR.mul y2 (ratR.mul y1 (PolyJensen.E ratR (Act (a, b, c, n + 1) ActNear.s1 (b2 g) (fun z μ => lq x (ix (bx (a, b, c) n) z μ))) (od (N0 + j)))) = _
  generalize PolyJensen.E ratR (Act (a, b, c, n + 1) ActNear.s1 (b2 g) (fun z μ => lq x (ix (bx (a, b, c) n) z μ))) (od (N0 + j)) = y3
  lib_ring

/-- a small number below 1 -/
theorem small (δ : Q) (hδ : Pos ratR ratO δ) : ∃ η, Pos ratR ratO η ∧ ratO.le η ratR.one ∧ ratO.le η δ := by
  have p := pos_add _ _ LimLe.one_pos hδ.1
  obtain ⟨η, hη, e⟩ := part _ δ p hδ
  refine ⟨η, hη, ChessWord.can _ _ _ p ?_, ?_⟩
  · rw [e]
    exact of_cert ratR ratO _ _ _ o1 (by lib_ring)
  · refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hδ.1 hη.1) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one δ) η) (ratR.neg η)) (by rw [e]) ?_
    lib_ring

include hg hA hB hC hT lA lB lC lT hp in
/-- **the filled mean** -/
theorem fill (κ : Nat) (hκ : ratO.le (ratR.mul (b2 g) (cN ratR 96)) (cN ratR κ)) :
    Le (fun q => ratR.mul (pwR ratR (cc (b2 g) m) (En A B C T p)) (qe (a, b, c) n g s0 (gr m A B C T p) q))
      (fun q => ratR.mul (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) (nG (a, b, c, n + 1))) (qe (a, b, c) n g s0 [] q)) := fun δ hδ => by
  obtain ⟨e, he, h2⟩ := half δ hδ
  obtain ⟨η, hη, h1, hh⟩ := small e he
  obtain ⟨N1, i1⟩ := top a b c n g hg m A B C T hA hB hC hT lA lB lC lT p hp e he
  obtain ⟨N2, i2⟩ := zlow (a, b, c, n + 1) (b2 g) (BoxDbl.b2_nn g hg) κ hκ η hη h1
  refine ⟨N1 + N2, fun i => ?_⟩
  have a1 := i1 (N2 + i)
  have a2 := i2 (N1 + i)
  rw [show N1 + (N2 + i) = N1 + N2 + i by lib_nat] at a1
  rw [show N2 + (N1 + i) = N1 + N2 + i by lib_nat] at a2
  have z := z_eq (a, b, c) n g (N1 + N2 + i)
  show ratO.le (ratR.mul (pwR ratR (cc (b2 g) m) (En A B C T p)) (qe (a, b, c) n g s0 (gr m A B C T p) (N1 + N2 + i))) (ratR.add (ratR.mul (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) (nG (a, b, c, n + 1))) (qe (a, b, c) n g s0 [] (N1 + N2 + i))) δ)
  rw [z]
  show ratO.le _ (ratR.add (ratR.mul _ (zn (a, b, c, n + 1) ActNear.s1 (b2 g) (N1 + N2 + i))) δ)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a1) (to_sub ratR ratO _ _ a2)) (to_sub ratR ratO _ _ hh)) (Eq.symm ?_)
  rw [← h2]
  generalize ratR.mul (pwR ratR (cc (b2 g) m) (En A B C T p)) (qe (a, b, c) n g s0 (gr m A B C T p) (N1 + N2 + i)) = y1
  generalize ratR.mul (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) (nG (a, b, c, n + 1))) (zn (a, b, c, n + 1) ActNear.s1 (b2 g) (N1 + N2 + i)) = y2
  generalize ex (od (N1 + N2 + i)) (X (a, b, c, n + 1) (b2 g)) = y3
  lib_ring
end

end ChessTop
#print axioms ChessTop.xs_len
#print axioms ChessTop.xs_bd
#print axioms ChessTop.se_nn
#print axioms ChessTop.pnt
#print axioms ChessTop.sg_1
#print axioms ChessTop.z_eq
#print axioms ChessTop.top
#print axioms ChessTop.small
#print axioms ChessTop.fill
