/-
  ym/GapWilsonZ — T45C-g1 step 47: strong-coupling clustering for the Wilson integrals Z_N(F) of stmt/clay/WilsonG
  (truncation order N of the exponential, periodic box H0, any gauge group G with a Haar integral h), with the explicit
  identification error.  With Z the truncated-weight sums of ym/GapWilson, A = Π_p E_N(β), T = Π_p E_N(β) − E_N(Σ_p β),
      |2 (Z_N(U_pU_q) Z_N(1) − Z_N(U_p) Z_N(U_q))| ≤ B Z(1)² + 2 (4AT + 2T²),   |Z_N(1) − Z(1)| ≤ T (d_bd),
  B = 4 κ^{2s} (1 + y)^s u^R the clustering constant of ym/GapWilson.gap_wilson (p, q at periodic distance > 2R + 2).
    prodE_pos      the product tree Π_p E_N(v_p) has nonnegative constants
    abs_of_bd      −A ≤ x ≤ A as an absolute-value bound
    zx_bd          |Z(F)| ≤ A for every certified |F| ≤ 1
    d_bd           |Z_N(F) − Z(F)| ≤ T (ym/GapWilson.ident)
    bd_one, bd_pq  the observables 1 and U_pU_q are certified bounded by 1
    gap_wilsonZ    the bound above
-/
import ym.GapWilson
import ym.CombineGap

namespace GapWilsonZ

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing GapWilson TorusFar TorusDeg TorusSh TorusSites WilsonMatch

theorem prodE_pos (N : Nat) : ∀ P, ExpProdE.PosC ratR ratO (ExpProdE.prodE ratR ExpRat.cfQ N P)
  | 0 => by show ratO.le ratR.zero ratR.one; exact one_nn
  | P + 1 => by
    show ExpProdE.PosC ratR ratO (ExpProdE.prodE ratR ExpRat.cfQ N P) ∧
      ExpProdE.PosC ratR ratO (ExpProdE.expE ratR ExpRat.cfQ N (.v P))
    exact ⟨prodE_pos N P, ExpProdE.expE_pos ratR ratO ExpRat.cfQ one_nn ExpRat.cfQ_nn N _ trivial⟩

theorem posC_ev (x : Nat → Q) (hx : ∀ i, ratO.le ratR.zero (x i)) :
    ∀ e : ExpProdE.PE Q, ExpProdE.PosC ratR ratO e → ratO.le ratR.zero (ExpProdE.evR ratR x e)
  | .c _, h => h
  | .v i, _ => hx i
  | .add e f, h => by
    have h' : ExpProdE.PosC ratR ratO e ∧ ExpProdE.PosC ratR ratO f := h
    exact TMZ.nn_add ratR ratO _ _ (posC_ev x hx e h'.1) (posC_ev x hx f h'.2)
  | .mul e f, h => by
    have h' : ExpProdE.PosC ratR ratO e ∧ ExpProdE.PosC ratR ratO f := h
    exact ratO.mul_nonneg _ _ (posC_ev x hx e h'.1) (posC_ev x hx f h'.2)

theorem abs_of_bd (A x : Q) (h : ratO.le (ratR.neg A) x ∧ ratO.le x A) : TMZ.AbsLe ratR ratO A x :=
  ⟨TMZ.nn_eq ratR ratO _ _ (by lib_ring) (TMZ.nn_sub_of_le ratR ratO _ _ h.1), TMZ.nn_sub_of_le ratR ratO _ _ h.2⟩

theorem neg_swap (T a b : Q) (h : TMZ.AbsLe ratR ratO T (ratR.add a (ratR.neg b))) :
    TMZ.AbsLe ratR ratO T (ratR.add b (ratR.neg a)) :=
  CombineGap.abs_eq ratR ratO T T (ratR.neg (ratR.add a (ratR.neg b))) (ratR.add b (ratR.neg a)) rfl (by lib_ring)
    (CombineGap.abs_neg ratR ratO _ _ h)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem bd_one (L : Nat) : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh L) ratR.one
    ((HaarGenE.haarGen G h hh L).const ratR.one) := by
  have c0 := (HaarGenE.haarGen G h hh L).cert_const ratR.zero (ratO.le_refl _)
  have c2 := (HaarGenE.haarGen G h hh L).cert_const (ratR.add ratR.one ratR.one) (ratO.add_le_add _ _ _ _ one_nn one_nn)
  constructor
  · exact (HaarGenE.haarGen G h hh L).cert_ext _ _ (fun c => by ev_norm <;> lib_ring) c0
  · exact (HaarGenE.haarGen G h hh L).cert_ext _ _ (fun c => by ev_norm <;> lib_ring) c2

include hh in
theorem bd_pq (L : Nat) (x y : MP) (hx : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh L) ratR.one x)
    (hy : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh L) ratR.one y) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh L) ratR.one ((HaarGenE.haarGen G h hh L).mul x y) := by
  have b := BoundE.bd_mul ratR ratO (HaarGenE.haarGen G h hh L) _ _ x y hx hy
  rw [show ratR.mul ratR.one ratR.one = ratR.one from by lib_ring] at b
  exact b

theorem absLe_of_eq (a x x' : Q) (e : x = x') (h : TMZ.AbsLe ratR ratO a x') : TMZ.AbsLe ratR ratO a x := by
  rw [e]; exact h

include hh in
theorem zx_bd (H0 : Nat) (hN : 0 < G.N) (hL : 0 < nLinks H0) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat) (F : MP)
    (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one F) :
    TMZ.AbsLe ratR ratO (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length)
      (ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
          (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
            (wpF G H0 i) (N + 1)) ratR.one) (ProdBridgeE.allT (plaqL H0).length) F) := by
  refine absLe_of_eq _ _ _ (zx_eq G h hh H0 β N F) ?_
  have b := BoundE.bd_mul ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) _ _ F _ hF
    (ExpProdE.bd_evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (fun _ => β) (Xp G H0 β)
      (fun i => bd_Xp G h hh H0 hN hL β hβ i) (ExpProdE.prodE ratR ExpRat.cfQ N (plaqL H0).length)
      (prodE_pos N _))
  rw [ExpProdE.prodE_ev] at b
  have e : ratR.mul ratR.one (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length)
      = ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length := by
    generalize ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length = t
    lib_ring
  rw [e] at b
  exact abs_of_bd _ _ (BoundE.bd_I ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) _ _ b)

include hh in
theorem d_bd (H0 : Nat) (hN : 0 < G.N) (hL : 0 < nLinks H0) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat) (F : MP)
    (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one F) :
    TMZ.AbsLe ratR ratO (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length)
        (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) (plaqL H0).length))))
      (ratR.add (ZNG G h H0 β F N) (ratR.neg (ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
          (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
            (wpF G H0 i) (N + 1)) ratR.one) (ProdBridgeE.allT (plaqL H0).length) F))) := by
  have hi := ident G h hh H0 hN hL β hβ N F hF
  exact neg_swap _ _ _ (abs_of_bd _ _ hi)

set_option maxHeartbeats 1000000 in
/-- **strong-coupling clustering for the Wilson integrals Z_N of a general gauge group on the periodic box** -/
theorem gap_wilsonZ (hN : 0 < G.N) (H0 : Nat) (hL : 0 < nLinks H0) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (p0 q0 : Site × (Dir × Dir)) (hp0 : memL p0 (PL H0)) (hq0 : memL q0 (PL H0))
    (m κ u x y : Q) (Rr : Nat)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul κ κ) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (hfar : ¬ dT H0 (2 * Rr + 2) p0.1 q0.1) :
    let HW := HaarGenE.haarGen G h hh (nLinks H0)
    let n := (plaqL H0).length
    let w : Nat → HW.A := wC ratR ratO HW
      (fun i => PowCertE.sumC ratR ratO HW (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) ratR.one
    let Up := wq G.N (quadOf H0 p0)
    let Uq := wq G.N (quadOf H0 q0)
    let Z : MP → Q := fun F => ZxE ratR ratO HW w (ProdBridgeE.allT n) F
    let Dd := ratR.add (ratR.mul (Z (mpMul Up Uq)) (Z (mpC ratR.one))) (ratR.neg (ratR.mul (Z Up) (Z Uq)))
    let s := cnt ((PV H0).map (fun r => touch r (GKS.zadd (vecT (nLinks H0) (quadOf H0 p0)) (vecT (nLinks H0) (quadOf H0 q0)))))
    let B := ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (LinkIntegral.pwR ratR (ratR.mul κ κ) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))
    let A := ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) n
    let T := ratR.add A (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) n)))
    let W : MP → Q := fun F => ZNG G h H0 β F N
    let Wd := ratR.add (ratR.mul (W (mpMul Up Uq)) (W (mpC ratR.one))) (ratR.neg (ratR.mul (W Up) (W Uq)))
    let e := ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul A T))
      (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul T T))
    TMZ.AbsLe ratR ratO (ratR.add (ratR.mul B (ratR.mul (Z (mpC ratR.one)) (Z (mpC ratR.one)))) (ratR.add e e))
      (ratR.add Wd Wd) := by
  intro HW n w Up Uq Z Dd s B A T W Wd e
  have g := gap_wilson G h hh hN H0 β hβ N p0 q0 hp0 hq0 m κ u x y Rr hmε hm hm1 hκ1 hκm hu0 hu1 hx hy hsmall hxy hfar
  have hD : TMZ.AbsLe ratR ratO (ratR.mul B (ratR.mul (Z (mpC ratR.one)) (Z (mpC ratR.one)))) (ratR.add Dd Dd) :=
    abs_of_bd _ _ g
  have bp := bd_wq G h hh H0 hN _ (quadOf_lt H0 p0 hp0)
  have bq := bd_wq G h hh H0 hN _ (quadOf_lt H0 q0 hq0)
  have bpq : BoundE.Bd ratR ratO HW ratR.one (mpMul Up Uq) := bd_pq G h hh (nLinks H0) _ _ bp bq
  have b1 : BoundE.Bd ratR ratO HW ratR.one (mpC ratR.one) := bd_one G h hh (nLinks H0)
  have hA : ratO.le ratR.zero A := by
    have t := posC_ev (fun _ => β) (fun _ => hβ) _ (prodE_pos N n)
    rw [ExpProdE.prodE_ev] at t
    exact t
  have hT : ratO.le ratR.zero T := by
    have t := posC_ev (fun _ => β) (fun _ => hβ) _ (ExpProdE.dE_pos ratR ratO ExpRat.cfQ one_nn ExpRat.cfQ_nn N n)
    have de := ExpProdE.dE_eq ratR ExpRat.cfQ rfl ExpRat.lawQ (fun _ => β) N n
    have eT : T = ExpProdE.evR ratR (fun _ => β) (ExpProdE.dE ratR ExpRat.cfQ N n) := by
      show ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) n) _ = _
      rw [← de]
      generalize ExpProdE.evR ratR (fun _ => β) (ExpProdE.dE ratR ExpRat.cfQ N n) = a
      generalize ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) n) = b
      lib_ring
    rw [eT]; exact t
  have z1 := zx_bd G h hh H0 hN hL β hβ N _ b1
  exact CombineGap.comb2 ratR ratO A T _ _ _ _ _ _ _ _ _ hA hT z1
    (zx_bd G h hh H0 hN hL β hβ N _ bp) (zx_bd G h hh H0 hN hL β hβ N _ bq) (zx_bd G h hh H0 hN hL β hβ N _ bpq)
    (d_bd G h hh H0 hN hL β hβ N _ b1) (d_bd G h hh H0 hN hL β hβ N _ bp) (d_bd G h hh H0 hN hL β hβ N _ bq)
    (d_bd G h hh H0 hN hL β hβ N _ bpq) hD

end

end GapWilsonZ

#print axioms GapWilsonZ.prodE_pos
#print axioms GapWilsonZ.posC_ev
#print axioms GapWilsonZ.abs_of_bd
#print axioms GapWilsonZ.bd_one
#print axioms GapWilsonZ.bd_pq
#print axioms GapWilsonZ.absLe_of_eq
#print axioms GapWilsonZ.neg_swap
#print axioms GapWilsonZ.zx_bd
#print axioms GapWilsonZ.d_bd
#print axioms GapWilsonZ.gap_wilsonZ
