/-
  ym/CurvUp — T45, CL1-b3 (Band0, region of BandP, step 47m-15db): **the Boltzmann weight of the box at the points of the grid round a configuration with curvature, from above by one Gaussian weight**.
  The box, the base v and the action Ac are those of ym/BoxLow; the configuration y is within s of the base and need not be flat, commuting, or 1 on the tree.
    et       the error of a plaquette at |x_l| ≤ t: 16 (2t)² + 16 (2t) s + 8 t² + 32 s t, without a term in s alone
    low      **there is a shift σ, which depends on y only, with FF μ (x + σ) ≤ (1 + κ) Ac(x) + (number of plaquettes) (1 + 1/κ) et² + μ |x|²**
    up       **so there is σ with E(K' − λ Ac(R x)) ≤ Q · Wi(σ) at every point of the grid with |R x| ≤ t and Ac(R x) ≤ Sa**
  In ym/BoxUp the error of a plaquette has a term of third order in s; here s stands next to t only.  So this holds for the configurations near the center too.
  That a cell of the grid has such a base is ym/BoxHol and ym/BoxSee; the choice of the numbers is open, and BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CurvBox

namespace CurvUp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open SU2Char (cN)
open PivAdd (PD pd)
open PivFun (Is su fe)
open TorCurl (pm n2 tt)
open CayLink (cy sv)
open BoxAt (nB tB')
open BoxPlq (PL D6 lb)
open TreeAll FreeLnk AxOne GridBox
open CellDbl (pvs)
open PivGau (Vn)
open PivGrid (Wi)
open TreeExp (T4)
open ActLow (as Fa lam)
open ExpWei (xv)
open BoxLow (Ac nP wt)
open ActUp (Qa)
open CurvBox (cx tb)
open GaussSum (sm)

/-- the error of a plaquette -/
def et (t s : Q) : Q := BaseCrv.ec ratR (ratR.add t t) s (BoxNear.sc ratR t ratR.zero) (BoxNear.sd ratR t ratR.zero)

/-- the configuration 1 is within 0 of 1 -/
theorem one_n : Nb ratR ratO (m1 ratR (qo ratR)) ratR.zero := ⟨ratO.le_refl _, by
  have e : TwistGap.qn ratR (m1 ratR (qo ratR)) = ratR.mul ratR.zero ratR.zero := by
    dsimp only [m1, qo, qa, qg, TwistGap.qn, nr, dot, ad, ng]
    lib_ring
  rw [e]
  exact ratO.le_refl _⟩

theorem one_u : TwistGap.qn ratR (qo ratR) = ratR.one := by
  dsimp only [qo, TwistGap.qn, nr, dot]
  lib_ring

theorem m1_z (P : H4 Q) (h : m1 ratR P = FixBase.z0 ratR) : P = qo ratR := by
  have e : P = qa ratR (m1 ratR P) (qo ratR) := by
    cases P with | mk p0 v =>
    cases v
    apply h4_ext <;> (dsimp only [m1, qa, qg, qo, ad, ng]; lib_ring)
  rw [e, h]
  apply h4_ext <;> (dsimp only [FixBase.z0, qa, qo, ad]; lib_ring)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (v0 v1 v2 v3 : Q × Q)
  (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)
  (μ : Q) (μ0 : ratO.le ratR.zero μ) (E' : PD (T.b + S.b)) (hE' : Is (T.b + S.b) E' (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ))
  (y : Nat × Bx i j → H4 Q) (u : ∀ a, TwistGap.qn ratR (y a) = ratR.one) (s : Q) (hs : ∀ a, Nb ratR ratO (m1 ratR (y a)) s)

/-- the first order at a plaquette -/
def fs (x : Nat → Q) : Q := sm ratR (fun q => TwistGap.qn ratR (BaseCrv.fr ratR (tb i j v0 v1 v2 v3) y (cx S v0 v1 v2 v3 x) q)) (PL (nB i j) (lb i j) D6)

include h0 h1 h2 h3 u hs in
/-- **the first order from above by the action** -/
theorem fst (x : Nat → Q) (t κ : Q) (t0 : ratO.le ratR.zero t) (hx : ∀ l, ratO.le (ratR.mul (x l) (x l)) (ratR.mul t t)) (κ0 : ratO.le ratR.zero κ) :
    ratO.le (ratR.mul κ (fs S v0 v1 v2 v3 y x)) (ratR.add (ratR.mul (ratR.add κ (ratR.mul κ κ)) (Ac S v0 v1 v2 v3 y x)) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ) (ratR.mul (et t s) (et t s))))) := by
  have n := mv_n S v0 v1 v2 v3 h0 h1 h2 h3 x t hx
  have w1 := BoxLow.wt_1 S v0 v1 v2 v3 x
  have w0 := BoxLow.wt_0 S v0 v1 v2 v3 x
  refine BaseCrv.slo ratR ratO PolyLoss.rtQ RootLow.o1 (tb i j v0 v1 v2 v3) y (fun a => cy ratR (mv S v0 v1 v2 v3 x a) (wt S v0 v1 v2 v3 x a)) (cx S v0 v1 v2 v3 x)
    (fun a => (TorCurl.tt_u ratR _).trans (BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 a.1 a.2)) u s hs (ratR.add t t) (nn_add ratR ratO _ _ t0 t0)
    (fun a => ⟨CayLink.cy_un ratR _ _ (w1 a), ShiftCo.cy_m1 ratR ratO _ _ t (w1 a) (w0 a) t0 (n a)⟩) (BoxNear.sc ratR t ratR.zero) (BoxNear.sd ratR t ratR.zero) (fun a => ?_) (fun a => ?_) κ κ0 _
    (fun q hq => m1_z _ (CurvBox.fl v0 v1 v2 v3 h0 h1 h2 h3 q hq))
  · have e := ShiftCo.er ratR ratO PolyLoss.rtQ _ _ t (w1 a) (w0 a) t0 (n a) (qo ratR) ratR.zero one_u one_n
    rw [BoxNear.co_pl, qm_one] at e
    exact e
  · have e := ShiftCo.co_nb ratR ratO PolyLoss.rtQ _ t t0 (n a) (qo ratR) ratR.zero one_n
    rw [BoxNear.co_pl] at e
    exact e

include h0 h1 h2 h3 u hs μ0 hE' in
/-- **the shifted form from above by the action** -/
theorem low : ∃ σ : Nat → Q, ∀ (x : Nat → Q) (t κ κ' : Q), ratO.le ratR.zero t → (∀ l, ratO.le (ratR.mul (x l) (x l)) (ratR.mul t t)) → ratO.le ratR.zero κ → ratO.le ratR.zero κ' → ratR.mul κ κ' = ratR.one →
    ratO.le (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (fun l => ratR.add (x l) (σ l)))
      (ratR.add (ratR.add (ratR.mul (ratR.add ratR.one κ) (Ac S v0 v1 v2 v3 y x)) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t s) (et t s))))) (ratR.mul μ (su (T.b + S.b) (fun l => ratR.mul (x l) (x l))))) := by
  obtain ⟨σ, h⟩ := CurvBox.curved S v0 v1 v2 v3 h0 h1 h2 h3 μ E' hE' μ0 (fun q => m1 ratR (plq ratR (BaseCrv.xy ratR (tb i j v0 v1 v2 v3) y) q))
  refine ⟨σ, fun x t κ κ' t0 hx κ0 κ1 hk => ?_⟩
  have a := fst S v0 v1 v2 v3 h0 h1 h2 h3 y u s hs x t κ t0 hx κ0
  have b : ratO.le _ (ratR.add (fs S v0 v1 v2 v3 y x) (ratR.mul μ (su (T.b + S.b) (fun l => ratR.mul (x l) (x l))))) := h x
  generalize FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (fun l => ratR.add (x l) (σ l)) = G at b ⊢
  generalize ratR.mul μ (su (T.b + S.b) (fun l => ratR.mul (x l) (x l))) = V at b ⊢
  generalize fs S v0 v1 v2 v3 y x = F at a b
  generalize Ac S v0 v1 v2 v3 y x = A at a ⊢
  generalize ratR.mul (et t s) (et t s) = e at a ⊢
  generalize nP i j = P at a ⊢
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b) (ratO.mul_nonneg _ _ κ1 (to_sub ratR ratO _ _ a))) ?_
  refine Eq.trans (b := ratR.add (ratR.add (ratR.add F V) (ratR.neg G)) (ratR.add (ratR.add (ratR.mul (ratR.mul κ κ') (ratR.mul (ratR.add ratR.one κ) A)) (ratR.mul P (ratR.mul (ratR.add κ' (ratR.mul κ κ')) e))) (ratR.neg (ratR.mul (ratR.mul κ κ') F)))) ?_ (by lib_ring)
  rw [hk]
  lib_ring

variable (Ro : (Nat → Q) → Nat → Q) (hσ : ∀ σ' : Nat → Q, ∃ σ : Nat → Q, ∀ x l, l < T.b + S.b → Ro (fun k => ratR.add (x k) (σ k)) l = ratR.add (Ro x l) (σ' l))

include h0 h1 h2 h3 u hs μ0 hE' hσ in
/-- **the weight round a configuration with curvature** -/
theorem up (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h c : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (P : T4 B ε (N + 1))
    (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (fun f => FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro f)))
    (t : Q) (t0 : ratO.le ratR.zero t) (κ κ' : Q) (κ0 : ratO.le ratR.zero κ) (κ1 : ratO.le ratR.zero κ') (hk : ratR.mul κ κ' = ratR.one) (Sa : Q) (Sa0 : ratO.le ratR.zero Sa)
    (K' S0 g w : Q) (w0 : ratO.le ratR.zero w) (hw : ratR.mul (cN ratR (M + 1)) w = ratR.one) (S00 : ratO.le ratR.zero S0) (hSa : ratO.le (ratR.mul (lam io M) Sa) S0)
    (er : Q) (her : er = ratR.mul (lam io M) (ratR.add (ratR.add (ratR.mul κ Sa) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t s) (et t s))))) (ratR.mul μ (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul t t)))))
    (g2 : ratO.le (ratR.add (ratR.mul w (ratR.add S0 er)) (ratR.mul w (ratR.add S0 er))) ratR.one) (hg : ratO.le (ratR.mul w (ratR.mul (ratR.add S0 er) (ratR.add S0 er))) g)
    (hS : ratO.le S0 K') (hb : ratO.le (ratR.add (ratR.add K' er) (ratR.add g g)) B) :
    ∃ σ : Nat → Q, ∀ z : Vn Nat (T.b + S.b), (∀ l, ratO.le (ratR.mul (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l) (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l)) (ratR.mul t t)) → ratO.le (Ac S v0 v1 v2 v3 y (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)))) Sa →
      ratO.le (Fa io M h c (N + 1) (fun x => Ac S v0 v1 v2 v3 y (Ro x)) K' (T.b + S.b) z)
        (ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Wi io M h c (pvs (T.b + S.b) E) (as h c σ (T.b + S.b) E) (T.b + S.b) z)) := by
  obtain ⟨σ', hl⟩ := low S v0 v1 v2 v3 h0 h1 h2 h3 μ μ0 E' hE' y u s hs
  obtain ⟨σ, he⟩ := hσ σ'
  refine ⟨σ, fun z hx a1 => ?_⟩
  have l0 : ratO.le ratR.zero (lam io M) := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO RootLow.o1 (M + 1)) i0
  have T0 := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO RootLow.o1 (T.b + S.b)) (TwistGap.sq0 ratR ratO t)
  have N0 : ratO.le ratR.zero (nP i j) := SU2CharExp.cN_nn ratR ratO RootLow.o1 _
  have Er0 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ κ0 Sa0) (ratO.mul_nonneg _ _ N0 (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ RootLow.o1 κ1) (TwistGap.sq0 ratR ratO (et t s))))) (ratO.mul_nonneg _ _ μ0 T0)
  have q := hl (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z))) t κ κ' t0 hx κ0 κ1 hk
  have n := BoxUp.su_c (ratR.mul t t) (fun l => ratR.mul (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l) (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l)) hx (T.b + S.b)
  have e : ∀ r, ratR.mul (lam io M) (ratR.add (ratR.add (ratR.add (ratR.mul κ Sa) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t s) (et t s))))) (ratR.mul μ (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul t t)))) (ratR.mul ratR.zero r)) = er := fun r => by
    rw [her]
    refine congrArg (ratR.mul (lam io M)) ?_
    generalize ratR.add (ratR.add (ratR.mul κ Sa) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t s) (et t s))))) (ratR.mul μ (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul t t))) = x
    lib_ring
  have p := ActUp.pt io i0 M h c B ε hB hε N P (T.b + S.b) E _ (fun f => FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro f)) hE ratR.zero (ratO.le_refl _) (fun f => by
      generalize su (T.b + S.b) (fun l => ratR.mul (f l) (f l)) = x
      show FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro f) = ratR.add (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro f)) (ratR.mul ratR.zero x)
      generalize FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro f) = y
      lib_ring) σ (fun x => Ac S v0 v1 v2 v3 y (Ro x))
    (ratR.add (ratR.add (ratR.mul κ Sa) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t s) (et t s))))) (ratR.mul μ (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul t t))))
    K' S0 (su (T.b + S.b) (fun l => ratR.mul (ratR.add ((fe (T.b + S.b) (xv h c (T.b + S.b) z)) l) (σ l)) (ratR.add ((fe (T.b + S.b) (xv h c (T.b + S.b) z)) l) (σ l)))) g w w0 hw Er0 S00 (ModeSum.su_nn _ _ (fun l _ => TwistGap.sq0 ratR ratO _))
    (by rw [e]; exact g2) (by rw [e]; exact hg) hS (by rw [e]; exact hb) z ?_ (ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 a1) hSa) (ratO.le_refl _)
  · rw [e] at p
    exact p
  · show ratO.le (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro (fun k => ratR.add ((fe (T.b + S.b) (xv h c (T.b + S.b) z)) k) (σ k)))) _
    rw [PivSum.sees (T.b + S.b) E' _ hE' _ _ (he (fe (T.b + S.b) (xv h c (T.b + S.b) z)))]
    refine ratO.le_trans _ _ _ q ?_
    generalize su (T.b + S.b) (fun l => ratR.mul (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l) (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l)) = x1 at n ⊢
    generalize ratR.mul (cN ratR (T.b + S.b)) (ratR.mul t t) = x2 at n ⊢
    generalize Ac S v0 v1 v2 v3 y (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z))) = x3 at a1 ⊢
    generalize ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t s) (et t s))) = x4
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ κ0 (to_sub ratR ratO _ _ a1)) (ratO.mul_nonneg _ _ μ0 (to_sub ratR ratO _ _ n))) ?_
    lib_ring
end

end CurvUp
#print axioms CurvUp.one_n
#print axioms CurvUp.one_u
#print axioms CurvUp.m1_z
#print axioms CurvUp.fst
#print axioms CurvUp.low
#print axioms CurvUp.up
