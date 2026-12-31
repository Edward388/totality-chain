/-
  ym/CellCurv — T45, CL1-b3 (Band0, region of BandP, step 47m-15dc): **the grid sum of the Boltzmann weight through one configuration which may be curved, from above**.
  The statement of ym/CellGrid with the weight of ym/CurvUp: the configuration is within s of the base after a turn, and nothing is asked on its tree or its curvature.
    cell     the weight at one point of the grid of action at most Sa
    one      **there is a shift σ with Σ_x E(K' − λ action) ≤ Q Σ_x Wi(σ) + E(K' − S₀) Σ_x 1**,  S₀ = λ Sa
  The sum of Wi over the grid is bounded for every shift in ym/BoxGau and ym/BoxAny, so the shift need not be known.  The numbers are not chosen here;
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CurvUp
import ym.CellGrid

namespace CellCurv

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open HalfOb TreeAll
open AxOne hiding ex
open FreeLnk GridBox
open TorCurl (tt n2 pm)
open PlaqMove (Nb)
open CurlMove (m1)
open SU2Char (cN)
open PivAdd (PD pd)
open PivFun (Is su fe)
open CellDbl (pvs)
open PivGau (Vn JJ jj_sc)
open PivGrid (J1 Wi mo sc wi_nn)
open SumWei (jj_ad)
open ExpGain (ex ex_nn)
open TreeExp (T4)
open ActLow (as Fa lam)
open ExpWei (xv)
open BoxLow (nP q4)
open ActUp (Qa qa_nn)
open BoxRot (Ro)
open BoxTurn (yt gp Ad)
open CurvUp (et)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (a b c k : Q)
  (hk : ratR.mul k (TwistGap.qn ratR (⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ : H4 Q)) = ratR.one)
  (v0 v1 v2 v3 : Q × Q) (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)

include hk h0 h1 h2 h3 in
/-- **the weight at one point of small action** -/
theorem cell (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h e : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (P : T4 B ε (N + 1))
    (μ : Q) (μ0 : ratO.le ratR.zero μ) (E' : PD (T.b + S.b)) (hE' : Is (T.b + S.b) E' (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ))
    (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (fun f => FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro S a b (ratR.mul k (ratR.mul c c)) f)))
    (Y : Nat × Bx i j → H4 Q) (uY : ∀ l, TwistGap.qn ratR (Y l) = ratR.one) (s : Q)
    (hs : ∀ l, Nb ratR ratO (m1 ratR (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y l)) s)
    (t : Q) (t0 : ratO.le ratR.zero t) (κ κ' : Q) (κ0 : ratO.le ratR.zero κ) (κ1 : ratO.le ratR.zero κ') (hκ : ratR.mul κ κ' = ratR.one) (Sa : Q) (Sa0 : ratO.le ratR.zero Sa)
    (K' S0 g w : Q) (w0 : ratO.le ratR.zero w) (hw : ratR.mul (cN ratR (M + 1)) w = ratR.one) (hSa : S0 = ratR.mul (lam io M) Sa)
    (er : Q) (her : er = ratR.mul (lam io M) (ratR.add (ratR.add (ratR.mul κ Sa) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t s) (et t s))))) (ratR.mul μ (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul t t)))))
    (g2 : ratO.le (ratR.add (ratR.mul w (ratR.add S0 er)) (ratR.mul w (ratR.add S0 er))) ratR.one) (hg : ratO.le (ratR.mul w (ratR.mul (ratR.add S0 er) (ratR.add S0 er))) g)
    (hS : ratO.le S0 K') (hb : ratO.le (ratR.add (ratR.add K' er) (ratR.add g g)) B) :
    ∃ σ : Nat → Q, ∀ z : Vn Nat (T.b + S.b), ratO.le (su (T.b + S.b) (fun l => ratR.mul (fe (T.b + S.b) (xv h e (T.b + S.b) z) l) (fe (T.b + S.b) (xv h e (T.b + S.b) z) l))) (ratR.mul t t) →
      ratO.le (Ad i j (gp S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) Y)) Sa →
      ratO.le (Fa io M h e (N + 1) (fun x => Ad i j (gp S x Y)) K' (T.b + S.b) z)
        (ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Wi io M h e (pvs (T.b + S.b) E) (as h e σ (T.b + S.b) E) (T.b + S.b) z)) := by
  have l0 : ratO.le ratR.zero (lam io M) := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO CellGrid.o1 (M + 1)) i0
  have S00 : ratO.le ratR.zero S0 := by
    rw [hSa]
    exact ratO.mul_nonneg _ _ l0 Sa0
  obtain ⟨σ, m⟩ := CurvUp.up S v0 v1 v2 v3 h0 h1 h2 h3 μ μ0 E' hE' (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y)
    (fun l => BoxSee.yt_u Y uY _ k hk v0 v1 v2 v3 h0 h1 h2 h3 l) s hs (Ro S a b (ratR.mul k (ratR.mul c c)))
    (fun σ' => ⟨Ro S a b (ratR.mul k (ratR.mul c c)) σ', fun x l hl => BoxRot.ro_sh S a b _ (BoxTurn.t_1 a b c k hk) x σ' l hl⟩)
    io i0 M h e B ε hB hε N P E hE t t0 κ κ' κ0 κ1 hκ Sa Sa0 K' S0 g w w0 hw S00 (R2aAbs.leq ratR ratO _ _ hSa.symm) er her g2 hg hS hb
  refine ⟨σ, fun z hn a1 => ?_⟩
  have tu := BoxTurn.turned S v0 v1 v2 v3 h0 h1 h2 h3 a b c k hk Y (fe (T.b + S.b) (xv h e (T.b + S.b) z))
  have al : ∀ l, ratO.le (ratR.mul (fe (T.b + S.b) (xv h e (T.b + S.b) z) l) (fe (T.b + S.b) (xv h e (T.b + S.b) z) l)) (ratR.mul t t) :=
    ActLow.fe_b (ratR.mul t t) (TwistGap.sq0 ratR ratO t) (T.b + S.b) (xv h e (T.b + S.b) z) (fun l hl =>
      ratO.le_trans _ _ _ (ModeSum.su_one (T.b + S.b) (fun l => ratR.mul (fe (T.b + S.b) (xv h e (T.b + S.b) z) l) (fe (T.b + S.b) (xv h e (T.b + S.b) z) l)) (fun m _ => TwistGap.sq0 ratR ratO _) l hl) hn)
  have q : Fa io M h e (N + 1) (fun x => Ad i j (gp S x Y)) K' (T.b + S.b) z = Fa io M h e (N + 1) (fun x => BoxLow.Ac S v0 v1 v2 v3 (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y) (Ro S a b (ratR.mul k (ratR.mul c c)) x)) K' (T.b + S.b) z := by
    unfold ActLow.Fa
    dsimp only
    rw [tu]
  rw [q]
  exact m z (CellUp.ro_t S a b c k hk _ t hn (fun l _ => al l)) (by
    rw [tu] at a1
    exact a1)

include hk h0 h1 h2 h3 in
/-- **the grid sum through the configuration** -/
theorem one (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h e : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (P : T4 B ε (N + 1))
    (μ : Q) (μ0 : ratO.le ratR.zero μ) (E' : PD (T.b + S.b)) (hE' : Is (T.b + S.b) E' (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ))
    (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (fun f => FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro S a b (ratR.mul k (ratR.mul c c)) f)))
    (Y : Nat × Bx i j → H4 Q) (uY : ∀ l, TwistGap.qn ratR (Y l) = ratR.one) (s : Q)
    (hs : ∀ l, Nb ratR ratO (m1 ratR (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y l)) s)
    (t : Q) (t0 : ratO.le ratR.zero t) (κ κ' : Q) (κ0 : ratO.le ratR.zero κ) (κ1 : ratO.le ratR.zero κ') (hκ : ratR.mul κ κ' = ratR.one) (Sa : Q) (Sa0 : ratO.le ratR.zero Sa)
    (K' S0 g w : Q) (w0 : ratO.le ratR.zero w) (hw : ratR.mul (cN ratR (M + 1)) w = ratR.one) (hSa : S0 = ratR.mul (lam io M) Sa)
    (er : Q) (her : er = ratR.mul (lam io M) (ratR.add (ratR.add (ratR.mul κ Sa) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t s) (et t s))))) (ratR.mul μ (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul t t)))))
    (g2 : ratO.le (ratR.add (ratR.mul w (ratR.add S0 er)) (ratR.mul w (ratR.add S0 er))) ratR.one) (hg : ratO.le (ratR.mul w (ratR.mul (ratR.add S0 er) (ratR.add S0 er))) g)
    (hS : ratO.le S0 K') (hb : ratO.le (ratR.add (ratR.add K' er) (ratR.add g g)) B)
    (er0 : ratO.le ratR.zero er) (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K')
    (G : Nat) (X : Q) (hX : ∀ x, x < G → ratO.le (ratR.mul (ratR.add e (ratR.mul (cN ratR x) h)) (ratR.add e (ratR.mul (cN ratR x) h))) X) (ht : ratO.le (ratR.mul (cN ratR (T.b + S.b)) X) (ratR.mul t t)) :
    ∃ σ : Nat → Q, ratO.le (JJ (J1 G) (T.b + S.b) (Fa io M h e (N + 1) (fun x => Ad i j (gp S x Y)) K' (T.b + S.b)))
      (ratR.add (ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (JJ (J1 G) (T.b + S.b) (Wi io M h e (pvs (T.b + S.b) E) (as h e σ (T.b + S.b) E) (T.b + S.b))))
        (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 G) (T.b + S.b) (fun _ => ratR.one)))) := by
  obtain ⟨σ, m⟩ := cell S a b c k hk v0 v1 v2 v3 h0 h1 h2 h3 io i0 M h e B ε hB hε N P μ μ0 E' hE' E hE Y uY s hs t t0 κ κ' κ0 κ1 hκ Sa Sa0 K' S0 g w w0 hw hSa er her g2 hg hS hb
  refine ⟨σ, ?_⟩
  have l0 : ratO.le ratR.zero (lam io M) := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO CellGrid.o1 (M + 1)) i0
  have S00 : ratO.le ratR.zero S0 := by
    rw [hSa]
    exact ratO.mul_nonneg _ _ l0 Sa0
  have K0 := ratO.le_trans _ _ _ S00 hS
  have g0 : ratO.le ratR.zero g := ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ w0 (TwistGap.sq0 ratR ratO (ratR.add S0 er))) hg
  have Q0 := qa_nn M ε N hε (T.b + S.b) (ratR.add K' er) g (nn_add ratR ratO _ _ K0 er0) g0
  have r0 : ratO.le ratR.zero (ex (N + 1) (ratR.add K' (ratR.neg S0))) := ex_nn (N + 1) _ (to_sub ratR ratO _ _ hS)
  rw [← jj_sc (J1 G) (mo G) (sc G), ← jj_sc (J1 G) (mo G) (sc G), ← jj_ad]
  refine CellGrid.jj_lt G _ _ _ (fun z hz => ?_)
  have QW := ratO.mul_nonneg _ _ Q0 (wi_nn io M h e (pvs (T.b + S.b) E) (as h e σ (T.b + S.b) E) (T.b + S.b) z)
  cases ratO.le_total (Ad i j (gp S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) Y)) Sa with
  | inl l =>
    refine ratO.le_trans _ _ _ (m z (ratO.le_trans _ _ _ (CellGrid.size G h e X hX (T.b + S.b) z hz) ht) l) (of_cert ratR ratO _ _ _ r0 ?_)
    generalize ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Wi io M h e (pvs (T.b + S.b) E) (as h e σ (T.b + S.b) E) (T.b + S.b) z) = x1
    generalize ex (N + 1) (ratR.add K' (ratR.neg S0)) = x2
    lib_ring
  | inr l =>
    refine ratO.le_trans _ _ _ (CellGrid.big S io M h e N Y uY K' S0 i0 hK z (by
      rw [hSa]
      exact ExpProdTail.mul_le_l ratR ratO _ l0 l)) (of_cert ratR ratO _ _ _ QW ?_)
    generalize ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Wi io M h e (pvs (T.b + S.b) E) (as h e σ (T.b + S.b) E) (T.b + S.b) z) = x1
    generalize ex (N + 1) (ratR.add K' (ratR.neg S0)) = x2
    lib_ring
end

end CellCurv
#print axioms CellCurv.cell
#print axioms CellCurv.one
