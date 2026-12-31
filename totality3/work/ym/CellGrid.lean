/-
  ym/CellGrid — T45, CL1-b3 (Band0, region of BandP, step 47m-15cw): **the grid sum of the Boltzmann weight through one configuration, from above**.
    Al jj_lt   sums over the grid see the points with indices below G only
    size       |x|² ≤ n X² at these points if every coordinate is at most X
    ad_t       the action of a configuration of unit quaternions is at most 4 times the number of the plaquettes
    one        **for a configuration Y in the cell: Σ_x E(K' − λ action) ≤ Q Σ_x Wi + E(K' − S₀) Σ_x 1**
    none       if the action is at least S₀ / λ at every point of the grid, the sum is at most E(K' − S₀) Σ_x 1
  So the points of large action need no geometry.  A configuration which is in no cell and has a point of small action is not treated here (all holonomies near the center);
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellUp
import ym.TrunStep

namespace CellGrid

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open HalfOb TreeAll
open AxOne hiding ex
open FreeLnk GridBox
open TorCurl (tt n2 pm)
open PlaqMove (Nb)
open CurlMove (m1 plq)
open SU2Char (cN)
open PivAdd (PD pd Vc)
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
open BoxTurn (yt gp Ad df1 hw)
open BoxSee (ce)
open BoxPlq (PL D6 lb)
open BoxAt (nB)

theorem o1 : ratO.le ratR.zero ratR.one := GaussPos.one_nn ratR ratO

/-! ## points of the grid -/

/-- all indices are below G -/
def Al (G : Nat) : (n : Nat) → Vn Nat n → Prop
  | 0, _ => True
  | n + 1, z => z.1 < G ∧ Al G n z.2

/-- **the sum sees these points only** -/
theorem jj_lt (G : Nat) : ∀ (n : Nat) (f g : Vn Nat n → Q), (∀ z, Al G n z → ratO.le (f z) (g z)) → ratO.le (JJ (J1 G) n f) (JJ (J1 G) n g)
  | 0, _, _, k => k () True.intro
  | n + 1, _, _, k => jj_lt G n _ _ (fun r hr => GridCmp.sN_mo ratR ratO _ _ G (fun x hx => k (x, r) ⟨hx, hr⟩))

theorem su_cg : ∀ (n : Nat) (f g : Nat → Q), (∀ l, l < n → f l = g l) → su n f = su n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show ratR.add (f n) (su n f) = ratR.add (g n) (su n g)
    rw [h n (Nat.lt_succ_self n), su_cg n f g (fun l hl => h l (Nat.lt_succ_of_lt hl))]

/-- **the length of a point** -/
theorem size (G : Nat) (h e X : Q) (hX : ∀ x, x < G → ratO.le (ratR.mul (ratR.add e (ratR.mul (cN ratR x) h)) (ratR.add e (ratR.mul (cN ratR x) h))) X) :
    ∀ n z, Al G n z → ratO.le (su n (fun l => ratR.mul (fe n (xv h e n z) l) (fe n (xv h e n z) l))) (ratR.mul (cN ratR n) X)
  | 0, _, _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul ratR.zero X
    lib_ring)
  | n + 1, z, hz => by
    have a := size G h e X hX n z.2 hz.2
    have b := hX z.1 hz.1
    have e1 : su n (fun l => ratR.mul (fe (n + 1) (xv h e (n + 1) z) l) (fe (n + 1) (xv h e (n + 1) z) l)) = su n (fun l => ratR.mul (fe n (xv h e n z.2) l) (fe n (xv h e n z.2) l)) :=
      su_cg n _ _ (fun l hl => by
        have q : fe (n + 1) (xv h e (n + 1) z) l = fe n (xv h e n z.2) l := PivFun.fe_lt n (xv h e (n + 1) z) l hl
        show ratR.mul (fe (n + 1) (xv h e (n + 1) z) l) (fe (n + 1) (xv h e (n + 1) z) l) = _
        rw [q])
    have e2 : fe (n + 1) (xv h e (n + 1) z) n = ratR.add e (ratR.mul (cN ratR z.1) h) := PivFun.fe_eq n (xv h e (n + 1) z)
    show ratO.le (ratR.add (ratR.mul (fe (n + 1) (xv h e (n + 1) z) n) (fe (n + 1) (xv h e (n + 1) z) n)) (su n (fun l => ratR.mul (fe (n + 1) (xv h e (n + 1) z) l) (fe (n + 1) (xv h e (n + 1) z) l)))) (ratR.mul (ratR.add ratR.one (cN ratR n)) X)
    rw [e1, e2]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) ?_
    generalize su n (fun l => ratR.mul (fe n (xv h e n z.2) l) (fe n (xv h e n z.2) l)) = x1
    generalize ratR.mul (ratR.add e (ratR.mul (cN ratR z.1) h)) (ratR.add e (ratR.mul (cN ratR z.1) h)) = x2
    generalize cN ratR n = x3
    lib_ring

/-! ## the action is bounded -/

section
variable {i j : Nat}

theorem ad_t (L : Nat × Bx i j → H4 Q) (u : ∀ l, TwistGap.qn ratR (L l) = ratR.one) : ratO.le (Ad i j L) (ratR.mul (nP i j) q4) :=
  BoxLow.sm_t _ q4 (fun q => by
    have v := BoxHol.plq_un L u q
    have a : ratO.le (ratR.neg (plq ratR L q).w) ratR.one := StepCost.re_le ratR ratO o1 (qg ratR (plq ratR L q)) ((BoxLow.qn_g _).trans v)
    have b := to_sub ratR ratO _ _ a
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b b) ?_
    unfold df1 q4
    generalize (plq ratR L q).w = w
    lib_ring) (PL (nB i j) (lb i j) D6)

variable {T : Trs i j} (S : Sg T)

/-- the moved links are unit quaternions -/
theorem gp_u (x : Nat → Q) (Y : Nat × Bx i j → H4 Q) (u : ∀ l, TwistGap.qn ratR (Y l) = ratR.one) (l : Nat × Bx i j) : TwistGap.qn ratR (gp S x Y l) = ratR.one := by
  unfold gp
  rw [qn_mul, CayLink.cy_un ratR _ _ (mul_invQ _ (BoxLow.sv_pos _).2), u l, ratR.one_mul]

section
variable (io : Q) (M : Nat) (h e : Q) (N G : Nat) (Y : Nat × Bx i j → H4 Q) (uY : ∀ l, TwistGap.qn ratR (Y l) = ratR.one) (K' S0 : Q)

include uY in
/-- one point of large action -/
theorem big (i0 : ratO.le ratR.zero io) (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K') (z : Vn Nat (T.b + S.b))
    (a : ratO.le S0 (ratR.mul (lam io M) (Ad i j (gp S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) Y)))) :
    ratO.le (Fa io M h e (N + 1) (fun x => Ad i j (gp S x Y)) K' (T.b + S.b) z) (ex (N + 1) (ratR.add K' (ratR.neg S0))) := by
  have l0 : ratO.le ratR.zero (lam io M) := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO o1 (M + 1)) i0
  have b := ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 (ad_t _ (gp_u S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) Y uY))) hK
  unfold Fa
  dsimp only
  generalize ratR.mul (lam io M) (Ad i j (gp S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) Y)) = A at a b ⊢
  exact TrunStep.ex_mo (N + 1) _ _ (to_sub ratR ratO _ _ b) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) (by lib_ring))

include uY in
/-- **no point of small action** -/
theorem none (i0 : ratO.le ratR.zero io) (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K')
    (H : ∀ z, Al G (T.b + S.b) z → ratO.le S0 (ratR.mul (lam io M) (Ad i j (gp S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) Y)))) :
    ratO.le (JJ (J1 G) (T.b + S.b) (Fa io M h e (N + 1) (fun x => Ad i j (gp S x Y)) K' (T.b + S.b))) (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 G) (T.b + S.b) (fun _ => ratR.one))) := by
  rw [← jj_sc (J1 G) (mo G) (sc G) (ex (N + 1) (ratR.add K' (ratR.neg S0))) (T.b + S.b) (fun _ => ratR.one)]
  refine jj_lt G _ _ _ (fun z hz => ?_)
  have q := big S io M h e N Y uY K' S0 i0 hK z (H z hz)
  show ratO.le _ (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) ratR.one)
  rw [ratR.mul_comm, ratR.one_mul]
  exact q
end

variable (a b c k : Q) (hk : ratR.mul k (TwistGap.qn ratR (⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ : H4 Q)) = ratR.one)
  (v0 v1 v2 v3 : Q × Q) (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)

include hk h0 h1 h2 h3 in
/-- **the grid sum through a configuration of the cell** -/
theorem one (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h e : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (P : T4 B ε (N + 1))
    (μ : Q) (μ0 : ratO.le ratR.zero μ) (E' : PD (T.b + S.b)) (hE' : Is (T.b + S.b) E' (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ))
    (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (fun f => FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro S a b (ratR.mul k (ratR.mul c c)) f)))
    (Y : Nat × Bx i j → H4 Q) (uY : ∀ l, TwistGap.qn ratR (Y l) = ratR.one) (hT : ∀ d z, Tz T d z → Y (d, z) = qo ratR) (s : Q) (s0 : ratO.le ratR.zero s)
    (hs : ∀ l, Nb ratR ratO (m1 ratR (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y l)) s)
    (t : Q) (t0 : ratO.le ratR.zero t) (K' S0 g w : Q) (w0 : ratO.le ratR.zero w) (hw : ratR.mul (cN ratR (M + 1)) w = ratR.one) (S00 : ratO.le ratR.zero S0)
    (er : Q) (her : er = ratR.mul (lam io M) (ratR.add (ratR.mul (nP i j) (BoxNear.ee ratR t s)) (ratR.mul μ (BoxUp.r2 T S t s))))
    (g2 : ratO.le (ratR.add (ratR.mul w (ratR.add S0 er)) (ratR.mul w (ratR.add S0 er))) ratR.one) (hg : ratO.le (ratR.mul w (ratR.mul (ratR.add S0 er) (ratR.add S0 er))) g)
    (hS : ratO.le S0 K') (hb : ratO.le (ratR.add (ratR.add K' er) (ratR.add g g)) B)
    (er0 : ratO.le ratR.zero er) (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K')
    (G : Nat) (X : Q) (hX : ∀ x, x < G → ratO.le (ratR.mul (ratR.add e (ratR.mul (cN ratR x) h)) (ratR.add e (ratR.mul (cN ratR x) h))) X) (ht : ratO.le (ratR.mul (cN ratR (T.b + S.b)) X) (ratR.mul t t)) :
    ratO.le (JJ (J1 G) (T.b + S.b) (Fa io M h e (N + 1) (fun x => Ad i j (gp S x Y)) K' (T.b + S.b)))
      (ratR.add (ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g)
          (JJ (J1 G) (T.b + S.b) (Wi io M h e (pvs (T.b + S.b) E) (as h e (ce S v0 v1 v2 v3 a b c k (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y)) (T.b + S.b) E) (T.b + S.b))))
        (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 G) (T.b + S.b) (fun _ => ratR.one)))) := by
  have K0 := ratO.le_trans _ _ _ S00 hS
  have g0 : ratO.le ratR.zero g := ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ w0 (TwistGap.sq0 ratR ratO (ratR.add S0 er))) hg
  have Q0 := qa_nn M ε N hε (T.b + S.b) (ratR.add K' er) g (nn_add ratR ratO _ _ K0 er0) g0
  have r0 : ratO.le ratR.zero (ex (N + 1) (ratR.add K' (ratR.neg S0))) := ex_nn (N + 1) _ (to_sub ratR ratO _ _ hS)
  rw [← jj_sc (J1 G) (mo G) (sc G), ← jj_sc (J1 G) (mo G) (sc G), ← jj_ad]
  refine jj_lt G _ _ _ (fun z hz => ?_)
  have W0 := wi_nn io M h e (pvs (T.b + S.b) E) (as h e (ce S v0 v1 v2 v3 a b c k (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y)) (T.b + S.b) E) (T.b + S.b) z
  have QW := ratO.mul_nonneg _ _ Q0 W0
  cases ratO.le_total (ratR.mul (lam io M) (Ad i j (gp S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) Y))) S0 with
  | inl l =>
    have q := CellUp.cell S a b c k hk v0 v1 v2 v3 h0 h1 h2 h3 io i0 M h e B ε hB hε N P μ μ0 E' hE' E hE Y uY hT s s0 hs t t0 K' S0 g w w0 hw S00 er her g2 hg hS hb z
      (ratO.le_trans _ _ _ (size G h e X hX (T.b + S.b) z hz) ht) l
    refine ratO.le_trans _ _ _ q (of_cert ratR ratO _ _ _ r0 ?_)
    generalize ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Wi io M h e (pvs (T.b + S.b) E) (as h e (ce S v0 v1 v2 v3 a b c k (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y)) (T.b + S.b) E) (T.b + S.b) z) = x1
    generalize ex (N + 1) (ratR.add K' (ratR.neg S0)) = x2
    lib_ring
  | inr l =>
    have q := big S io M h e N Y uY K' S0 i0 hK z l
    refine ratO.le_trans _ _ _ q (of_cert ratR ratO _ _ _ QW ?_)
    generalize ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Wi io M h e (pvs (T.b + S.b) E) (as h e (ce S v0 v1 v2 v3 a b c k (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y)) (T.b + S.b) E) (T.b + S.b) z) = x1
    generalize ex (N + 1) (ratR.add K' (ratR.neg S0)) = x2
    lib_ring
end

end CellGrid
#print axioms CellGrid.o1
#print axioms CellGrid.jj_lt
#print axioms CellGrid.su_cg
#print axioms CellGrid.size
#print axioms CellGrid.ad_t
#print axioms CellGrid.gp_u
#print axioms CellGrid.big
#print axioms CellGrid.none
#print axioms CellGrid.one
