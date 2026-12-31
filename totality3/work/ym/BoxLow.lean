/-
  ym/BoxLow — T45, CL1-b3 (Band0, region of BandP, step 47m-15ce): **the grid sum of the Boltzmann weight of the box, from below by the Gaussian sum**.
    d4       the defect 2 (1 − re P) of a plaquette of unit quaternions is at most 4
    sh_n     the shift of ym/GridBox given by a configuration within s of the base is at most s at every number
    wt       the factor 1 / (1 + |v|²) which makes the moved links unit quaternions
    act_t    the action at any point of the grid is at most 4 times the number of the plaquettes
    low      ym/ActLow for the action of the box: **E(K) Σ Wi ≤ c^(b(M+1)+1) Σ_x E(K' − λ A(x))**, A(x) the sum over the plaquettes at the configuration moved by x,
             if K + λ #P e(t, s) ≤ K' and 4 λ #P ≤ K'
  This is the bound Dd of ym/CellDbl for one configuration y in the cell, for grid sums.  The base has a commuting holonomy; the twists are arbitrary points of the circle.
  The average over y and the bound from above are not treated here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ActLow
import ym.PivRan

namespace BoxLow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open SU2Char (cN)
open PivAdd (PD pd)
open PivFun (Is su)
open BoxPiv (pick pick_t pick_f)
open TorCurl (pm pc n2 tt)
open BoxAt (nB tB')
open BoxPlq (PL D6 lb)
open GaussSum (sm)
open PlaqQuad (dfp)
open CayLink (sv cy)
open TreeAll FreeLnk AxOne GridBox
open CellDbl (pvs)
open PivGau (Vn JJ)
open PivGrid (J1 Wi)
open ExpGain (ex)
open TreeExp (T4 cp)
open ActLow (as Fa lam)

theorem r1 : ratO.le ratR.zero ratR.one := RootLow.o1

theorem qn_g (q : H4 Q) : qn ratR (qg ratR q) = qn ratR q := by
  cases q with | mk a v =>
  cases v
  dsimp only [qn, qg, TwistGap.nr, TwistGap.dot, ng]
  lib_ring

/-- the number 4 -/
def q4 : Q := ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)

/-- **the defect is at most 4** -/
theorem d4 {A : Type} (x g : A → H4 Q) (ux : ∀ l, qn ratR (x l) = ratR.one) (ug : ∀ l, qn ratR (g l) = ratR.one) (q : A × A × A × A) : ratO.le (dfp ratR x g q) q4 := by
  have u : qn ratR (plq ratR (FlatStep.mv ratR x g) q) = ratR.one := PlaqBack.plq_un ratR _ (fun l => un_mul ratR _ _ (ux l) (ug l)) q
  have a : ratO.le (ratR.neg (plq ratR (FlatStep.mv ratR x g) q).w) ratR.one := StepCost.re_le ratR ratO r1 (qg ratR (plq ratR (FlatStep.mv ratR x g) q)) ((qn_g _).trans u)
  have b := to_sub ratR ratO _ _ a
  show ratO.le (ratR.add (ratR.add ratR.one (ratR.neg (plq ratR (FlatStep.mv ratR x g) q).w)) (ratR.add ratR.one (ratR.neg (plq ratR (FlatStep.mv ratR x g) q).w))) q4
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b b) ?_
  generalize (plq ratR (FlatStep.mv ratR x g) q).w = w
  unfold q4
  lib_ring

theorem sm_t {A : Type} (f : A → Q) (c : Q) (h : ∀ a, ratO.le (f a) c) : ∀ P : List A, ratO.le (sm ratR f P) (ratR.mul (cN ratR P.length) c)
  | [] => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul ratR.zero c
    lib_ring)
  | a :: P => by
    show ratO.le (ratR.add (f a) (sm ratR f P)) (ratR.mul (ratR.add ratR.one (cN ratR P.length)) c)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (h a)) (to_sub ratR ratO _ _ (sm_t f c h P))) ?_
    generalize cN ratR P.length = n
    lib_ring

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (v0 v1 v2 v3 : Q × Q)

/-- the size of the vector part -/
theorem v_n (y : H4 Q) (s : Q) (h : Nb ratR ratO (m1 ratR y) s) : ratO.le (ratR.add (n2 ratR (y.v.x, y.v.y)) (ratR.mul y.v.z y.v.z)) (ratR.mul s s) := by
  refine ratO.le_trans _ _ _ ?_ h.2
  refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO (ratR.add y.w (ratR.neg ratR.one))) ?_
  cases y with | mk a v =>
  cases v
  dsimp only [qn, m1, qa, qg, qo, TwistGap.nr, TwistGap.dot, ad, ng, n2]
  lib_ring

/-- one number of a pair -/
theorem mk_n {Z : Type} (g : Z → Q × Q) (c : Q) (h : ∀ z, ratO.le (n2 ratR (g z)) c) : ∀ k : Sum Z Z, ratO.le (ratR.mul (BoxPlq.mk g k) (BoxPlq.mk g k)) c
  | Sum.inl z => by
    refine ratO.le_trans _ _ _ ?_ (h z)
    show ratO.le (ratR.mul (g z).1 (g z).1) (n2 ratR (g z))
    generalize g z = p
    refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO p.2) ?_
    dsimp only [n2]
    lib_ring
  | Sum.inr z => by
    refine ratO.le_trans _ _ _ ?_ (h z)
    show ratO.le (ratR.mul (g z).2 (g z).2) (n2 ratR (g z))
    generalize g z = p
    refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO p.1) ?_
    dsimp only [n2]
    lib_ring

/-- **the size of the shift** -/
theorem sh_n (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one) (y : Nat × Bx i j → H4 Q) (s : Q) (hs : ∀ a, Nb ratR ratO (m1 ratR (y a)) s) (l : Nat) :
    ratO.le (ratR.mul (sh S v0 v1 v2 v3 y l) (sh S v0 v1 v2 v3 y l)) (ratR.mul s s) := by
  cases Nat.lt_or_ge l T.b with
  | inl q =>
    have e : sh S v0 v1 v2 v3 y l = sy T (tB' i v0 j v1 v2 v3) y l := pick_t _ _ q _
    rw [e]
    unfold sy nb
    generalize SiteOrd.Kr T.v T.κ (T.t2 (T.v + T.v + l)) = k
    generalize T.t1 (T.v + T.v + l) = d
    have key : ∀ z, ratO.le (n2 ratR (pm ratR (pm ratR (tB' i v0 j v1 v2 v3 d z) (tB' i v0 j v1 v2 v3 d z)) ((y (d, z)).v.x, (y (d, z)).v.y))) (ratR.mul s s) := fun z => by
      rw [n2_m, n2_m, BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 d z, ratR.one_mul, ratR.one_mul]
      refine ratO.le_trans _ _ _ ?_ (v_n (y (d, z)) s (hs _))
      refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO (y (d, z)).v.z) ?_
      generalize n2 ratR ((y (d, z)).v.x, (y (d, z)).v.y) = a
      generalize (y (d, z)).v.z = b
      lib_ring
    exact mk_n _ _ key k
  | inr q =>
    have e : sh S v0 v1 v2 v3 y l = n1 S (fun a => (y a).v.z) (l - T.b) := pick_f _ _ (Nat.not_lt_of_ge q) _
    rw [e]
    unfold n1
    generalize (S.t1 (T.v + (l - T.b)), T.κ (S.t2 (T.v + (l - T.b)))) = a
    refine ratO.le_trans _ _ _ ?_ (v_n (y a) s (hs a))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO (y a).v.x) (TwistGap.sq0 ratR ratO (y a).v.y)) ?_
    dsimp only [n2]
    generalize (y a).v.x = p1
    generalize (y a).v.y = p2
    generalize (y a).v.z = p3
    lib_ring

theorem sv_pos (v : V3 Q) : Pos ratR ratO (sv ratR v) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (nr0 ratR ratO v) (by
  unfold sv
  generalize TwistGap.nr ratR v = a
  lib_ring))

/-- the factor of the moved links -/
def wt (x : Nat → Q) (a : Nat × Bx i j) : Q := invQ (sv ratR (GridBox.mv S v0 v1 v2 v3 x a))

theorem wt_1 (x : Nat → Q) (a : Nat × Bx i j) : ratR.mul (sv ratR (GridBox.mv S v0 v1 v2 v3 x a)) (wt S v0 v1 v2 v3 x a) = ratR.one := mul_invQ _ (sv_pos _).2
theorem wt_0 (x : Nat → Q) (a : Nat × Bx i j) : ratO.le ratR.zero (wt S v0 v1 v2 v3 x a) := (SphPos.inv_pos _ (sv_pos _)).1

/-- **the action at the configuration moved by x** -/
def Ac (y : Nat × Bx i j → H4 Q) (x : Nat → Q) : Q :=
  sm ratR (dfp ratR (fun a => tt ratR (tB' i v0 j v1 v2 v3 a.1 a.2)) (BoxNear.gg ratR (GridBox.mv S v0 v1 v2 v3 x) (wt S v0 v1 v2 v3 x) y)) (PL (nB i j) (lb i j) D6)

/-- the number of the plaquettes -/
def nP (i j : Nat) : Q := cN ratR (PL (nB i j) (lb i j) D6).length

/-- the action is bounded -/
theorem act_t (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one) (y : Nat × Bx i j → H4 Q) (u : ∀ a, qn ratR (y a) = ratR.one) (x : Nat → Q) :
    ratO.le (Ac S v0 v1 v2 v3 y x) (ratR.mul (nP i j) q4) :=
  by
  have e1 : ∀ a : Nat × Bx i j, qn ratR (tt ratR (tB' i v0 j v1 v2 v3 a.1 a.2)) = ratR.one := fun a => (TorCurl.tt_u ratR _).trans (BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 a.1 a.2)
  have e2 : ∀ a : Nat × Bx i j, qn ratR (BoxNear.gg ratR (GridBox.mv S v0 v1 v2 v3 x) (wt S v0 v1 v2 v3 x) y a) = ratR.one := fun a => by
    show qn ratR (qm ratR (cy ratR (GridBox.mv S v0 v1 v2 v3 x a) (wt S v0 v1 v2 v3 x a)) (y a)) = ratR.one
    rw [qn_mul, CayLink.cy_un ratR _ _ (wt_1 S v0 v1 v2 v3 x a), u a, ratR.one_mul]
  unfold Ac nP
  generalize PL (nB i j) (lb i j) D6 = P
  generalize BoxNear.gg ratR (GridBox.mv S v0 v1 v2 v3 x) (wt S v0 v1 v2 v3 x) y = g at e2 ⊢
  exact sm_t _ q4 (fun q => d4 _ g e1 e2 q) P
end

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (v0 v1 v2 v3 : Q × Q)

/-- **the Boltzmann weight of the box on the grid from below** -/
theorem low (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one) (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h c : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (R : T4 B ε N) (G : Nat)
    (μ : Q) (μ0 : ratO.le ratR.zero μ) (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ))
    (y : Nat × Bx i j → H4 Q) (y1 : ∀ d z, Tz T d z → (y (d, z)).v = ⟨ratR.zero, ratR.zero, ratR.zero⟩) (u : ∀ a, qn ratR (y a) = ratR.one) (s : Q) (s0 : ratO.le ratR.zero s) (hs : ∀ a, Nb ratR ratO (m1 ratR (y a)) s)
    (t X : Q) (t0 : ratO.le ratR.zero t) (X0 : ratO.le ratR.zero X) (hX : ∀ a : Q, ratO.le (ratR.mul (ratR.mul io μ) a) (cN ratR (T.b + S.b)) → ratO.le a X) (ht : ratO.le (ratR.add (ratR.add X X) (ratR.add (ratR.mul s s) (ratR.mul s s))) (ratR.mul t t))
    (K K' : Q) (hK : ratO.le (ratR.mul (cN ratR (M + 1)) (cN ratR (T.b + S.b))) K) (hKB : ratO.le K B) (hr : ratO.le (ratR.add K (ratR.mul (lam io M) (ratR.mul (nP i j) (BoxNear.ee ratR t s)))) K')
    (ha : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K') :
    ratO.le (ratR.mul (ex N K) (JJ (J1 G) (T.b + S.b) (Wi io M h c (pvs (T.b + S.b) E) (as h c (sh S v0 v1 v2 v3 y) (T.b + S.b) E) (T.b + S.b))))
      (ratR.mul (ratR.mul (cp ε ((T.b + S.b) * (M + 1) + 1)) ratR.one) (JJ (J1 G) (T.b + S.b) (Fa io M h c N (Ac S v0 v1 v2 v3 y) K' (T.b + S.b)))) := by
  have l0 : ratO.le ratR.zero (lam io M) := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO r1 (M + 1)) i0
  refine ActLow.low io i0 M h c B ε hB hε N R (T.b + S.b) G E _ (F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3)) hE μ μ0 (fun f => GridBox.mass S _ _ _ _ μ f) (PivRan.f0_nn S _ _ _ _)
    (sh S v0 v1 v2 v3 y) (ratR.mul s s) X (ratR.mul t t) (sh_n S v0 v1 v2 v3 h0 h1 h2 h3 y s hs) X0 (TwistGap.sq0 ratR ratO t) hX ht (Ac S v0 v1 v2 v3 y) (ratR.mul (nP i j) (BoxNear.ee ratR t s)) K K' (fun x hx => ?_) hK hKB hr
    (fun x => ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 (act_t S v0 v1 v2 v3 h0 h1 h2 h3 y u x)) ha)
  have a := (GridBox.act S v0 v1 v2 v3 h0 h1 h2 h3 x t t0 hx (wt S v0 v1 v2 v3 x) (wt_1 S v0 v1 v2 v3 x) (wt_0 S v0 v1 v2 v3 x) y y1 s u hs s0).1
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) ?_
  show ratR.add (ratR.add (F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (fun l => ratR.add (x l) (sh S v0 v1 v2 v3 y l))) (ratR.mul (nP i j) (BoxNear.ee ratR t s))) (ratR.neg (Ac S v0 v1 v2 v3 y x))
    = ratR.add (ratR.mul (nP i j) (BoxNear.ee ratR t s)) (ratR.neg (ratR.add (Ac S v0 v1 v2 v3 y x) (ratR.neg (F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (fun l => ratR.add (x l) (sh S v0 v1 v2 v3 y l))))))
  generalize F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (fun l => ratR.add (x l) (sh S v0 v1 v2 v3 y l)) = x1
  generalize Ac S v0 v1 v2 v3 y x = x2
  generalize ratR.mul (nP i j) (BoxNear.ee ratR t s) = x3
  lib_ring
end

end BoxLow
#print axioms BoxLow.r1
#print axioms BoxLow.qn_g
#print axioms BoxLow.d4
#print axioms BoxLow.sm_t
#print axioms BoxLow.v_n
#print axioms BoxLow.sh_n
#print axioms BoxLow.sv_pos
#print axioms BoxLow.wt_1
#print axioms BoxLow.wt_0
#print axioms BoxLow.act_t
#print axioms BoxLow.low
#print axioms BoxLow.mk_n
