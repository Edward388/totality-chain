/-
  ym/OwnKey — T45, CL1-b3 (Band0, region of BandP, step 47m-15er): **the number of a configuration, read at the configuration itself**.
  In ym/SmallPt the number is read at a point of the grid near the configuration.  With the weighted averages of ym/WtLoss that is not needed:
    pk ko   the test λ A(y) ≤ S₀ and the number of the four holonomies of y
    far     **a configuration which fails the test has weight at most E(K' − S₀)**
    near    **two configurations with the same number are close at every link**, and so in the near range of ym/CellRat
    links   a configuration is close to a at every link, or the function of the cell of a is at most δ₁ there
    cell    **the configurations close to a are within σ of 1, seen from one turned base**
  The numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SmallPt
import ym.CellHit
import ym.BasePlain
import ym.CellRat
import ym.ShiftSz

namespace OwnKey

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open AxOne hiding ex
open FreeLnk
open GridBox hiding mv
open GaugeNear (di)
open CurlMove (m1)
open PlaqMove (Nb)
open SliceGp (Cf cfG)
open CayLink (cy sv)
open SU2Char (cN)
open PivFun (fe)
open PivGau (Vn JJ)
open PivGrid (J1)
open ExpGain (ex)
open ActLow (Fa lam)
open ExpWei (xv)
open BoxTurn (gp Ad hw yt)
open BoxHol (cl Ho Rg)
open CellGrid (Al)
open GridCfg (yc tv fw pts gx rl)
open BaseAny (Sm c1 c2)
open TorBase (Bd)
open TorCurl (n2)

open SliceGp (vl vl_un)
open BmpMean (gf zi)
open GridCfg (nu ty ty_2 d4_l)
open LinkIntegral (pwR)

theorem ad4 (u : Q) (u0 : ratO.le ratR.zero u) : ratO.le ratR.zero (ratR.add (ratR.add u u) (ratR.add u u)) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ u0 u0) (nn_add ratR ratO _ _ u0 u0)

/-- the coordinates of a link near 1 -/
theorem cds (q : H4 Q) (v D : Q) (v0 : ratO.le ratR.zero v) (h : ratO.le (TwistGap.qn ratR (m1 ratR q)) D) (hv : ratO.le D (ratR.mul v v)) (h1 : ratO.le D ratR.one) :
    ratO.le ratR.zero q.w ∧ RatPick.Nx v q.v.x ∧ RatPick.Nx v q.v.y ∧ RatPick.Nx v q.v.z := by
  cases q with | mk w p =>
  cases p with | mk x y z =>
  have H := to_sub ratR ratO _ _ h
  have V := to_sub ratR ratO _ _ hv
  have O := to_sub ratR ratO _ _ h1
  have sw := TwistGap.sq0 ratR ratO (ratR.add w (ratR.neg ratR.one))
  have sx := TwistGap.sq0 ratR ratO x
  have sy := TwistGap.sq0 ratR ratO y
  have sz := TwistGap.sq0 ratR ratO z
  have ew : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg w)) (ratR.add ratR.one (ratR.neg w))) (ratR.mul ratR.one ratR.one) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ H O) (nn_add ratR ratO _ _ sx (nn_add ratR ratO _ _ sy sz))) ?_
    dsimp only [m1, qo, qa, qg, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring
  have ex : ratO.le (ratR.mul x x) (ratR.mul v v) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ H V) (nn_add ratR ratO _ _ sw (nn_add ratR ratO _ _ sy sz))) ?_
    dsimp only [m1, qo, qa, qg, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring
  have ey : ratO.le (ratR.mul y y) (ratR.mul v v) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ H V) (nn_add ratR ratO _ _ sw (nn_add ratR ratO _ _ sx sz))) ?_
    dsimp only [m1, qo, qa, qg, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring
  have ez : ratO.le (ratR.mul z z) (ratR.mul v v) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ H V) (nn_add ratR ratO _ _ sw (nn_add ratR ratO _ _ sx sy))) ?_
    dsimp only [m1, qo, qa, qg, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring
  have aw := ShiftSz.ab _ _ RootLow.o1 ew
  have ax := ShiftSz.ab x v v0 ex
  have ay := ShiftSz.ab y v v0 ey
  have az := ShiftSz.ab z v v0 ez
  refine ⟨of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ aw.1) ?_, ⟨ax.2, ax.1⟩, ⟨ay.2, ay.1⟩, ⟨az.2, az.1⟩⟩
  show ratR.add w (ratR.neg ratR.zero) = _
  lib_ring

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- links in a list of the free links -/
theorem lks (y a : Cf ratR S.b) (D : Q) (D0 : ratO.le ratR.zero D) (h : ∀ m, m < S.b → ratO.le (TwistGap.qn ratR (di ratR (vl ratR S.b y m) (vl ratR S.b a m))) D) (d : Nat) (z : Bx i j) (hd : d < 4) :
    ratO.le (TwistGap.qn ratR (di ratR (yc S y (d, z)) (yc S a (d, z)))) D := by
  have q0 : ∀ x : H4 Q, ratO.le (TwistGap.qn ratR (di ratR x x)) D := fun x => ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (BasePlain.di0 x)) D0
  cases Nat.lt_or_ge (S.σ ((1 + T.v) * d + T.κ' z)) T.v with
  | inl q =>
    have t := in1 S d hd z q
    rw [GridCfg.yc_t S y d z t, GridCfg.yc_t S a d z t]
    exact q0 _
  | inr q =>
    obtain ⟨m, em⟩ := BasePlain.le_ex _ _ q
    have e : ∀ y : Cf ratR S.b, yc S y (d, z) = vl ratR S.b y m := fun y => by
      refine Eq.trans (d4_l _ d hd) ?_
      show ty (fun m => vl ratR S.b y m) T.v (S.σ ((1 + T.v) * d + T.κ' z)) = _
      rw [em, ty_2]
    rw [e y, e a]
    cases Nat.lt_or_ge m S.b with
    | inl hm => exact h m hm
    | inr hm =>
      rw [ChartQuad.vl_ge S.b y m hm, ChartQuad.vl_ge S.b a m hm]
      exact q0 _

/-- **close at every link, or the function of the cell is small** -/
theorem links (k1 k2 : Nat) (u : Q) (u0 : ratO.le ratR.zero u) (hk : ratO.le ratR.one (ratR.mul (cN ratR k1) u)) (δ1 : Q) (δ0 : ratO.le ratR.zero δ1)
    (hδ : ratR.mul δ1 (pwR ratR (ratR.add ratR.one ratR.one) k2) = ratR.one) (a y : Cf ratR S.b) :
    (∀ d z, d < 4 → ratO.le (TwistGap.qn ratR (di ratR (yc S y (d, z)) (yc S a (d, z)))) (ratR.add (ratR.add u u) (ratR.add u u))) ∨ ratO.le (gf (k1 * k2) S.b a y) δ1 := by
  cases BasePlain.split S.b k1 k2 a y u u0 hk with
  | inl h =>
    exact Or.inl (fun d z hd => lks S y a _ (ad4 u u0) (fun m hm => BasePlain.back4 _ _ u _ LinkMass.hh1 (CellHit.di_w _ _ (vl_un ratR _ y m) (vl_un ratR _ a m)) (h m hm)) d z hd)
  | inr h =>
    refine Or.inr ?_
    have t := ExpProdTail.mul_le_l ratR ratO _ δ0 h
    rw [← ratR.mul_assoc, hδ, ratR.one_mul, ratR.mul_comm, ratR.one_mul] at t
    exact t

variable (io : Q) (Me : Nat) (S0 : Q) (nt ns kn : Nat)

/-- the test: the action is at most S₀ / λ -/
def pk (y : Cf ratR S.b) : Bool := LibIVTRoot.sgnQ (ratR.add S0 (ratR.neg (ratR.mul (lam io Me) (Ad i j (yc S y)))))

theorem pk_t (y : Cf ratR S.b) (k : pk S io Me S0 y = true) : ratO.le (ratR.mul (lam io Me) (Ad i j (yc S y))) S0 :=
  of_cert ratR ratO _ _ _ (TrunStep.of_nn _ (LibIVTRoot.sgnQ_t _ k)) rfl
theorem pk_f (y : Cf ratR S.b) (k : pk S io Me S0 y = false) : ratO.le S0 (ratR.mul (lam io Me) (Ad i j (yc S y))) := by
  refine of_cert ratR ratO _ _ _ (TrunStep.of_nn _ (LibIVTRoot.sgnQ_f _ k)) ?_
  generalize ratR.mul (lam io Me) (Ad i j (yc S y)) = a
  lib_ring

/-- **the number** -/
def ko (y : Cf ratR S.b) : Nat := GridKey.code (GridKey.sz (kn + kn + 1) 4) (fun d => GridKey.key kn (Ho (yc S y) nt ns d)) 4

theorem ko_lt (y : Cf ratR S.b) : ko S nt ns kn y < GridKey.sz (GridKey.sz (kn + kn + 1) 4) 4 := GridKey.code_lt _ _ 4 (fun _ _ => GridKey.key_lt kn _)

/-- **the weight where the test fails** -/
theorem far (i0 : ratO.le ratR.zero io) (K' : Q) (hK : ratO.le (ratR.mul (lam io Me) (ratR.mul (BoxLow.nP i j) BoxLow.q4)) K') (Nn : Nat) (y : Cf ratR S.b) (k : pk S io Me S0 y = false) :
    ratO.le (fw S (Nn + 1) (lam io Me) K' y) (ex (Nn + 1) (ratR.add K' (ratR.neg S0))) := by
  have l0 : ratO.le ratR.zero (lam io Me) := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO CellGrid.o1 (Me + 1)) i0
  have b := ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 (CellGrid.ad_t _ (GridCfg.yc_u S y))) hK
  have a := pk_f S io Me S0 y k
  unfold GridCfg.fw
  generalize ratR.mul (lam io Me) (Ad i j (yc S y)) = A at a b ⊢
  exact TrunStep.ex_mo (Nn + 1) _ _ (to_sub ratR ratO _ _ b) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) (by lib_ring))

variable (q : HalfOb.Pt i → Nat) (p : HalfOb.Pt j → Nat) (hq : Rg i nt q) (hp : Rg j ns p) (L : Nat) (hN : nt + 1 ≤ L) (hM : ns + 1 ≤ L)
  (s : Q) (s0 : ratO.le ratR.zero s) (hs : ∀ A : Q, ratO.le (ratR.mul (lam io Me) A) S0 → ratO.le A s)

include hs in
/-- the properties of ym/BaseAny -/
theorem sm1 (y : Cf ratR S.b) (k : pk S io Me S0 y = true) : Sm T s (yc S y) := ⟨GridCfg.yc_u S y, GridCfg.yc_t S y, hs _ (pk_t S io Me S0 y k)⟩

variable (δ : Q) (δ0 : ratO.le ratR.zero δ) (N0 : ratR.mul (cN ratR kn) (cN ratR kn) ≠ ratR.zero) (hδ : ratO.le (cN ratR 4) (ratR.mul (ratR.mul (cN ratR kn) (cN ratR kn)) (ratR.mul δ δ)))

include δ0 N0 hδ in
/-- the holonomies of two configurations with the same number -/
theorem same (a y : Cf ratR S.b) (E : ko S nt ns kn a = ko S nt ns kn y) (d : Nat) (hd : d < 4) :
    ratO.le (TwistGap.qn ratR (di ratR (Ho (yc S y) nt ns d) (Ho (yc S a) nt ns d))) (ratR.mul δ δ) := by
  have e1 := GridKey.code_inj _ _ _ 4 (fun _ _ => GridKey.key_lt kn _) (fun _ _ => GridKey.key_lt kn _) E d hd
  exact (GridKey.near kn _ _ (BoxHol.ho_un _ (GridCfg.yc_u S y) nt ns d) (BoxHol.ho_un _ (GridCfg.yc_u S a) nt ns d) δ δ0 N0 hδ e1.symm).2

include hq hp hN hM s0 hs δ0 N0 hδ in
/-- **two configurations with the same number are close at every link** -/
theorem close (C : Q) (hC : ratR.mul (c1 T L) s = C) (a y : Cf ratR S.b) (ka : pk S io Me S0 a = true) (ky : pk S io Me S0 y = true) (E : ko S nt ns kn a = ko S nt ns kn y) (d : Nat) (z : Bx i j) (hd : d < 4) :
    ratO.le (TwistGap.qn ratR (di ratR (yc S y (d, z)) (yc S a (d, z)))) (ratR.add (ratR.add C C) (ratR.add (ratR.add (ratR.add (ratR.mul δ δ) (ratR.mul δ δ)) (ratR.add C C)) (ratR.add (ratR.add (ratR.mul δ δ) (ratR.mul δ δ)) (ratR.add C C)))) := by
  subst hC
  have o : TwistGap.qn ratR (qo ratR) = ratR.one := GridCfg.qo_u
  have w : ∀ y, pk S io Me S0 y = true → ratO.le (TwistGap.qn ratR (di ratR (yc S y (d, z)) (cl i j d z (Ho (yc S y) nt ns d) (qo ratR)))) (ratR.mul (c1 T L) s) := fun y ky => by
    have m := sm1 S io Me S0 s hs y ky
    have n := (BoxHol.near _ m.u s m.a T m.t nt ns q p hq hp L hN hM s0).1 d z hd
    have un : TwistGap.qn ratR (cl i j d z (Ho (yc S y) nt ns d) (qo ratR)) = ratR.one :=
      BoxSee.cl_2 (fun (x : H4 Q) (_ : Unit) => TwistGap.qn ratR x = ratR.one) d z _ _ () () (fun _ => BoxHol.ho_un _ m.u nt ns d) o
    rw [BaseAny.dfd _ _ un] at n
    exact n
  refine BoxSee.tri _ _ _ _ _ (w y ky) ?_
  refine BoxSee.tri _ (cl i j d z (Ho (yc S a) nt ns d) (qo ratR)) _ _ _ ?_ ?_
  · refine BoxSee.cl_2 (fun x y : H4 Q => ratO.le (TwistGap.qn ratR (di ratR x y)) (ratR.mul δ δ)) d z _ _ _ _ (fun _ => same S nt ns kn δ δ0 N0 hδ a y E d hd) ?_
    exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (BasePlain.di0 _)) (TwistGap.sq0 ratR ratO δ)
  · rw [SmallPt.di_s]
    exact w a ka

include hq hp hN hM s0 hs δ0 N0 hδ in
/-- **and in the near range of the grid sum** -/
theorem near (C : Q) (hC : ratR.mul (c1 T L) s = C) (v : Q) (v0 : ratO.le ratR.zero v)
    (hv : ratO.le (ratR.add (ratR.add C C) (ratR.add (ratR.add (ratR.add (ratR.mul δ δ) (ratR.mul δ δ)) (ratR.add C C)) (ratR.add (ratR.add (ratR.mul δ δ) (ratR.mul δ δ)) (ratR.add C C)))) (ratR.mul v v)) (v1 : ratO.le (ratR.mul v v) ratR.one)
    (a y : Cf ratR S.b) (ka : pk S io Me S0 a = true) (ky : pk S io Me S0 y = true) (E : ko S nt ns kn a = ko S nt ns kn y) : CellRat.Nb v S a y := fun m hm => by
  have f := CellHit.fr S y m hm
  have c := close S io Me S0 nt ns kn q p hq hp L hN hM s s0 hs δ δ0 N0 hδ C hC a y ka ky E _ (T.κ (S.t2 (T.v + m))) f.1
  rw [f.2, (CellHit.fr S a m hm).2, ← GaugeNear.di_m1 ratR _ _ (vl_un ratR _ a m)] at c
  exact cds _ v _ v0 (ratO.le_trans _ _ _ c hv) (ratO.le_refl _) v1

include hq hp hN hM s0 hs in
/-- **the cell of a** -/
theorem cell (ρ r : Q) (hh : Pos ratR ratO r) (hg : Pos ratR ratO (ratR.add ρ (ratR.neg (ratR.mul r r)))) (p1 : ratO.le (ratR.add ρ ρ) ratR.one)
    (hc : ratO.le (ratR.add (ratR.mul (c2 L) s) (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul r r))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ρ (ratR.neg (ratR.mul r r))) ρ)))
    (e0 σ : Q) (σ0 : ratO.le ratR.zero σ)
    (hσ : ratO.le (ratR.add (ratR.add (ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) s) (ratR.mul (c1 T L) s))) (ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) s) (ratR.mul (c1 T L) s))))
      (ratR.add (ratR.add (ratR.add ratR.zero ratR.zero) (ratR.add (Bd ρ r) (Bd ρ r))) (ratR.add (ratR.add ratR.zero ratR.zero) (ratR.add (Bd ρ r) (Bd ρ r))))) (ratR.mul σ σ))
    (a : Cf ratR S.b) (ka : pk S io Me S0 a = true) :
    ∃ (v0 v1 v2 v3 : Q × Q) (a1 b1 c k : Q), n2 ratR v0 = ratR.one ∧ n2 ratR v1 = ratR.one ∧ n2 ratR v2 = ratR.one ∧ n2 ratR v3 = ratR.one ∧
      ratR.mul k (TwistGap.qn ratR (⟨ratR.zero, ⟨ratR.mul a1 c, ratR.mul b1 c, c⟩⟩ : H4 Q)) = ratR.one ∧
      ∀ y : Cf ratR S.b, (∀ d z, d < 4 → ratO.le (TwistGap.qn ratR (di ratR (yc S y (d, z)) (yc S a (d, z)))) e0) →
        ∀ l, Nb ratR ratO (m1 ratR (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a1 c, ratR.mul b1 c, c⟩⟩ (yc S y) l)) σ := by
  have m := sm1 S io Me S0 s hs a ka
  obtain ⟨v0, v1, v2, v3, a1, b1, c, k, h0, h1, h2, h3, hk, H⟩ := BaseAny.base T nt ns q p hq hp L hN hM s s0 ρ r hh hg p1 hc e0 ratR.zero σ σ0 hσ _ m
  exact ⟨v0, v1, v2, v3, a1, b1, c, k, h0, h1, h2, h3, hk, fun y hy => H _ m (fun d _ => R2aAbs.leq ratR ratO _ _ (BasePlain.di0 _)) _
    (fun d z hd => GridCfg.yc_4 S y d z hd) hy⟩
end

end OwnKey
#print axioms OwnKey.ad4
#print axioms OwnKey.cds
#print axioms OwnKey.lks
#print axioms OwnKey.links
#print axioms OwnKey.pk_t
#print axioms OwnKey.pk_f
#print axioms OwnKey.ko_lt
#print axioms OwnKey.far
#print axioms OwnKey.sm1
#print axioms OwnKey.same
#print axioms OwnKey.close
#print axioms OwnKey.near
#print axioms OwnKey.cell
