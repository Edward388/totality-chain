/-
  ym/GridCfg — T45, CL1-b3 (Band0, region of BandP, step 47m-15dd): **the average over the grid of the exponential of the action of the box**, the hypotheses of ym/FunAve on the grid.
  The gauge is fixed on the tree: a configuration is a point of Cf n of ym/SliceGp, n the number of the links off the tree, and the links of the tree are 1.
  That the mean over all the links of an invariant function is this mean is not shown here.
    yc_mk     the configuration with given links
    pn_ex     the truncated exponential of a polynomial of the links is a polynomial of the links
    act       the point x of the grid through the configuration y is the product of y and a configuration, which depends on x only
    fw_pn     the weight E(K' − λ action) is a polynomial of the links
    inv       **its mean does not change under a point of the grid**, for every sum over one link which is invariant up to this degree
    grid      **the grid sum of ym/FunAve is the sum JJ of ym/CellGrid and ym/CellCurv**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellGrid
import ym.GqPoly
import ym.FunAve
import ym.BmpMean

namespace GridCfg

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open HalfOb TreeAll
open AxOne hiding ex
open FreeLnk
open GridBox hiding mv
open GaussSum (sm)
open CubeMono (I I_cg)
open PolyInv (Ri Li)
open SliceGp (Un Cf unG cfG vl vl_un vl_mu)
open LinkInv (Pd PN wn ln conf)
open PolyMap (pn_c pn_ad pn_mu pn_cg pn_le)
open PolyLoss (pn_sc pn_su)
open JointPoly (jq_vl jq_mu jq_qc)
open SliceTK (jq_pn)
open LinkIntegral (pwR)
open CayLink (cy sv)
open CurlMove (plq)
open SU2Char (cN)
open PivFun (fe)
open PivGau (Vn JJ)
open PivGrid (J1)
open ExpGain (ex)
open ActLow (Fa lam)
open ExpWei (xv)
open BoxTurn (gp Ad df1 hw)
open BoxPlq (PL D6 lb)
open BoxAt (nB)
open GridAve (Sg)

/-! ## configurations with given links -/

def mk : (n : Nat) → (Nat → Un ratR) → Cf ratR n
  | 0, _ => ()
  | n + 1, u => (u 0, mk n (fun i => u (i + 1)))

theorem yc_mk : ∀ (n : Nat) (u : Nat → Un ratR) (i : Nat), i < n → vl ratR n (mk n u) i = (u i).1
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, _, 0, _ => rfl
  | n + 1, u, i + 1, h => yc_mk n (fun i => u (i + 1)) i (Nat.lt_of_succ_lt_succ h)

/-! ## the exponential of a polynomial -/

/-- D k, by recursion -/
def de (D : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => de D k + D

theorem pn_pw (D n : Nat) (F : Cf ratR n → Q) (h : PN D n F) : ∀ k, PN (de D k) n (fun x => pwR ratR (F x) k)
  | 0 => pn_c 0 ratR.one n
  | k + 1 => pn_mu (de D k) D n _ F (pn_pw D n F h k) h

theorem pn_sR (D n : Nat) (F : Cf ratR n → Q) (h : PN D n F) (c : Nat → Q) : ∀ m, PN (de D m) n (fun x => ExpProdE.sumR ratR (fun k => ratR.mul (c k) (pwR ratR (F x) k)) m)
  | 0 => pn_c 0 ratR.zero n
  | m + 1 => pn_ad _ n _ _ (pn_le _ _ (Nat.le_add_right _ _) n _ (pn_sR D n F h c m)) (pn_le _ _ (Nat.le_add_right _ _) n _ (pn_sc _ n (c m) _ (pn_pw D n F h m)))

/-- **the truncated exponential of a polynomial** -/
theorem pn_ex (D n N : Nat) (F : Cf ratR n → Q) (h : PN D n F) : PN (de D (N + 1)) n (fun x => ex N (F x)) := pn_sR D n F h _ (N + 1)

/-! ## the links off the tree -/

theorem qo_u : TwistGap.qn ratR (qo ratR) = ratR.one := by
  dsimp only [qo, TwistGap.qn, TwistGap.nr, TwistGap.dot]
  lib_ring

/-- the zero coordinate gives 1 -/
theorem cy_z (i : Q) (hi : ratR.mul (sv ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩) i = ratR.one) : cy ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ i = qo ratR := by
  have n : TwistGap.nr ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ = ratR.zero := by
    dsimp only [TwistGap.nr, TwistGap.dot]
    lib_ring
  have s : sv ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ = ratR.one := by
    unfold CayLink.sv
    rw [n]
    lib_ring
  rw [s, ratR.one_mul] at hi
  have a : ratR.mul ratR.one (ratR.add ratR.one (ratR.neg ratR.zero)) = ratR.one := by lib_ring
  have b : ratR.mul (ratR.add ratR.one ratR.one) ratR.zero = ratR.zero := by lib_ring
  unfold CayLink.cy
  dsimp only
  rw [hi, n, a, b]
  rfl

/-- 1 for the numbers below v, the function f after them -/
def ty (f : Nat → H4 Q) : Nat → Nat → H4 Q
  | 0, m => f m
  | _ + 1, 0 => qo ratR
  | v + 1, m + 1 => ty f v m

theorem ty_1 (f : Nat → H4 Q) : ∀ v m, m < v → ty f v m = qo ratR
  | 0, m, h => absurd h (Nat.not_lt_zero m)
  | _ + 1, 0, _ => rfl
  | v + 1, m + 1, h => ty_1 f v m (Nat.lt_of_succ_lt_succ h)
theorem ty_2 (f : Nat → H4 Q) (m : Nat) : ∀ v, ty f v (v + m) = f m
  | 0 => congrArg f (Nat.zero_add m)
  | v + 1 => by
    rw [Nat.succ_add]
    exact ty_2 f m v
theorem ty_jq (n : Nat) (f : Cf ratR n → Nat → H4 Q) (h : ∀ m, JointPoly.JQ 1 n (fun y => f y m)) : ∀ v m, JointPoly.JQ 1 n (fun y => ty (f y) v m)
  | 0, m => h m
  | _ + 1, 0 => fun c => JointPoly.jn_c 1 (LinkInv.co (qo ratR) c) n
  | v + 1, m + 1 => ty_jq n f h v m
theorem ty_un (f : Nat → H4 Q) (h : ∀ m, TwistGap.qn ratR (f m) = ratR.one) : ∀ v m, TwistGap.qn ratR (ty f v m) = ratR.one
  | 0, m => h m
  | _ + 1, 0 => qo_u
  | v + 1, m + 1 => ty_un f h v m

/-- q in the four directions, 1 for the other numbers -/
def d4 (q : H4 Q) : Nat → H4 Q
  | 0 => q
  | 1 => q
  | 2 => q
  | 3 => q
  | _ + 4 => qo ratR

theorem d4_l (q : H4 Q) : ∀ d, d < 4 → d4 q d = q
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | d + 4, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 d))
theorem d4_g (q : H4 Q) : ∀ d, 4 ≤ d → d4 q d = qo ratR
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, h => absurd h (by decide)
  | 3, h => absurd h (by decide)
  | _ + 4, _ => rfl
theorem d4_o : ∀ d, d4 (qo ratR) d = qo ratR
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl
theorem d4_un (q : H4 Q) (h : TwistGap.qn ratR q = ratR.one) : ∀ d, TwistGap.qn ratR (d4 q d) = ratR.one
  | 0 => h
  | 1 => h
  | 2 => h
  | 3 => h
  | _ + 4 => qo_u
theorem d4_jq (n : Nat) (f : Cf ratR n → H4 Q) (h : JointPoly.JQ 1 n f) : ∀ d, JointPoly.JQ 1 n (fun y => d4 (f y) d)
  | 0 => h
  | 1 => h
  | 2 => h
  | 3 => h
  | _ + 4 => fun c => JointPoly.jn_c 1 (LinkInv.co (qo ratR) c) n

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- the number of a link: the tree has the numbers below v -/
def nu (l : Nat × Bx i j) : Nat := S.σ ((1 + T.v) * l.1 + T.κ' l.2)

/-- **the links of the box of a configuration of the links off the tree** -/
def yc (y : Cf ratR S.b) (l : Nat × Bx i j) : H4 Q := d4 (ty (fun m => vl ratR S.b y m) T.v (nu S l)) l.1

theorem yc_u (y : Cf ratR S.b) (l : Nat × Bx i j) : TwistGap.qn ratR (yc S y l) = ratR.one := d4_un _ (ty_un _ (fun m => vl_un ratR _ y m) _ _) _

/-- the other directions -/
theorem yc_4 (y : Cf ratR S.b) (d : Nat) (z : Bx i j) (h : 4 ≤ d) : yc S y (d, z) = qo ratR := d4_g _ d h

/-- the links of the tree are 1 -/
theorem yc_t (y : Cf ratR S.b) (d : Nat) (z : Bx i j) (h : Tz T d z) : yc S y (d, z) = qo ratR := by
  obtain ⟨k, hk, h1, h2⟩ := h
  have lt : (T.g k).2 < 1 + T.v := by
    rw [Nat.add_comm]
    exact Nat.lt_trans (T.hg k hk).2.1 (Nat.succ_lt_succ hk)
  have kz : T.κ' z = (T.g k).2 := by rw [← h2]; exact (N1 T).2.2.1 _ lt
  have e := (S.hb.inv k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))).2.2
  rw [(S.ht k hk).1, (S.ht k hk).2, h1, ← kz] at e
  refine Eq.trans (congrArg (fun q => d4 q d) (ty_1 _ T.v _ ?_)) (d4_o d)
  show S.σ ((1 + T.v) * d + T.κ' z) < T.v
  rw [e]
  exact hk

/-! ## the action is a polynomial -/

theorem ad_pn : PN 4 S.b (fun y => Ad i j (yc S y)) := by
  refine pn_su 4 S.b (PL (nB i j) (lb i j) D6) (fun y q => df1 (yc S y) q) (fun q => ?_)
  have g : ∀ l, JointPoly.JQ 1 S.b (fun y => yc S y l) := fun l => d4_jq S.b (fun y => ty (fun m => vl ratR S.b y m) T.v (nu S l)) (ty_jq S.b (fun y m => vl ratR S.b y m) (jq_vl S.b) T.v (nu S l)) l.1
  have p : PN 4 S.b (fun y => (plq ratR (yc S y) q).w) :=
    jq_pn S.b 4 _ (jq_mu 3 1 _ _ _ (jq_mu 2 1 _ _ _ (jq_mu 1 1 _ _ _ (g q.1) (g q.2.1)) (jq_qc 1 _ _ (g q.2.2.1))) (jq_qc 1 _ _ (g q.2.2.2))) 0
  have o := GqPoly.one_sub S.b 4 _ p
  exact pn_ad 4 _ _ _ o o

variable (N : Nat) (lm K' : Q)

/-- **the weight of a configuration** -/
def fw (y : Cf ratR S.b) : Q := ex N (ratR.add K' (ratR.neg (ratR.mul lm (Ad i j (yc S y)))))

theorem fw_pn : PN (de 4 (N + 1)) S.b (fw S N lm K') := by
  refine pn_ex 4 S.b N _ (pn_ad 4 _ _ _ (pn_c 4 K' _) (pn_cg 4 _ (fun y => ratR.mul (ratR.neg lm) (Ad i j (yc S y))) _ (fun y => ?_) (pn_sc 4 _ (ratR.neg lm) _ (ad_pn S))))
  show ratR.neg (ratR.mul lm (Ad i j (yc S y))) = ratR.mul (ratR.neg lm) (Ad i j (yc S y))
  generalize Ad i j (yc S y) = x
  lib_ring

/-! ## the points of the grid -/

/-- the configuration of the point x of the grid -/
def tv (x : Nat → Q) : Cf ratR S.b :=
  mk S.b (fun m => ⟨cy ratR (hw S x (S.t1 (T.v + m), T.κ (S.t2 (T.v + m)))) (invQ (sv ratR (hw S x (S.t1 (T.v + m), T.κ (S.t2 (T.v + m)))))),
    CayLink.cy_un ratR _ _ (mul_invQ _ (BoxLow.sv_pos _).2)⟩)

theorem hw_t (x : Nat → Q) (d : Nat) (z : Bx i j) (h : Tz T d z) : cy ratR (hw S x (d, z)) (invQ (sv ratR (hw S x (d, z)))) = qo ratR := by
  have z0 : ∀ h : Q, ratR.mul h ratR.zero = ratR.zero := fun h => by lib_ring
  have e : hw S x (d, z) = ⟨ratR.zero, ratR.zero, ratR.zero⟩ := by
    unfold BoxTurn.hw
    dsimp only
    rw [FreeLnk.pf_0 T _ d z h, gB_0 S _ d z h]
    dsimp only
    rw [z0]
  rw [e]
  exact cy_z _ (mul_invQ _ (BoxLow.sv_pos _).2)

theorem yc_tv (x : Nat → Q) (y : Cf ratR S.b) (d : Nat) (hd : d < 4) (z : Bx i j) : yc S ((cfG ratR S.b).mu (tv S x) y) (d, z) = gp S x (yc S y) (d, z) := by
  have N := N1 T
  obtain ⟨e1, e2⟩ := S.hb.val d _ hd (N.1 z)
  have lt := S.hb.lt d _ hd (N.1 z)
  have f : ∀ y : Cf ratR S.b, yc S y (d, z) = ty (fun m => vl ratR S.b y m) T.v (S.σ ((1 + T.v) * d + T.κ' z)) := fun y => d4_l _ d hd
  show _ = qm ratR (cy ratR (hw S x (d, z)) (invQ (sv ratR (hw S x (d, z))))) (yc S y (d, z))
  rw [f, f]
  show ty (fun m => vl ratR S.b ((cfG ratR S.b).mu (tv S x) y) m) T.v (S.σ ((1 + T.v) * d + T.κ' z)) =
    qm ratR (cy ratR (hw S x (d, z)) (invQ (sv ratR (hw S x (d, z))))) (ty (fun m => vl ratR S.b y m) T.v (S.σ ((1 + T.v) * d + T.κ' z)))
  cases Nat.lt_or_ge (S.σ ((1 + T.v) * d + T.κ' z)) T.v with
  | inl q =>
    rw [ty_1 _ _ _ q, ty_1 _ _ _ q, hw_t S x d z (in1 S d hd z q), RectStokes.one_qm]
  | inr q =>
    generalize S.σ ((1 + T.v) * d + T.κ' z) = l at q e1 e2 lt ⊢
    have e : T.v + (l - T.v) = l := LibNatSub.add_sub_of_le q
    generalize l - T.v = k at e
    subst e
    rw [ty_2, ty_2]
    have hk : k < S.b := Nat.lt_of_add_lt_add_left lt
    show vl ratR S.b ((cfG ratR S.b).mu (tv S x) y) k = _
    rw [vl_mu]
    refine congrArg (fun q => qm ratR q (vl ratR S.b y k)) ((yc_mk S.b _ k hk).trans ?_)
    show cy ratR (hw S x (S.t1 (T.v + k), T.κ (S.t2 (T.v + k)))) (invQ (sv ratR (hw S x (S.t1 (T.v + k), T.κ (S.t2 (T.v + k)))))) = _
    rw [e1, e2, N.2.1 z]

/-- **the action at a point of the grid** -/
theorem act (x : Nat → Q) (y : Cf ratR S.b) : Ad i j (yc S ((cfG ratR S.b).mu (tv S x) y)) = Ad i j (gp S x (yc S y)) :=
  BoxTurn.ad_cg i j _ _ (fun d z hd => yc_tv S x y d hd z)

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f)

include hq in
/-- **the mean does not change** -/
theorem inv (hD : de 4 (N + 1) ≤ D) (t : Cf ratR S.b) :
    I ratR (wn w S.b) (ln l S.b) (fun y => fw S N lm K' ((cfG ratR S.b).mu t y)) = I ratR (wn w S.b) (ln l S.b) (fw S N lm K') :=
  (conf w l D hq S.b _ (pn_le _ D hD _ _ (fw_pn S N lm K'))).2 t
end
end

/-! ## the grid as a list -/

def rl : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rl n
theorem sm_rl (f : Nat → Q) : ∀ n, sm ratR f (rl n) = BlockSum.sN ratR f n
  | 0 => rfl
  | n + 1 => by
    show ratR.add (f n) (sm ratR f (rl n)) = ratR.add (BlockSum.sN ratR f n) (f n)
    rw [sm_rl f n]
    exact ratR.add_comm _ _

def gx {A : Type} (G : Nat) : List A → List (Nat × A)
  | [] => []
  | r :: m => (rl G).map (fun x => (x, r)) ++ gx G m
theorem sm_gx {A : Type} (G : Nat) (f : Nat × A → Q) : ∀ m : List A, sm ratR f (gx G m) = sm ratR (fun r => J1 G (fun x => f (x, r))) m
  | [] => rfl
  | r :: m => by
    show sm ratR f ((rl G).map (fun x => (x, r)) ++ gx G m) = ratR.add (J1 G (fun x => f (x, r))) (sm ratR (fun r => J1 G (fun x => f (x, r))) m)
    rw [BoxPlq.sm_ap, BoxPlq.sm_mp, sm_rl, sm_gx G f m]
    rfl

/-- the points of the grid -/
def pts (G : Nat) : (n : Nat) → List (Vn Nat n)
  | 0 => [()]
  | n + 1 => gx G (pts G n)
theorem sm_pts (G : Nat) : ∀ (n : Nat) (f : Vn Nat n → Q), sm ratR f (pts G n) = JJ (J1 G) n f
  | 0, f => by
    show ratR.add (f ()) ratR.zero = f ()
    generalize f () = x
    lib_ring
  | n + 1, f => (sm_gx G f (pts G n)).trans (sm_pts G n _)

/-- the number of the points -/
theorem pts_n {A : Type} : ∀ m : List A, cN ratR m.length = sm ratR (fun _ => ratR.one) m
  | [] => rfl
  | _ :: m => congrArg (ratR.add ratR.one) (pts_n m)

/-- **the grid sum through a configuration** -/
theorem grid {i j : Nat} (T : Trs i j) (S : Sg T) (io : Q) (M : Nat) (h e : Q) (N G : Nat) (K' : Q) (y : Cf ratR S.b) :
    GridAve.Sg (fun (z : Vn Nat (T.b + S.b)) y => (cfG ratR S.b).mu (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z))) y) (fw S N (lam io M) K') (pts G (T.b + S.b)) y =
      JJ (J1 G) (T.b + S.b) (Fa io M h e N (fun x => Ad i j (gp S x (yc S y))) K' (T.b + S.b)) := by
  refine Eq.trans (BoxPlq.sm_ex _ (Fa io M h e N (fun x => Ad i j (gp S x (yc S y))) K' (T.b + S.b)) (fun z => ?_) (pts G (T.b + S.b))) (sm_pts G _ _)
  show ex N (ratR.add K' (ratR.neg (ratR.mul (lam io M) (Ad i j (yc S ((cfG ratR S.b).mu (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z))) y)))))) = _
  rw [act]
  rfl

end GridCfg
#print axioms GridCfg.yc_mk
#print axioms GridCfg.pn_pw
#print axioms GridCfg.pn_sR
#print axioms GridCfg.pn_ex
#print axioms GridCfg.qo_u
#print axioms GridCfg.cy_z
#print axioms GridCfg.ty_1
#print axioms GridCfg.ty_2
#print axioms GridCfg.ty_jq
#print axioms GridCfg.ty_un
#print axioms GridCfg.d4_l
#print axioms GridCfg.d4_g
#print axioms GridCfg.d4_o
#print axioms GridCfg.d4_un
#print axioms GridCfg.d4_jq
#print axioms GridCfg.yc_u
#print axioms GridCfg.yc_4
#print axioms GridCfg.yc_t
#print axioms GridCfg.ad_pn
#print axioms GridCfg.fw_pn
#print axioms GridCfg.hw_t
#print axioms GridCfg.yc_tv
#print axioms GridCfg.act
#print axioms GridCfg.inv
#print axioms GridCfg.sm_rl
#print axioms GridCfg.sm_gx
#print axioms GridCfg.sm_pts
#print axioms GridCfg.pts_n
#print axioms GridCfg.grid
