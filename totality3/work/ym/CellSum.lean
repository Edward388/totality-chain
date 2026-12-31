/-
  ym/CellSum — T45, CL1-b3 (Band0, region of BandP, step 47m-15ef): **the grid sum of the function of a cell**.
  The averages of ym/WtAve need the sum over the grid of g(t⁻¹ y), with g the function of the cell round b and t the point of the grid.
    sum      **it is the product over the links of the one-link sums of ym/LinkSum at the links u_m = y_m b_m⁻¹**
    c_un, c_d   the points of the one-link grid are unit quaternions, and their coordinates are those of the grid up to T³ in the square, if the squares of the coordinates are ≤ T
  The numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridNum

namespace CellSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 V3 qm qc qn)
open CayLink (cy sv)
open WedgeLoss (hf)
open LinkMass (hh1)
open BmpMean (zf hf0 gf zi ix gf_pr)
open SliceGp (Un Cf unG cfG vl vl_un)
open LinkIntegral (pwR)
open LinkPeak (sq)
open LinkSum (S3 Sm)
open PeakSum (pt)
open PivGau (Vn JJ)
open PivGrid (J1)
open PivFun (fe)
open ExpWei (xv)
open GaussSum (sm)
open GridCfg (tv pts sm_pts)
open BoxShift TreeAll
open AxOne (Sg)
open GridIt (fn upd_e upd_n)
open GridBlk (Pn)

theorem half2 (x y : Q) (hx : ratR.add x x = ratR.one) (hy : ratR.add y y = ratR.one) : x = y := by
  have a : ratR.mul (ratR.add y y) x = ratR.mul (ratR.add x x) y := by lib_ring
  rw [hx, hy, ratR.one_mul, ratR.one_mul] at a
  exact a
theorem hfe : HalfOb.hf = hf := half2 _ _ HalfOb.hf_e hh1

/-- the point of the one-link grid with the coordinates a, b, c -/
def cp (a b c : Q) : H4 Q := cy ratR ⟨ratR.mul hf a, ratR.mul hf b, ratR.mul hf c⟩ (invQ (sv ratR ⟨ratR.mul hf a, ratR.mul hf b, ratR.mul hf c⟩))
/-- the one-link grid -/
def cg (h e : Q) (x y z : Nat) : H4 Q := cp (pt h e x) (pt h e y) (pt h e z)

theorem sv_i (v : V3 Q) : ratR.mul (sv ratR v) (invQ (sv ratR v)) = ratR.one := mul_invQ _ (BoxLow.sv_pos v).2

theorem c_un (h e : Q) (x y z : Nat) : qn ratR (cg h e x y z) = ratR.one := CayLink.cy_un ratR _ _ (sv_i _)

/-! ## the coordinates -/

/-- one coordinate: X − 2 i (X/2) = X n i with (1 + n) i = 1 -/
theorem crd (X n i T : Q) (n0 : ratO.le ratR.zero n) (i0 : ratO.le ratR.zero i) (hi : ratR.mul (ratR.add ratR.one n) i = ratR.one) (hX : ratO.le (ratR.mul X X) T) (hn : ratO.le n T) :
    ratO.le (sq X (ratR.mul (ratR.add i i) (ratR.mul hf X))) (ratR.mul T (ratR.mul T T)) := by
  have T0 := ratO.le_trans _ _ _ n0 hn
  have e : ratR.add X (ratR.neg (ratR.mul (ratR.add i i) (ratR.mul hf X))) = ratR.mul X (ratR.mul n i) := by
    have e1 : ratR.mul (ratR.add i i) (ratR.mul hf X) = ratR.mul (ratR.add hf hf) (ratR.mul i X) := by
      generalize hf = z
      lib_ring
    rw [e1, hh1, ratR.one_mul]
    refine Eq.trans (b := ratR.add (ratR.mul X (ratR.mul (ratR.add ratR.one n) i)) (ratR.neg (ratR.mul i X))) ?_ (by lib_ring)
    rw [hi, ratR.mul_comm X ratR.one, ratR.one_mul]
  have i1 : ratO.le i ratR.one := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ n0 i0) (by
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one n) i) (ratR.neg i)) (by rw [hi]) ?_
    lib_ring)
  have a : ratO.le (ratR.mul n i) T := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ n0 (to_sub ratR ratO _ _ i1)) (by lib_ring)) hn
  have a0 := ratO.mul_nonneg _ _ n0 i0
  unfold sq
  rw [e]
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (GridIt.mm _ _ _ _ (SphPos.sq0 X) (ratO.mul_nonneg _ _ T0 T0) hX (GridIt.mm _ _ _ _ a0 T0 a a))
  generalize ratR.mul n i = m
  lib_ring

theorem nn3 (a b c T : Q) (ha : ratO.le (ratR.mul a a) T) (hb : ratO.le (ratR.mul b b) T) (hc : ratO.le (ratR.mul c c) T) :
    ratO.le (TwistGap.nr ratR (⟨ratR.mul hf a, ratR.mul hf b, ratR.mul hf c⟩ : V3 Q)) T := by
  have T0 := ratO.le_trans _ _ _ (SphPos.sq0 a) ha
  have qq : ratO.le ratR.zero (ratR.mul hf hf) := ratO.mul_nonneg _ _ hf0 hf0
  -- T = 4 (hf²) T, and the sum is at most 3 hf² T
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ qq (nn_add ratR ratO _ _ T0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ ha) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hb) (to_sub ratR ratO _ _ hc))))) ?_
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul hf hf) T)) (ratR.neg (TwistGap.nr ratR (⟨ratR.mul hf a, ratR.mul hf b, ratR.mul hf c⟩ : V3 Q)))) (by rw [LinkPeak.q4]) ?_
  dsimp only [TwistGap.nr, TwistGap.dot]
  generalize hf = z
  lib_ring

/-- **the coordinates of the one-link grid** -/
theorem c_d (h e T : Q) (x y z : Nat) (hx : ratO.le (ratR.mul (pt h e x) (pt h e x)) T) (hy : ratO.le (ratR.mul (pt h e y) (pt h e y)) T) (hz : ratO.le (ratR.mul (pt h e z) (pt h e z)) T) :
    ratO.le (sq (pt h e x) (cg h e x y z).v.x) (ratR.mul T (ratR.mul T T)) ∧ ratO.le (sq (pt h e y) (cg h e x y z).v.y) (ratR.mul T (ratR.mul T T)) ∧ ratO.le (sq (pt h e z) (cg h e x y z).v.z) (ratR.mul T (ratR.mul T T)) := by
  have n1 := nn3 _ _ _ T hx hy hz
  have n0 : ratO.le ratR.zero (TwistGap.nr ratR (⟨ratR.mul hf (pt h e x), ratR.mul hf (pt h e y), ratR.mul hf (pt h e z)⟩ : V3 Q)) := TwistGap.nr0 ratR ratO _
  have hi := sv_i ⟨ratR.mul hf (pt h e x), ratR.mul hf (pt h e y), ratR.mul hf (pt h e z)⟩
  have i0 := LinkSum.inv_nn _ _ hi (BoxLow.sv_pos _).1
  exact ⟨crd _ _ _ T n0 i0 hi hx n1, crd _ _ _ T n0 i0 hi hy n1, crd _ _ _ T n0 i0 hi hz n1⟩

/-! ## the product over the links -/

theorem pn_cg (f g : Nat → Q) : ∀ N, (∀ m, m < N → f m = g m) → Pn f N = Pn g N
  | 0, _ => rfl
  | N + 1, h => by
    show ratR.mul (f N) (Pn f N) = ratR.mul (g N) (Pn g N)
    rw [h N (Nat.lt_succ_self N), pn_cg f g N (fun m hm => h m (Nat.lt_succ_of_lt hm))]
theorem pn_f (g : Nat → Q) : ∀ N, Pn g (N + 1) = ratR.mul (g 0) (Pn (fun m => g (m + 1)) N)
  | 0 => rfl
  | N + 1 => by
    show ratR.mul (g (N + 1)) (Pn g (N + 1)) = ratR.mul (g 0) (ratR.mul (g (N + 1)) (Pn (fun m => g (m + 1)) N))
    rw [pn_f g N]
    generalize Pn (fun m => g (m + 1)) N = a
    lib_ring
theorem pr_pn (k : Nat) : ∀ (n : Nat) (z : Nat → Q), LinkBmp.pr k z (ix n) = Pn (fun m => pwR ratR (z m) k) n
  | 0, _ => rfl
  | n + 1, z => by
    rw [pn_f]
    show ratR.mul (pwR ratR (z 0) k) (LinkBmp.pr k z ((ix n).map (fun i => i + 1))) = _
    rw [BmpMean.pr_mp, pr_pn k n]

set_option maxRecDepth 100000 in
/-- the trace of a product -/
theorem cyc (b c y : H4 Q) : (qm ratR (qc ratR b) (qm ratR (qc ratR c) y)).w = (qm ratR (qc ratR c) (qm ratR y (qc ratR b))).w := by
  cases b with | mk b0 b =>
  cases b
  cases c with | mk c0 c =>
  cases c
  cases y with | mk y0 y =>
  cases y
  dsimp only [qm, qc, TwistGap.dot, TwistGap.ng, TwistGap.cr, TwistGap.sc, TwistGap.ad]
  lib_ring

/-- the numbers of a point of the grid -/
theorem num (h e : Q) : ∀ (n : Nat) (z : Vn Nat n) (i : Nat), i < n → fe n (xv h e n z) i = pt h e (fn (fun _ => 0) n z i)
  | 0, _, i, k => absurd k (Nat.not_lt_zero i)
  | n + 1, z, i, k => by
    cases Nat.lt_or_ge i n with
    | inl l =>
      rw [PivFun.fe_lt n _ i l]
      show fe n (xv h e n z.2) i = pt h e (GridIt.upd (fn (fun _ => 0) n z.2) n z.1 i)
      rw [num h e n z.2 i l, upd_n _ _ _ _ (fun e => by
        rw [e] at l
        exact Nat.lt_irrefl n l)]
    | inr l =>
      have q : i = n := Nat.le_antisymm (Nat.le_of_lt_succ k) l
      subst q
      rw [PivFun.fe_eq]
      show ratR.add e (ratR.mul (SU2Char.cN ratR z.1) h) = pt h e (GridIt.upd (fn (fun _ => 0) i z.2) i z.1 i)
      rw [upd_e]
      rfl

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (h e : Q) (G k : Nat) (b y : Cf ratR S.b)

/-- the link y b⁻¹ -/
def uu (m : Nat) : H4 Q := qm ratR (vl ratR S.b y m) (qc ratR (vl ratR S.b b m))

theorem uu_1 (m : Nat) : qn ratR (uu S b y m) = ratR.one := RectStokes.un_mul ratR _ _ (vl_un ratR _ y m) ((RectStokes.qn_qc ratR _).trans (vl_un ratR _ b m))

/-- the configuration of a point of the grid at a link -/
theorem at_m (z : Vn Nat (T.b + S.b)) (m : Nat) (hm : m < S.b) :
    vl ratR S.b (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z))) m =
      cg h e (fn (fun _ => 0) (T.b + S.b) z (GridNum.p S m)) (fn (fun _ => 0) (T.b + S.b) z (GridNum.q S m)) (fn (fun _ => 0) (T.b + S.b) z (GridNum.r T m)) := by
  unfold tv
  refine Eq.trans (GridCfg.yc_mk S.b _ m hm) ?_
  obtain ⟨v1, v2⟩ := GridNum.val S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) m hm
  have w : BoxTurn.hw S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) (GridNum.dd S m, GridNum.zz S m) =
      ⟨ratR.mul hf (pt h e (fn (fun _ => 0) (T.b + S.b) z (GridNum.p S m))), ratR.mul hf (pt h e (fn (fun _ => 0) (T.b + S.b) z (GridNum.q S m))), ratR.mul hf (pt h e (fn (fun _ => 0) (T.b + S.b) z (GridNum.r T m)))⟩ := by
    unfold BoxTurn.hw
    dsimp only
    rw [v1, v2]
    dsimp only
    rw [num h e _ z _ (Nat.lt_of_lt_of_le (GridNum.p_lt S m hm) (Nat.le_add_right _ _)), num h e _ z _ (Nat.lt_of_lt_of_le (GridNum.q_lt S m hm) (Nat.le_add_right _ _)), num h e _ z (GridNum.r T m) (Nat.add_lt_add_left hm _), hfe]
  show cy ratR (BoxTurn.hw S _ (GridNum.dd S m, GridNum.zz S m)) (invQ (sv ratR (BoxTurn.hw S _ (GridNum.dd S m, GridNum.zz S m)))) = _
  rw [w]
  rfl

/-- **the grid sum of the function of the cell** -/
theorem sum : sm ratR (fun z => gf k S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z)))) y)) (pts G (T.b + S.b)) = Pn (fun m => Sm (cg h e) G (uu S b y m) k) S.b := by
  refine Eq.trans (BoxPlq.sm_ex _ (fun z => Pn (fun m => (fun a c d => pwR ratR (zf (qm ratR (qc ratR (cg h e a c d)) (uu S b y m)).w) k) (fn (fun _ => 0) (T.b + S.b) z (GridNum.p S m)) (fn (fun _ => 0) (T.b + S.b) z (GridNum.q S m)) (fn (fun _ => 0) (T.b + S.b) z (GridNum.r T m))) S.b) (fun z => ?_) (pts G (T.b + S.b))) ?_
  · rw [gf_pr, pr_pn]
    refine pn_cg _ _ S.b (fun m hm => ?_)
    refine congrArg (fun s => pwR ratR (zf s) k) ?_
    rw [SliceGp.vl_mu, SliceGp.vl_iv, at_m S h e z m hm]
    exact cyc _ _ _
  · exact (sm_pts G _ _).trans (GridNum.sum S (fun m a c d => pwR ratR (zf (qm ratR (qc ratR (cg h e a c d)) (uu S b y m)).w) k) G (fun _ => 0))
end

end CellSum
#print axioms CellSum.sv_i
#print axioms CellSum.c_un
#print axioms CellSum.crd
#print axioms CellSum.nn3
#print axioms CellSum.c_d
#print axioms CellSum.pn_cg
#print axioms CellSum.pn_f
#print axioms CellSum.pr_pn
#print axioms CellSum.cyc
#print axioms CellSum.num
#print axioms CellSum.uu_1
#print axioms CellSum.at_m
#print axioms CellSum.sum
#print axioms CellSum.hfe
#print axioms CellSum.half2
