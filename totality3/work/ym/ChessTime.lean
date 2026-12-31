/-
  ym/ChessTime — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14e): the chessboard inequality in time for insertions inside one step of time.
  An insertion is a polynomial w in the time links t of a step and the links x, y of its two slices, with values v(t, x, y).
    Wg       the class: v ≥ 0, and v does not change when the slices are exchanged and the time links are inverted
    wg_mul   the class is closed under products;  wg_def  the defect 1 − T of a plaquette T with one side in time belongs to it
    kg_nn    the step kernel with such an insertion has no negative values
    chess    **for every w of the class and n = 2^k: tr(V_w V^(n−1))^n tr(V^n) ≤ tr(V_w^n) tr(V^n)^n**, V the step kernel of the Wilson action, V_w the kernel with w inserted
    plaq     **so for every product of defects of plaquettes in one step of time**, at every coupling and every slice
  Here every step of time is filled.  With ym/ChessIns this covers both positions of a plaquette relative to a direction; the exchange of the directions and the mean of the filled product
  are not treated here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChessPlaq
import ym.ObsRP

namespace ChessTime

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer LatKer BoxKer BoxIter TrBox
open TwistGap UnitAct IntStar
open RadMom (ab)
open OpPow (evm)
open StepIns (tw tw_val)
open TimeIns (tz tz_lt)
open PlaqMean (ec)
open MultiIns (kg)
open ObsRP (tv tv_fl kg_sy)
open ChessWord (F rm rp p2 p2_s)
open ChessKer (kw val)
open ChessIns (Nn)
open TrunProd (ab_self)
open YMChain (Pos)

section
variable (M S : Nat)

/-- **the insertions of one step** -/
structure Wg (w : MP) (v : Cf → Cf → Cf → Q) : Prop where
  ev : ∀ t x y : Cf, t.length = M → x.length = S → y.length = S → UC t → UC x → UC y → evC SU2.N w (t ++ (x ++ y)) = v t x y
  nn : ∀ t x y : Cf, t.length = M → x.length = S → y.length = S → UC t → UC x → UC y → ratO.le ratR.zero (v t x y)
  sy : ∀ t t' x y : Cf, (∀ b, b < M → lq t' b = qc ratR (lq t b)) → v t' x y = v t y x

theorem wg_one : Wg M S (mpC ratR.one) (fun _ _ _ => ratR.one) := ⟨fun _ _ _ _ _ _ _ _ _ => ec _ _, fun _ _ _ _ _ _ _ _ _ => one_nn, fun _ _ _ _ _ => rfl⟩

theorem wg_mul (w w' : MP) (v v' : Cf → Cf → Cf → Q) (h : Wg M S w v) (h' : Wg M S w' v') : Wg M S (mpMul w w') (fun t x y => ratR.mul (v t x y) (v' t x y)) :=
  ⟨fun t x y ht hx hy ut ux uy => by rw [evm, h.ev t x y ht hx hy ut ux uy, h'.ev t x y ht hx hy ut ux uy],
   fun t x y ht hx hy ut ux uy => ratO.mul_nonneg _ _ (h.nn t x y ht hx hy ut ux uy) (h'.nn t x y ht hx hy ut ux uy),
   fun t t' x y k => by
    show ratR.mul (v t' x y) (v' t' x y) = ratR.mul (v t y x) (v' t y x)
    rw [h.sy t t' x y k, h'.sy t t' x y k]⟩

/-- the defect of a plaquette with one side in time -/
def dt (τ : Nat × Nat × Nat) : MP := mpAdd (mpC ratR.one) (mpScale (ratR.neg ratR.one) [] (tw M S τ))

theorem wg_def (τ : Nat × Nat × Nat) (hτ : τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M) : Wg M S (dt M S τ) (fun t x y => ratR.add ratR.one (ratR.neg (tv τ t x y))) :=
  ⟨fun t x y ht hx hy ut ux uy => by
    unfold dt
    rw [HaarGenE.evC_add SU2, HaarGenE.evC_scale0 SU2, ec, tw_val M S τ hτ t x y ht hx hy ut ux uy]
    unfold tv
    generalize ratR.mul (ratR.mul ratR.one ratR.one) (re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1)) = w
    lib_ring,
   fun t x y _ _ _ ut ux uy => UVRec.to_sub ratR ratO _ _ (ObsBox.ab1 ratR.one _ (ab_self _ one_nn) (re4_ab _ _ _ _ (lq_un x _ ux) (lq_un t _ ut) (lq_un y _ uy) (lq_un t _ ut))).1,
   fun t t' x y k => by
    show ratR.add ratR.one (ratR.neg (tv τ t' x y)) = ratR.add ratR.one (ratR.neg (tv τ t y x))
    rw [tv_fl τ t t' x y (k _ hτ.2.1) (k _ hτ.2.2)]⟩

/-- a product of such defects, with repetitions -/
def dl : List (Nat × Nat × Nat) → MP
  | [] => mpC ratR.one
  | τ :: l => mpMul (dt M S τ) (dl l)
def dv : List (Nat × Nat × Nat) → Cf → Cf → Cf → Q
  | [] => fun _ _ _ => ratR.one
  | τ :: l => fun t x y => ratR.mul (ratR.add ratR.one (ratR.neg (tv τ t x y))) (dv l t x y)

theorem wg_dl : ∀ l : List (Nat × Nat × Nat), (∀ τ, τ ∈ l → τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M) → Wg M S (dl M S l) (dv l)
  | [], _ => wg_one M S
  | τ :: l, h => wg_mul M S _ _ _ _ (wg_def M S τ (h τ (List.Mem.head _))) (wg_dl l (fun a ha => h a (List.Mem.tail _ ha)))

variable (m : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat)) (hP : ∀ e, e ∈ Ps → Lt S e) (hT : ∀ τ, τ ∈ Ts → τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M)
  (w : MP) (v : Cf → Cf → Cf → Q) (hw : Wg M S w v)

include hP hT hw in
theorem kg_nn : Nn S (kg M S (2 * m + 2) g Ps Ts w) := fun x y hx hy ux uy => by
  show ratO.le ratR.zero (evC SU2.N (iL M (mpMul w (Fk M S (2 * m + 2) g Ps Ts))) (x ++ (y ++ [])))
  rw [apnil, iL_fz]
  refine int_pos M _ (fun t ht ut => ?_)
  rw [fz_val M _ t _ ht, evm, act_val M S (2 * m + 2) g Ps Ts hP hT t x y ht hx hy ut ux uy, hw.ev t x y ht hx hy ut ux uy]
  exact ratO.mul_nonneg _ _ (hw.nn t x y ht hx hy ut ux uy) (ratO.le_trans _ _ _ one_nn (e_low _ m))

/-- the two slabs -/
def Kt : Bool → MP
  | true => kg M S (2 * m + 2) g Ps Ts w
  | false => ker M S (2 * m + 2) g Ps Ts

theorem kt_pos (k : Nat) : Pos ratR ratO (F (val S (Kt M S m g Ps Ts w)) 0 (p2 k)) := by
  obtain ⟨n, e⟩ := p2_s k
  have o : ratO.le ratR.one (F (val S (Kt M S m g Ps Ts w)) 0 (p2 k)) := by
    rw [e]
    exact tr_ge S _ (ChessPlaq.kf_ge S (Kt M S m g Ps Ts w) (ker_ge M S m g Ps Ts) n)
  exact ⟨ratO.le_trans _ _ _ one_nn o, fun h => by
    rw [h] at o
    exact HaarGenS.one_ne (ratO.le_antisymm _ _ o one_nn)⟩

include hP hT hw in
/-- **the chessboard inequality for an insertion inside a step** -/
theorem chess (k : Nat) :
    ratO.le (ratR.mul (ChessWord.sq (F (val S (Kt M S m g Ps Ts w)) 1 (rm 0 k)) k) (F (val S (Kt M S m g Ps Ts w)) 0 (p2 k)))
      (ratR.mul (F (val S (Kt M S m g Ps Ts w)) (p2 k) 0) (ChessWord.sq (F (val S (Kt M S m g Ps Ts w)) 0 (p2 k)) k)) := by
  have sy : ∀ a, Sy S (Kt M S m g Ps Ts w a) := fun a => by
    cases a with
    | true => exact kg_sy M S (2 * m + 2) g Ps Ts hP hT w (fun t t' x y ht ht' hx hy ut ut' ux uy k => by
        rw [hw.ev t' x y ht' hx hy ut' ux uy, hw.ev t y x ht hy hx ut uy ux]
        exact hw.sy t t' x y k)
    | false => exact ker_sy M S (2 * m + 2) g Ps Ts hP hT
  have nn : ∀ a, Nn S (Kt M S m g Ps Ts w a) := fun a => by
    cases a with
    | true => exact kg_nn M S m g Ps Ts hP hT w v hw
    | false => exact fun x y hx hy ux uy => ratO.le_trans _ _ _ one_nn (ker_ge M S m g Ps Ts x y hx hy ux uy)
  exact ChessKer.chess S (Kt M S m g Ps Ts w) sy (ChessIns.v0 S _ nn) k (kt_pos M S m g Ps Ts w k)
end

/-- the plaquettes with one side in time at the sites and in the directions of a list -/
def tl (L : Tr) : List (Tr × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | e :: l => tz L e.1 e.2 :: tl L l

theorem tl_mem (L : Tr) (τ : Nat × Nat × Nat) : ∀ l : List (Tr × Nat), τ ∈ tl L l → ∃ e, e ∈ l ∧ τ = tz L e.1 e.2
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h =>
      obtain ⟨e, he, q⟩ := tl_mem L τ l h
      exact ⟨e, List.Mem.tail _ he, q⟩

/-- **products of defects of plaquettes in one step of the box** -/
theorem plaq (L : Tr) (σ : Tr → Nat × Nat → Q) (m : Nat) (g : Q) (l : List (Tr × Nat)) (hl : ∀ e, e ∈ l → In L e.1 ∧ e.2 < 3) (k : Nat) :
    ratO.le (ratR.mul (ChessWord.sq (F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) m g (Ps L σ) (Ts L) (dl (L.1 * L.2.1 * L.2.2) (Sl L) (tl L l)))) 1 (rm 0 k)) k)
        (F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) m g (Ps L σ) (Ts L) (dl (L.1 * L.2.1 * L.2.2) (Sl L) (tl L l)))) 0 (p2 k)))
      (ratR.mul (F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) m g (Ps L σ) (Ts L) (dl (L.1 * L.2.1 * L.2.2) (Sl L) (tl L l)))) (p2 k) 0)
        (ChessWord.sq (F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) m g (Ps L σ) (Ts L) (dl (L.1 * L.2.1 * L.2.2) (Sl L) (tl L l)))) 0 (p2 k)) k)) :=
  chess _ _ m g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) _ (dv (tl L l)) (wg_dl _ _ _ (fun τ hτ => by
    obtain ⟨e, he, q⟩ := tl_mem L τ l hτ
    rw [q]
    exact tz_lt L e.1 (hl e he).1 e.2 (hl e he).2)) k

end ChessTime
#print axioms ChessTime.wg_one
#print axioms ChessTime.wg_mul
#print axioms ChessTime.wg_def
#print axioms ChessTime.wg_dl
#print axioms ChessTime.kg_nn
#print axioms ChessTime.kt_pos
#print axioms ChessTime.chess
#print axioms ChessTime.tl_mem
#print axioms ChessTime.plaq
