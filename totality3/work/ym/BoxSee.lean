/-
  ym/BoxSee — T45, CL1-b3 (Band0, region of BandP, step 47m-15cq): **every configuration in a cell is near 1 when it is seen from one turned base**.
  A cell is given by four reference holonomies H, a rotation U of ym/TorBase and four pairs v with U H_d U* near tt(v_d).
    sees     a configuration whose links are near its holonomies G, with G near H, is near 1 when it is turned by U and seen from the base v
    one_t    the links of the tree are exactly 1 there
    ce_s ro_l   the shift and the length satisfy the hypotheses of ym/BoxUp for the half turn of ym/BoxRot; the bound itself is not put together here
  All cells use the same grid.  The hypothesis that one holonomy is away from the center enters through ym/TorBase; near the center another base is needed.
  The number of cells and the sum over the grid are not treated here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxHol

namespace BoxSee

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm RingShift TreeAll AxOne
open TorCurl (tt n2 pm)
open BoxAt (tB' u1)
open FreeLnk (Bx Tz)
open GaugeNear (di)
open CurlMove (m1)
open PlaqMove (Nb)
open AxisTurn (au)
open BoxTurn (yt gp Ad)
open BoxHol (cl v4 tB_cl)
open RotPiv (Inv)

/-- **the distance of three points** -/
theorem tri (a b c : H4 Q) (x y : Q) (h : ratO.le (qn ratR (di ratR a b)) x) (h' : ratO.le (qn ratR (di ratR b c)) y) : ratO.le (qn ratR (di ratR a c)) (ratR.add (ratR.add x x) (ratR.add y y)) := by
  have p := to_sub ratR ratO _ _ h
  have q := to_sub ratR ratO _ _ h'
  have z := PlaqQuad.qn0 ratR ratO (di ratR (di ratR a b) (di ratR b c))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ p p) (nn_add ratR ratO _ _ q q)) z) ?_
  cases a with | mk a0 a =>
  cases a
  cases b with | mk b0 b =>
  cases b
  cases c with | mk c0 c =>
  cases c
  dsimp only [di, qa, qg, qn, nr, dot, ad, ng]
  lib_ring

/-- the distance seen from the left -/
theorem m1_l (t a : H4 Q) (ht : qn ratR t = ratR.one) : qn ratR (m1 ratR (qm ratR (qc ratR t) a)) = qn ratR (di ratR a t) := by
  have e : m1 ratR (qm ratR (qc ratR t) a) = qm ratR (qc ratR t) (di ratR a t) := by
    have o : qo ratR = qm ratR (qc ratR t) t := (RectStokes.inv_l ratR t ht).symm
    unfold m1
    rw [o]
    cases t with | mk t0 t =>
    cases t
    cases a with | mk a0 a =>
    cases a
    apply h4_ext <;> (dsimp only [di, qa, qg, qm, qc, dot, cr, TwistGap.sc, ad, ng]; lib_ring)
  rw [e, qn_mul, RectStokes.qn_qc, ht, ratR.one_mul]

section
variable {i j : Nat}

/-- a relation of the values gives the relation of the choices -/
theorem cl_2 {A B : Type} (P : A → B → Prop) (d : Nat) (z : Bx i j) (a b : A) (a' b' : B) (h : d < 4 → P a a') (h' : P b b') : P (cl i j d z a b) (cl i j d z a' b') := by
  match d with
  | 0 =>
    show P (el a (fun _ => b) (sc i z.1)) (el a' (fun _ => b') (sc i z.1))
    cases sc i z.1 with
    | none => exact h (by decide)
    | some _ => exact h'
  | 1 =>
    show P (el a (fun _ => b) (sc j z.2.1)) (el a' (fun _ => b') (sc j z.2.1))
    cases sc j z.2.1 with
    | none => exact h (by decide)
    | some _ => exact h'
  | 2 =>
    show P (el a (fun _ => b) (sc j z.2.2.1)) (el a' (fun _ => b') (sc j z.2.2.1))
    cases sc j z.2.2.1 with
    | none => exact h (by decide)
    | some _ => exact h'
  | 3 =>
    show P (el a (fun _ => b) (sc j z.2.2.2)) (el a' (fun _ => b') (sc j z.2.2.2))
    cases sc j z.2.2.2 with
    | none => exact h (by decide)
    | some _ => exact h'
  | _ + 4 => exact h'

theorem tt1 : tt ratR u1 = qo ratR := rfl

variable (Y : Nat × Bx i j → H4 Q) (u : ∀ a, qn ratR (Y a) = ratR.one) (Y4 : ∀ d z, 4 ≤ d → Y (d, z) = qo ratR)
  (G H : Nat → H4 Q) (U : H4 Q) (k : Q) (hk : ratR.mul k (qn ratR U) = ratR.one) (v0 v1 v2 v3 : Q × Q)
  (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)

include u hk h0 h1 h2 h3 in
theorem yt_u (a : Nat × Bx i j) : qn ratR (yt v0 v1 v2 v3 k U Y a) = ratR.one :=
  RectStokes.un_mul ratR _ _ ((RectStokes.qn_qc ratR _).trans ((TorCurl.tt_u ratR _).trans (BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 a.1 a.2))) ((AxisTurn.au_n ratR U k hk _).trans (u a))

include hk in
/-- **the links of the tree** -/
theorem one_t (T : Trs i j) (hT : ∀ d z, Tz T d z → Y (d, z) = qo ratR) (d : Nat) (z : Bx i j) (h : Tz T d z) : (yt v0 v1 v2 v3 k U Y (d, z)).v = ⟨ratR.zero, ratR.zero, ratR.zero⟩ := by
  have a := hT d z h
  obtain ⟨m, hm, e1, e2⟩ := h
  have b := (T.hg m hm).2.2.2 (v0, v1, v2, v3)
  rw [e1, e2] at b
  have b' : tB' i v0 j v1 v2 v3 d z = u1 := b
  unfold BoxTurn.yt
  dsimp only
  rw [a, b', AxisTurn.au_1 ratR U k hk, RectStokes.qm_one, tt1]
  show ng ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ = _
  have z0 : ratR.neg ratR.zero = ratR.zero := by lib_ring
  show (⟨ratR.neg ratR.zero, ratR.neg ratR.zero, ratR.neg ratR.zero⟩ : V3 Q) = _
  rw [z0]

variable (e1 e2 e3 σ : Q) (σ0 : ratO.le ratR.zero σ)
  (hY : ∀ d z, d < 4 → ratO.le (qn ratR (di ratR (Y (d, z)) (cl i j d z (G d) (qo ratR)))) e1)
  (hG : ∀ d, d < 4 → ratO.le (qn ratR (di ratR (G d) (H d))) e2)
  (hH : ∀ d, d < 4 → ratO.le (qn ratR (di ratR (au ratR U k (H d)) (tt ratR (v4 v0 v1 v2 v3 d)))) e3)
  (hσ : ratO.le (ratR.add (ratR.add e1 e1) (ratR.add (ratR.add (ratR.add e2 e2) (ratR.add e3 e3)) (ratR.add (ratR.add e2 e2) (ratR.add e3 e3)))) (ratR.mul σ σ))

include Y4 hk h0 h1 h2 h3 σ0 hY hG hH hσ in
/-- **the configuration is near 1 when it is turned and seen from the base** -/
theorem sees (a : Nat × Bx i j) : Nb ratR ratO (m1 ratR (yt v0 v1 v2 v3 k U Y a)) σ := by
  obtain ⟨d, z⟩ := a
  refine ⟨σ0, ?_⟩
  have tu := (TorCurl.tt_u ratR _).trans (BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 d z)
  show ratO.le (qn ratR (m1 ratR (qm ratR (qc ratR (tt ratR (tB' i v0 j v1 v2 v3 d z))) (au ratR U k (Y (d, z)))))) _
  rw [m1_l _ _ tu]
  have ds : ∀ x : H4 Q, qn ratR (di ratR x x) = ratR.zero := fun x => by
    cases x with | mk x0 x =>
    cases x
    dsimp only [di, qa, qg, qn, nr, dot, ad, ng]
    lib_ring
  cases Nat.lt_or_ge d 4 with
  | inr h =>
    have b : tB' i v0 j v1 v2 v3 d z = u1 := by
      rw [tB_cl]
      match d with
      | 0 => exact absurd h (by decide)
      | 1 => exact absurd h (by decide)
      | 2 => exact absurd h (by decide)
      | 3 => exact absurd h (by decide)
      | _ + 4 => rfl
    rw [Y4 d z h, AxisTurn.au_1 ratR U k hk, b, tt1, ds]
    exact TwistGap.sq0 ratR ratO σ
  | inl h =>
    have E2 := ratO.le_trans _ _ _ (PlaqQuad.qn0 ratR ratO _) (hG d h)
    have E3 := ratO.le_trans _ _ _ (PlaqQuad.qn0 ratR ratO _) (hH d h)
    have A : ratO.le (qn ratR (di ratR (au ratR U k (Y (d, z))) (au ratR U k (cl i j d z (G d) (qo ratR))))) e1 := by
      rw [AxisTurn.au_di, AxisTurn.au_n ratR U k hk]
      exact hY d z h
    have B : ratO.le (qn ratR (di ratR (au ratR U k (cl i j d z (G d) (qo ratR))) (tt ratR (cl i j d z (v4 v0 v1 v2 v3 d) u1)))) (ratR.add (ratR.add e2 e2) (ratR.add e3 e3)) := by
      refine cl_2 (fun (x : H4 Q) (y : Q × Q) => ratO.le (qn ratR (di ratR (au ratR U k x) (tt ratR y))) (ratR.add (ratR.add e2 e2) (ratR.add e3 e3))) d z _ _ _ _ (fun _ => ?_) ?_
      · refine tri _ (au ratR U k (H d)) _ _ _ ?_ (hH d h)
        rw [AxisTurn.au_di, AxisTurn.au_n ratR U k hk]
        exact hG d h
      · show ratO.le (qn ratR (di ratR (au ratR U k (qo ratR)) (tt ratR u1))) _
        rw [AxisTurn.au_1 ratR U k hk, tt1, ds]
        exact nn_add ratR ratO _ _ (nn_add ratR ratO _ _ E2 E2) (nn_add ratR ratO _ _ E3 E3)
    rw [tB_cl]
    exact ratO.le_trans _ _ _ (tri _ _ _ _ _ A B) hσ

end

/-! ## the weight -/

open PivFun (su)
open GridBox
open BoxLow (nP)
open BoxRot (Ro)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (v0 v1 v2 v3 : Q × Q)
  (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)
  (a b c k : Q) (hk : ratR.mul k (qn ratR (⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ : H4 Q)) = ratR.one)

/-- the shift of the point, in the numbers of the grid -/
def ce (y : Nat × Bx i j → H4 Q) : Nat → Q := Ro S a b (ratR.mul k (ratR.mul c c)) (sh S v0 v1 v2 v3 y)

include hk in
/-- the hypothesis of ym/BoxUp on the shift -/
theorem ce_s (y : Nat × Bx i j → H4 Q) (x : Nat → Q) (l : Nat) (hl : l < T.b + S.b) :
    Ro S a b (ratR.mul k (ratR.mul c c)) (fun m => ratR.add (x m) (ce S v0 v1 v2 v3 a b c k y m)) l = ratR.add (Ro S a b (ratR.mul k (ratR.mul c c)) x l) (sh S v0 v1 v2 v3 y l) :=
  BoxRot.ro_sh S a b _ (BoxTurn.t_1 a b c k hk) x _ l hl

include hk in
/-- the hypothesis of ym/BoxUp on the length -/
theorem ro_l (f : Nat → Q) : su (T.b + S.b) (fun l => ratR.mul (Ro S a b (ratR.mul k (ratR.mul c c)) f l) (Ro S a b (ratR.mul k (ratR.mul c c)) f l)) = su (T.b + S.b) (fun l => ratR.mul (f l) (f l)) :=
  BoxRot.ro_su S a b _ (BoxTurn.t_1 a b c k hk) f

end

end BoxSee
#print axioms BoxSee.tri
#print axioms BoxSee.m1_l
#print axioms BoxSee.cl_2
#print axioms BoxSee.tt1
#print axioms BoxSee.yt_u
#print axioms BoxSee.one_t
#print axioms BoxSee.sees
#print axioms BoxSee.ce_s
#print axioms BoxSee.ro_l
