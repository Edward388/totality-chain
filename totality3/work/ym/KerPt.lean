/-
  ym/KerPt — T45, CL1-b3 (Band0, region of BandP, step 47m-12m): the kernel of the box with the root fixed against the exponential of the energy of a step.
  A point is (h, x), h the time links without the root and x the links of the slice.  The tree links are the first m links of the slice.
    LL       the numbers t = (1 - re)/2 of the first m links, each repeated k times
    p_ll     the product of the factors 1 - t is the polynomial weight of ym/TreeTail
    bt_ll    **for k = 4 n the exponent Σ t (1 - t) is n Σ |im|²**, the tree term in ym/EnBase.E0
    arg      the argument of the truncated exponential of the box is 4 M - 2 (M - Σ), the energy of the plaquettes
    vp_e     the kernel of ym/TreeKer at two points is e d times the weights times E(4 M - 2 (M - Σ))
    v_up     **the kernel is at most c^(j) e d' E(Ma - E0) at all points**, with Ma = K₀ + 4 M and E(K₀) in front
    v_low    **E(Ma - E0) is at most c^(j) E(3 Σ t²) times the kernel, where the tree links have t ≤ 1/2**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TreeExp
import ym.TreeKer
import ym.EnBase
import ym.TreeTail

namespace KerPt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn qm qc)
open SheetSum (qo)
open GaussSum CellLoss
open SliceGp (Un Cf vl unG ax)
open FlatStep (ac)
open GaugeAct (ga ul Cl)
open BallMass (hx1 hx0 hx2)
open TreeTail (ps)
open TreeWt (Pr tw)
open ShiftNear (im)
open SU2Char (cN)
open ExpGain (ex ex_nn)
open ExpSwap (Bd)
open TreeExp
open StepForm (Ix cfg tq px py Ts Mc)
open FlatStep (pl)
open EnBase (Cp E0)

/-! ## the numbers of the tree links -/

/-- 1 - (1 + re)/2 -/
def tt (u : Un ratR) : Q := ratR.add ratR.one (ratR.neg (hx1 u))

def rep (t : Q) : Nat → List Q
  | 0 => []
  | k + 1 => t :: rep t k
/-- the numbers of the first m entries, each k times -/
def LL (k : Nat) : Nat → (Nat → Un ratR) → List Q
  | 0, _ => []
  | m + 1, f => rep (tt (f 0)) k ++ LL k m (fun i => f (i + 1))
/-- the sum over the first m entries -/
def Sr : Nat → (Nat → Q) → Q
  | 0, _ => ratR.zero
  | m + 1, g => ratR.add (g 0) (Sr m (fun i => g (i + 1)))
/-- the first m links -/
def tl : Nat → (Nat → Nat) → List Nat
  | 0, _ => []
  | m + 1, e => e 0 :: tl m (fun i => e (i + 1))

theorem sm_tl (g : Nat → Q) : ∀ m e, sm ratR g (tl m e) = Sr m (fun i => g (e i))
  | 0, _ => rfl
  | m + 1, e => congrArg (ratR.add (g (e 0))) (sm_tl g m (fun i => e (i + 1)))
theorem mem_tl : ∀ m e i, i < m → e i ∈ tl m e
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, _, 0, _ => List.Mem.head _
  | m + 1, e, i + 1, h => List.Mem.tail _ (mem_tl m (fun i => e (i + 1)) i (Nat.lt_of_succ_lt_succ h))
theorem tl_mem : ∀ m e j, j ∈ tl m e → ∃ i, i < m ∧ j = e i
  | 0, _, _, h => nomatch h
  | m + 1, e, j, h => by
    cases h with
    | head => exact ⟨0, Nat.succ_pos m, rfl⟩
    | tail _ h =>
      obtain ⟨i, a, b⟩ := tl_mem m (fun i => e (i + 1)) j h
      exact ⟨i + 1, Nat.succ_lt_succ a, b⟩

theorem z0 (x : Q) : ratR.add ratR.zero x = x := by lib_ring

theorem mem_ap {A : Type} (a : A) (m : List A) : ∀ l : List A, a ∈ l ++ m → a ∈ l ∨ a ∈ m
  | [], h => Or.inr h
  | b :: l, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h =>
      cases mem_ap a m l h with
      | inl g => exact Or.inl (List.Mem.tail _ g)
      | inr g => exact Or.inr g

theorem p_app (l' : List Q) : ∀ l, P (l ++ l') = ratR.mul (P l) (P l')
  | [] => (ratR.one_mul _).symm
  | t :: l => by
    show ratR.mul (ratR.add ratR.one (ratR.neg t)) (P (l ++ l')) = ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg t)) (P l)) (P l')
    rw [p_app l' l]
    generalize P l = a
    generalize P l' = b
    lib_ring
theorem s1_app (l' : List Q) : ∀ l, S1 (l ++ l') = ratR.add (S1 l) (S1 l')
  | [] => (z0 _).symm
  | t :: l => by
    show ratR.add t (S1 (l ++ l')) = ratR.add (ratR.add t (S1 l)) (S1 l')
    rw [s1_app l' l]
    generalize S1 l = a
    generalize S1 l' = b
    lib_ring
theorem s2_app (l' : List Q) : ∀ l, S2 (l ++ l') = ratR.add (S2 l) (S2 l')
  | [] => (z0 _).symm
  | t :: l => by
    show ratR.add (ratR.mul t t) (S2 (l ++ l')) = ratR.add (ratR.add (ratR.mul t t) (S2 l)) (S2 l')
    rw [s2_app l' l]
    generalize S2 l = a
    generalize S2 l' = b
    lib_ring
theorem bt_app (l l' : List Q) : Bt (l ++ l') = ratR.add (Bt l) (Bt l') := by
  unfold TreeExp.Bt
  rw [s1_app, s2_app]
  generalize S1 l = a
  generalize S1 l' = b
  generalize S2 l = c
  generalize S2 l' = d
  lib_ring

theorem p_rep (u : Un ratR) : ∀ k, P (rep (tt u) k) = ps k u
  | 0 => rfl
  | k + 1 => by
    show ratR.mul (ratR.add ratR.one (ratR.neg (ratR.add ratR.one (ratR.neg (hx1 u))))) (P (rep (tt u) k)) = ratR.mul (hx1 u) (ps k u)
    rw [p_rep u k]
    generalize ps k u = a
    generalize hx1 u = b
    lib_ring
theorem bt_rep (t : Q) : ∀ k, Bt (rep t k) = ratR.mul (cN ratR k) (ratR.add t (ratR.neg (ratR.mul t t)))
  | 0 => by
    show ratR.add ratR.zero (ratR.neg ratR.zero) = ratR.mul ratR.zero _
    lib_ring
  | k + 1 => by
    have e : Bt (rep t (k + 1)) = ratR.add (ratR.add t (ratR.neg (ratR.mul t t))) (Bt (rep t k)) := by
      unfold TreeExp.Bt
      show ratR.add (ratR.add t (S1 (rep t k))) (ratR.neg (ratR.add (ratR.mul t t) (S2 (rep t k)))) = _
      generalize S1 (rep t k) = a
      generalize S2 (rep t k) = b
      lib_ring
    rw [e, bt_rep t k]
    show _ = ratR.mul (ratR.add ratR.one (cN ratR k)) _
    generalize cN ratR k = a
    lib_ring

/-- **the product is the polynomial weight** -/
theorem p_ll (k : Nat) : ∀ m f, P (LL k m f) = Pr m (fun i => ps k (f i))
  | 0, _ => rfl
  | m + 1, f => by
    show P (rep (tt (f 0)) k ++ LL k m (fun i => f (i + 1))) = ratR.mul (ps k (f 0)) (Pr m (fun i => ps k (f (i + 1))))
    rw [p_app, p_rep, p_ll k m]

/-- 4 t (1 - t) = |im|² -/
theorem t4im (u : Un ratR) : ratR.mul (cN ratR 4) (ratR.add (tt u) (ratR.neg (ratR.mul (tt u) (tt u)))) = qn ratR (im ratR u.1) := by
  have h := u.2
  have hf : ratR.add WedgeLoss.hf WedgeLoss.hf = ratR.one := WedgeLoss.hf2
  have q : qn ratR (im ratR u.1) = ratR.add (qn ratR u.1) (ratR.neg (ratR.mul u.1.w u.1.w)) := by
    dsimp only [qn, ShiftNear.im, TwistGap.nr, TwistGap.dot]
    lib_ring
  rw [q, h]
  show ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (ratR.add (ratR.add ratR.one (ratR.neg (ratR.mul WedgeLoss.hf (ratR.add ratR.one u.1.w))))
    (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul WedgeLoss.hf (ratR.add ratR.one u.1.w)))) (ratR.add ratR.one (ratR.neg (ratR.mul WedgeLoss.hf (ratR.add ratR.one u.1.w))))))) = _
  generalize u.1.w = w
  generalize WedgeLoss.hf = c at hf
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add ratR.one w) (ratR.add c c)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul (ratR.add ratR.one w) (ratR.add c c))))) (by lib_ring) ?_
  rw [hf]
  lib_ring

/-- **the exponent of the tree** -/
theorem bt_ll (n : Nat) : ∀ m f, Bt (LL (n * 4) m f) = ratR.mul (cN ratR n) (Sr m (fun i => qn ratR (im ratR (f i).1)))
  | 0, _ => by
    show ratR.add ratR.zero (ratR.neg ratR.zero) = ratR.mul _ ratR.zero
    lib_ring
  | m + 1, f => by
    show Bt (rep (tt (f 0)) (n * 4) ++ LL (n * 4) m (fun i => f (i + 1))) = ratR.mul (cN ratR n) (ratR.add (qn ratR (im ratR (f 0).1)) (Sr m (fun i => qn ratR (im ratR (f (i + 1)).1))))
    rw [bt_app, bt_rep, bt_ll n m, SU2CharExp.cN_mul, ← t4im]
    generalize tt (f 0) = a
    generalize Sr m (fun i => qn ratR (im ratR (f (i + 1)).1)) = b
    lib_ring

theorem tt_b (u : Un ratR) : ratO.le ratR.zero (tt u) ∧ ratO.le (tt u) ratR.one :=
  ⟨to_sub ratR ratO _ _ (hx2 u), of_cert ratR ratO _ _ _ (hx0 u) (by
    unfold tt
    generalize hx1 u = a
    lib_ring)⟩

theorem all_ll (Z : Q → Prop) (k : Nat) : ∀ m f, (∀ i, i < m → Z (tt (f i))) → ∀ t, t ∈ LL k m f → Z t
  | 0, _, _, _, h => nomatch h
  | m + 1, f, H, t, h => by
    have r : ∀ (l : List Q), (∀ s, s ∈ l → Z s) → ∀ k, ∀ s, s ∈ rep (tt (f 0)) k ++ l → Z s := fun l hl k => by
      induction k with
      | zero => exact hl
      | succ k ih =>
        intro s hs
        cases hs with
        | head => exact H 0 (Nat.succ_pos m)
        | tail _ hs => exact ih s hs
    exact r _ (all_ll Z k m (fun i => f (i + 1)) (fun i hi => H (i + 1) (Nat.succ_lt_succ hi))) k t h

/-! ## the argument of the exponential -/

section
variable (nl m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P0 : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < nl) (hP : ∀ p, p ∈ P0 → Cl nl s t p)

/-- the plaquettes of a step between two points -/
def Tp (x y : Cp nl m) : Q := Ts ratR a b s t L P0 (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2)))

include hL hP in
/-- **the argument** -/
theorem arg (x y : Cp nl m) : ratR.add (ax ratR (ratR.add a a) (ratR.add b b) L P0 nl x.2 (ga m nl s t y.1 y.2)) (TrunStep.Mx (ratR.add a a) (ratR.add b b) L P0) =
    ratR.add (ratR.add (Tp nl m a b s t L P0 x y) (Tp nl m a b s t L P0 x y)) (ratR.add (Mc ratR a b L P0) (Mc ratR a b L P0)) := by
  have u : ∀ i, qn ratR (vl ratR m y.1 i) = ratR.one := SliceGp.vl_un ratR m y.1
  have e2 : FlatStep.up ratR P0 (vl ratR nl (ga m nl s t y.1 y.2)) = FlatStep.up ratR P0 (vl ratR nl y.2) := GaugeAct.sm_cgm _ _ P0 (fun p hp => by
    obtain ⟨l1, l2, l3, l4, c1, c2, c3, c4⟩ := hP p hp
    unfold FlatStep.pl
    rw [GaugeAct.vl_ga m nl s t y.1 y.2 _ l1, GaugeAct.vl_ga m nl s t y.1 y.2 _ l2, GaugeAct.vl_ga m nl s t y.1 y.2 _ l3, GaugeAct.vl_ga m nl s t y.1 y.2 _ l4, c1, c2, c3, c4]
    exact GaugeAct.pe _ _ _ _ _ _ _ _ (u _) (u _) (u _) (u _))
  have e := StepForm.act ratR (ratR.add a a) (ratR.add b b) s t L P0 (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2) (vl ratR nl (ga m nl s t y.1 y.2)) e2
    (fun l hl => GaugeAct.vl_ga m nl s t y.1 y.2 l (hL l hl))
  show ratR.add (ac ratR (ratR.add a a) (ratR.add b b) L P0 (vl ratR nl x.2) (vl ratR nl (ga m nl s t y.1 y.2))) _ = _
  rw [e]
  unfold Tp StepForm.Ts StepForm.Mc TrunStep.Mx
  generalize sm ratR (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2))) (L.map (tq s t)) = x1
  generalize sm ratR (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2))) (P0.map px) = x2
  generalize sm ratR (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2))) (P0.map py) = x3
  generalize cN ratR L.length = x4
  generalize cN ratR P0.length = x5
  lib_ring

/-! ## the kernel -/

variable (k0 : Nat) (d e : Q) (Kt : Nat)

/-- the weight of the tree links of a slice -/
def fi (x : Cf ratR nl) : Q := tw (ps (k0 * 4)) nl m (fun i => i) x
/-- **the kernel with the root fixed** -/
def Vp : Cp nl m → Cp nl m → Q := TreeKer.V ratR (fi nl m k0) (TrunStep.Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt) (ga m nl s t) d e
/-- the numbers of the tree links of two points -/
def lx (x y : Cp nl m) : List Q := LL (k0 * 4) m (ul nl x.2) ++ LL (k0 * 4) m (ul nl y.2)
/-- the argument -/
def ar (x y : Cp nl m) : Q := ratR.add (ratR.add (Tp nl m a b s t L P0 x y) (Tp nl m a b s t L P0 x y)) (ratR.add (Mc ratR a b L P0) (Mc ratR a b L P0))

include hL hP in
theorem vp_e (x y : Cp nl m) : Vp nl m a b s t L P0 k0 d e Kt x y = ratR.mul (ratR.mul e d) (ratR.mul (P (lx nl m k0 x y)) (ex Kt (ar nl m a b s t L P0 x y))) := by
  have h : TrunStep.Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x.2 (ga m nl s t y.1 y.2) = ex Kt (ar nl m a b s t L P0 x y) := by
    refine (TrunStep.po_cof _ _ _).trans ?_
    rw [arg nl m a b s t L P0 hL hP x y]
    rfl
  unfold lx
  rw [p_app, p_ll, p_ll]
  show ratR.mul (ratR.mul e d) (ratR.mul (ratR.mul (fi nl m k0 x.2) (fi nl m k0 y.2)) (TrunStep.Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x.2 (ga m nl s t y.1 y.2))) = _
  rw [h]
  rfl

/-- the constant in front of the energy -/
def Ma (K0 : Q) : Q := ratR.add K0 (ratR.add (ratR.add (Mc ratR a b L P0) (Mc ratR a b L P0)) (ratR.add (Mc ratR a b L P0) (Mc ratR a b L P0)))

/-- **the energy with the tree term is the argument minus the exponent of the tree** -/
theorem en_a (K0 : Q) (x y : Cp nl m) : ratR.add (Ma a b L P0 K0) (ratR.neg (E0 nl m a b (cN ratR k0) s t L P0 (tl m (fun i => i)) x y)) =
    ratR.add (ratR.add K0 (ar nl m a b s t L P0 x y)) (ratR.neg (Bt (lx nl m k0 x y))) := by
  have g : ∀ z : Cf ratR nl, sm ratR (fun i => qn ratR (im ratR (vl ratR nl z i))) (tl m (fun i => i)) = Sr m (fun i => qn ratR (im ratR (ul nl z i).1)) := fun z => by
    rw [sm_tl]
    refine sr_cg m _ _ (fun i => ?_)
    rw [GaugeAct.ul_vl]
  unfold lx
  rw [bt_app, bt_ll, bt_ll, ← g x.2, ← g y.2]
  unfold ar Ma EnBase.E0 Tp
  generalize sm ratR (fun i => qn ratR (im ratR (vl ratR nl x.2 i))) (tl m (fun i => i)) = x1
  generalize sm ratR (fun i => qn ratR (im ratR (vl ratR nl y.2 i))) (tl m (fun i => i)) = x2
  generalize Ts ratR a b s t L P0 (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2))) = x3
  generalize Mc ratR a b L P0 = x4
  generalize cN ratR k0 = x5
  lib_ring
where
  sr_cg : ∀ (m : Nat) (f g : Nat → Q), (∀ i, f i = g i) → Sr m f = Sr m g
    | 0, _, _, _ => rfl
    | m + 1, f, g, h => by
      show ratR.add (f 0) (Sr m (fun i => f (i + 1))) = ratR.add (g 0) (Sr m (fun i => g (i + 1)))
      rw [h 0, sr_cg m _ _ (fun i => h (i + 1))]

variable (M ε K0 : Q) (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε) (hK : Bd M K0)
  (hw : ∀ x y : Cp nl m, Bd M (ar nl m a b s t L P0 x y)) (hz : ∀ x y : Cp nl m, Bd M (ratR.add (Ma a b L P0 K0) (ratR.neg (E0 nl m a b (cN ratR k0) s t L P0 (tl m (fun i => i)) x y))))

include hL hP hM hε hK hw hz in
/-- **the kernel is at most the exponential of the energy** -/
theorem v_up (T : T4 M ε Kt) (hd : ratR.mul e d = ex Kt K0) (x y : Cp nl m) (hS : ratO.le (S1 (lx nl m k0 x y)) M) :
    ratO.le (Vp nl m a b s t L P0 k0 d e Kt x y) (ratR.mul (cp ε ((lx nl m k0 x y).length + 1)) (ex Kt (ratR.add (Ma a b L P0 K0) (ratR.neg (E0 nl m a b (cN ratR k0) s t L P0 (tl m (fun i => i)) x y))))) := by
  have u1 : Un1 (lx nl m k0 x y) := un_lx x y
  have z := hz x y
  rw [en_a] at z ⊢
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (TreeExp.up M ε hM hε Kt T (lx nl m k0 x y) u1 hS K0 (ar nl m a b s t L P0 x y) _ hK (hw x y) rfl z)
  rw [vp_e nl m a b s t L P0 hL hP, hd]
  generalize ex Kt K0 = x1
  generalize P (lx nl m k0 x y) = x2
  generalize ex Kt (ar nl m a b s t L P0 x y) = x3
  lib_ring
where
  un_lx (x y : Cp nl m) : Un1 (lx nl m k0 x y) := fun t ht => by
    cases mem_ap _ _ _ ht with
    | inl h => exact all_ll (fun t => ratO.le ratR.zero t ∧ ratO.le t ratR.one) _ m _ (fun i _ => tt_b _) t h
    | inr h => exact all_ll (fun t => ratO.le ratR.zero t ∧ ratO.le t ratR.one) _ m _ (fun i _ => tt_b _) t h

include hL hP hM hε hK hw hz in
/-- **the exponential of the energy is at most the kernel, near 1 on the tree** -/
theorem v_low (N : Nat) (T : T4 M ε (N + 1)) (hd : ratR.mul e d = ex (N + 1) K0) (x y : Cp nl m) (hf : Hf (lx nl m k0 x y)) (hS : ratO.le (S3 (lx nl m k0 x y)) M) (h6 : ratO.le (S6 (lx nl m k0 x y)) M)
    (hz1 : ratO.le (ratR.add K0 (ar nl m a b s t L P0 x y)) M) :
    ratO.le (ex (N + 1) (ratR.add (Ma a b L P0 K0) (ratR.neg (E0 nl m a b (cN ratR k0) s t L P0 (tl m (fun i => i)) x y))))
      (ratR.mul (cp ε ((lx nl m k0 x y).length + 2)) (ratR.mul (Vp nl m a b s t L P0 k0 d e (N + 1) x y) (ex (N + 1) (S6 (lx nl m k0 x y))))) := by
  have z := hz x y
  rw [en_a] at z ⊢
  refine ratO.le_trans _ _ _ (TreeExp.low M ε hM hε N T (lx nl m k0 x y) hf hS h6 K0 (ar nl m a b s t L P0 x y) _ hK (hw x y) rfl hz1 z) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [vp_e nl m a b s t L P0 hL hP, hd]
  generalize ex (N + 1) K0 = x1
  generalize P (lx nl m k0 x y) = x2
  generalize ex (N + 1) (ar nl m a b s t L P0 x y) = x3
  generalize ex (N + 1) (S6 (lx nl m k0 x y)) = x4
  generalize cp ε ((lx nl m k0 x y).length + 2) = x5
  lib_ring
end

end KerPt
#print axioms KerPt.sm_tl
#print axioms KerPt.mem_tl
#print axioms KerPt.tl_mem
#print axioms KerPt.p_app
#print axioms KerPt.s1_app
#print axioms KerPt.s2_app
#print axioms KerPt.bt_app
#print axioms KerPt.p_rep
#print axioms KerPt.bt_rep
#print axioms KerPt.p_ll
#print axioms KerPt.t4im
#print axioms KerPt.bt_ll
#print axioms KerPt.tt_b
#print axioms KerPt.all_ll
#print axioms KerPt.arg
#print axioms KerPt.vp_e
#print axioms KerPt.en_a
#print axioms KerPt.v_up
#print axioms KerPt.v_low
#print axioms KerPt.z0
#print axioms KerPt.mem_ap
