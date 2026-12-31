/-
  ym/ChartSum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 5): the sums over a slice are sums over
  the chart of ym/KerChart.
    ch_sum     **for a gauge invariant polynomial the sum over the slice is the sum over the three closing links x and the 2 m coordinates y**
    ch_pow     the powers of a gauge invariant kernel are the powers of the kernel in the chart
    ch_T, ch_S the trace and the sum of the squares
    los_c      a constant factor of the kernel does not change the loss
    los_box    **a loss of the kernel Kc in the chart is a loss of the kernel of the slice with the gauge links summed**
  So the comparison of ym/MixGrid can be made in the chart.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.KerChart
import ym.HolLoss

namespace ChartSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open GaussSum (sm)
open CellLoss (pow)
open SliceGp (Un Cf unG cfG)
open TrunStep (Mx Ve cof)
open GaugeAct (Va)
open CubeMono (I I_cg I_c)
open PolyInv (Ri Li)
open LinkInv (Pd wn ln PN conf)
open PolyMap (pn_le pn_mu pn_sm)
open PolyLoss (TK tk_x tk_y tk_d tk_pow)
open PushProd (ww px I_pr)
open GaugeAct (ga)
open GaugeFix (Tree fix)
open FlatLoss (join I_two)
open HolLoss (pn_joiny)
open ModeProd (Los T S)
open FlatChart (hc)
open KerChart (emb Kc)
open KerCont (K0)

/-! ## a constant factor -/

section
variable {A : Type} (w : A → Q) (l : List A) (V : A → A → Q) (c : Q)

def cc (c : Q) : Nat → Q
  | 0 => c
  | n + 1 => ratR.mul c (cc c n)

theorem cc_pos (hc : Pos ratR ratO c) : ∀ n, Pos ratR ratO (cc c n)
  | 0 => hc
  | n + 1 => B2Box.pos_mul ratR ratO _ _ hc (cc_pos hc n)

theorem pow_c : ∀ n x y, pow ratR w (fun x y => ratR.mul c (V x y)) l n x y = ratR.mul (cc c n) (pow ratR w V l n x y)
  | 0, _, _ => rfl
  | n + 1, x, y => by
    show I ratR w l (fun z => ratR.mul (ratR.mul c (V x z)) (pow ratR w (fun x y => ratR.mul c (V x y)) l n z y)) = ratR.mul (ratR.mul c (cc c n)) (I ratR w l (fun z => ratR.mul (V x z) (pow ratR w V l n z y)))
    rw [← I_c]
    refine I_cg ratR w l _ _ (fun z => ?_)
    rw [pow_c n z y]
    generalize pow ratR w V l n z y = u
    generalize V x z = v
    generalize cc c n = k
    lib_ring

theorem T_c (n : Nat) : T w l (fun x y => ratR.mul c (V x y)) n = ratR.mul (cc c n) (T w l V n) := by
  show I ratR w l (fun p => pow ratR w (fun x y => ratR.mul c (V x y)) l n p p) = ratR.mul (cc c n) (I ratR w l (fun p => pow ratR w V l n p p))
  rw [← I_c]
  exact I_cg ratR w l _ _ (fun p => pow_c w l V c n p p)

theorem S_c (n : Nat) : S w l (fun x y => ratR.mul c (V x y)) n = ratR.mul (ratR.mul (cc c n) (cc c n)) (S w l V n) := by
  show I ratR w l (fun p => I ratR w l (fun q => ratR.mul (pow ratR w (fun x y => ratR.mul c (V x y)) l n p q) (pow ratR w (fun x y => ratR.mul c (V x y)) l n p q))) =
    ratR.mul (ratR.mul (cc c n) (cc c n)) (I ratR w l (fun p => I ratR w l (fun q => ratR.mul (pow ratR w V l n p q) (pow ratR w V l n p q))))
  rw [← I_c]
  refine I_cg ratR w l _ _ (fun p => ?_)
  show _ = ratR.mul (ratR.mul (cc c n) (cc c n)) (I ratR w l (fun q => ratR.mul (pow ratR w V l n p q) (pow ratR w V l n p q)))
  rw [← I_c]
  refine I_cg ratR w l _ _ (fun q => ?_)
  rw [pow_c w l V c n p q]
  generalize pow ratR w V l n p q = u
  generalize cc c n = k
  lib_ring

/-- **a constant factor does not change the loss** -/
theorem los_c (hc : Pos ratR ratO c) (n : Nat) (R : Q) (h : Los w l (fun x y => ratR.mul c (V x y)) n R) : Los w l V n R := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [T_c, S_c] at h2
  have k := cc_pos c hc n
  refine B3Box.cancelN ratR ratO _ _ _ (B2Box.pos_mul ratR ratO _ _ k k) ?_
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ h2 (R2aAbs.leq ratR ratO _ _ ?_))
  · generalize T w l V n = t
    generalize cc c n = k
    lib_ring
  · generalize S w l V n = t
    generalize cc c n = k
    lib_ring
end

/-! ## the sums in the chart -/

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (w1 : sm ratR w l = ratR.one) (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f)
  (q m v : Nat) (s t : Nat → Nat) (T0 : Tree v m s t)

/-- the weight and the points of the chart -/
def uw : Cf ratR 3 × Cf ratR (m + m) → Q := ww ratR (wn w 3) (wn w (m + m))
def ul : List (Cf ratR 3 × Cf ratR (m + m)) := px (ln l (m + m)) (ln l 3)

include w1 hq T0 in
/-- **the sum over the slice is the sum over the chart** -/
theorem ch_sum (F : Cf ratR (m + m + 3 + m) → Q) (P : PN E (m + m + 3 + m) F) (H : ∀ h z, F (ga v (m + m + 3 + m) s t h z) = F z) :
    I ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) F = I ratR (uw w m) (ul l m) (fun z => F (emb q m z)) := by
  have P1 := pn_joiny E (m + m + 3) m (cfG ratR m).on F P
  refine (fix v w l w1 E hq (m + m + 3) m s t F T0 P H).trans ((I_two w l (m + m) 3 (fun y => F (join (m + m + 3) m (cfG ratR m).on y))).trans ?_)
  refine (I_pr ratR (wn w 3) (ln l 3) (wn w (m + m)) (ln l (m + m)) (fun p => F (join (m + m + 3) m (cfG ratR m).on (join (m + m) 3 p.1 p.2)))).trans
    (Eq.trans (I_cg ratR (wn w 3) (ln l 3) _ _ (fun x => ?_)) (I_pr ratR (wn w 3) (ln l 3) (wn w (m + m)) (ln l (m + m)) (fun z => F (emb q m z))).symm)
  exact (FlatChart.inv q m E (wn w (m + m)) (ln l (m + m)) (conf w l E hq (m + m)) x (fun y => F (join (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y)))
    (pn_joiny E (m + m) 3 x _ P1)).1.symm

variable (a : Nat) (ha : a + a ≤ E) (V : Cf ratR (m + m + 3 + m) → Cf ratR (m + m + 3 + m) → Q) (hV : TK a (m + m + 3 + m) V)
  (H1 : ∀ h x y, V (ga v (m + m + 3 + m) s t h x) y = V x y) (H2 : ∀ h x y, V x (ga v (m + m + 3 + m) s t h y) = V x y)

/-- the kernel in the chart -/
def Vc : Cf ratR 3 × Cf ratR (m + m) → Cf ratR 3 × Cf ratR (m + m) → Q := fun z z' => V (emb q m z) (emb q m z')

section
variable (n : Nat) (w' : Cf ratR n → Q) (l' : List (Cf ratR n)) (U : Cf ratR n → Cf ratR n → Q)
theorem pow_i1 (h1 : ∀ h x y, U (ga v n s t h x) y = U x y) : ∀ k h x y, pow ratR w' U l' k (ga v n s t h x) y = pow ratR w' U l' k x y
  | 0, h, x, y => h1 h x y
  | k + 1, h, x, y => I_cg ratR w' l' (fun z => ratR.mul (U (ga v n s t h x) z) (pow ratR w' U l' k z y)) (fun z => ratR.mul (U x z) (pow ratR w' U l' k z y)) (fun z => by rw [h1])
theorem pow_i2 (h2 : ∀ h x y, U x (ga v n s t h y) = U x y) : ∀ k h x y, pow ratR w' U l' k x (ga v n s t h y) = pow ratR w' U l' k x y
  | 0, h, x, y => h2 h x y
  | k + 1, h, x, y => I_cg ratR w' l' (fun z => ratR.mul (U x z) (pow ratR w' U l' k z (ga v n s t h y))) (fun z => ratR.mul (U x z) (pow ratR w' U l' k z y)) (fun z => by rw [pow_i2 h2 k h z y])
end

include w1 hq T0 ha hV H1 H2 in
/-- **the powers in the chart** -/
theorem ch_pow : ∀ k z z', pow ratR (uw w m) (Vc q m V) (ul l m) k z z' = pow ratR (wn w (m + m + 3 + m)) V (ln l (m + m + 3 + m)) k (emb q m z) (emb q m z')
  | 0, _, _ => rfl
  | k + 1, z, z' => by
    have p := ch_sum w l w1 E hq q m v s t T0 (fun p => ratR.mul (V (emb q m z) p) (pow ratR (wn w (m + m + 3 + m)) V (ln l (m + m + 3 + m)) k p (emb q m z')))
      (pn_le (a + a) E ha _ _ (pn_mu a a _ _ _ (tk_y a _ V _ hV) (tk_x a _ _ _ (tk_pow _ _ _ a V hV k))))
      (fun h y => by
        show ratR.mul (V (emb q m z) (ga v (m + m + 3 + m) s t h y)) (pow ratR (wn w (m + m + 3 + m)) V (ln l (m + m + 3 + m)) k (ga v (m + m + 3 + m) s t h y) (emb q m z')) = _
        rw [H2, pow_i1 v s t _ _ _ V H1 k h y])
    refine Eq.trans ?_ p.symm
    exact I_cg ratR (uw w m) (ul l m) (fun z0 => ratR.mul (V (emb q m z) (emb q m z0)) (pow ratR (uw w m) (Vc q m V) (ul l m) k z0 z')) _ (fun z0 => by rw [ch_pow k z0 z'])

include w1 hq T0 ha hV H1 H2 in
theorem ch_T (k : Nat) : T (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) V k = T (uw w m) (ul l m) (Vc q m V) k := by
  refine (ch_sum w l w1 E hq q m v s t T0 (fun p => pow ratR (wn w (m + m + 3 + m)) V (ln l (m + m + 3 + m)) k p p)
    (pn_le (a + a) E ha _ _ (tk_d a _ _ (tk_pow _ _ _ a V hV k))) (fun h y => ?_)).trans
    (I_cg ratR (uw w m) (ul l m) _ (fun z => pow ratR (uw w m) (Vc q m V) (ul l m) k z z) (fun z => (ch_pow w l w1 E hq q m v s t T0 a ha V hV H1 H2 k z z).symm))
  exact (pow_i1 v s t _ _ _ V H1 k h y _).trans (pow_i2 v s t _ _ _ V H2 k h y y)

include w1 hq T0 ha hV H1 H2 in
theorem ch_S (k : Nat) : S (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) V k = S (uw w m) (ul l m) (Vc q m V) k := by
  have tp := tk_pow (m + m + 3 + m) (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) a V hV k
  have i1 := pow_i1 v s t _ (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) V H1 k
  have i2 := pow_i2 v s t _ (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) V H2 k
  have cp := ch_pow w l w1 E hq q m v s t T0 a ha V hV H1 H2 k
  show I ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (fun p => I ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (fun r =>
    ratR.mul (pow ratR (wn w (m + m + 3 + m)) V (ln l (m + m + 3 + m)) k p r) (pow ratR (wn w (m + m + 3 + m)) V (ln l (m + m + 3 + m)) k p r))) =
    I ratR (uw w m) (ul l m) (fun z => I ratR (uw w m) (ul l m) (fun z' => ratR.mul (pow ratR (uw w m) (Vc q m V) (ul l m) k z z') (pow ratR (uw w m) (Vc q m V) (ul l m) k z z')))
  generalize pow ratR (wn w (m + m + 3 + m)) V (ln l (m + m + 3 + m)) k = U at tp i1 i2 cp
  refine (ch_sum w l w1 E hq q m v s t T0 (fun p => I ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (fun r => ratR.mul (U p r) (U p r)))
    (pn_le (a + a) E ha _ _ (pn_sm (a + a) (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) _ (fun p r => ratR.mul (U p r) (U p r)) (fun r => pn_mu a a _ _ _ (tk_x a _ U r tp) (tk_x a _ U r tp))))
    (fun h y => I_cg ratR _ _ _ _ (fun r => by rw [i1 h y r]))).trans (I_cg ratR (uw w m) (ul l m) _ _ (fun z => ?_))
  refine (ch_sum w l w1 E hq q m v s t T0 (fun r => ratR.mul (U (emb q m z) r) (U (emb q m z) r))
    (pn_le (a + a) E ha _ _ (pn_mu a a _ _ _ (tk_y a _ U _ tp) (tk_y a _ U _ tp))) (fun h y => by
      show ratR.mul (U (emb q m z) (ga v (m + m + 3 + m) s t h y)) (U (emb q m z) (ga v (m + m + 3 + m) s t h y)) = _
      rw [i2 h (emb q m z) y])).trans (I_cg ratR (uw w m) (ul l m) _ _ (fun z' => ?_))
  rw [cp z z']

include w1 hq T0 ha hV H1 H2 in
/-- **a loss in the chart is a loss of the slice** -/
theorem ch_los (k : Nat) (R : Q) (h : Los (uw w m) (ul l m) (Vc q m V) k R) : Los (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) V k R := by
  refine ⟨h.1, ?_⟩
  rw [ch_T w l w1 E hq q m v s t T0 a ha V hV H1 H2 k, ch_S w l w1 E hq q m v s t T0 a ha V hV H1 H2 k]
  exact h.2
end

/-! ## the slice of the box -/

section
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w11 : sm ratR w1 l1 = ratR.one) (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (q m v : Nat) (s t : Nat → Nat) (T0 : Tree v m s t) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat)
  (hL : ∀ l, l ∈ L → l < m + m + 3 + m) (hP : ∀ p, p ∈ P → GaugeAct.Cl (m + m + 3 + m) s t p) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (ha : SliceLoss.dgr a b L P N + SliceLoss.dgr a b L P N ≤ E) (hE' : (m + m + 3 + m) * (SliceLoss.dgr a b L P N * 2) ≤ E)

/-- the kernel of the slice with the gauge links summed -/
def Wg : Cf ratR (m + m + 3 + m) → Cf ratR (m + m + 3 + m) → Q := GaugeProj.W ratR (wn w1 v) (ln l1 v) (Ve (m + m + 3 + m) a b L P N) (ga v (m + m + 3 + m) s t)

include w11 hq T0 hL hP a0 b0 ha hE' in
/-- **a loss of Kc in the chart is a loss of the kernel of the slice** -/
theorem los_box (k : Nat) (R : Q) (h : Los (uw w1 m) (ul l1 m) (Kc q m v s t a b L P N w1 l1) k R) :
    Los (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (Wg w1 l1 m v s t a b L P N) k R := by
  have H := conf w1 l1 E hq (m + m + 3 + m)
  have Hv := conf w1 l1 E hq v
  have U := LinkInv.wn_one w1 l1 w11 v
  obtain ⟨_, i2, i1⟩ := GaugeAct.slice v (m + m + 3 + m) s t a b L P hL hP (cof (Mx a b L P) N) (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) E ha H (wn w1 v) (ln l1 v) E hE' U Hv 0
  have tW := SliceTK.tk_W (m + m + 3 + m) v s t _ _ (SliceTK.tk_po (m + m + 3 + m) 4 _ (SliceTK.tk_ax (m + m + 3 + m) a b L P) (cof (Mx a b L P) N)) (wn w1 v) (ln l1 v)
  have kp := (KerCont.ker (m + m + 3 + m) a b L P a0 b0 N ratR.zero 0 0).1
  exact los_c _ _ _ _ kp k R (ch_los w1 l1 w11 E hq q m v s t T0 (SliceLoss.dgr a b L P N) ha (fun x y => ratR.mul (invQ (K0 a b L P N)) (Wg w1 l1 m v s t a b L P N x y))
    (SliceTK.tk_sc _ _ (invQ (K0 a b L P N)) _ tW) (fun h x y => congrArg (ratR.mul (invQ (K0 a b L P N))) (i1 h x y)) (fun h x y => congrArg (ratR.mul (invQ (K0 a b L P N))) (i2 h x y)) k R h)
end

end ChartSum
#print axioms ChartSum.cc_pos
#print axioms ChartSum.pow_c
#print axioms ChartSum.T_c
#print axioms ChartSum.S_c
#print axioms ChartSum.los_c
#print axioms ChartSum.ch_sum
#print axioms ChartSum.pow_i1
#print axioms ChartSum.pow_i2
#print axioms ChartSum.ch_pow
#print axioms ChartSum.ch_T
#print axioms ChartSum.ch_S
#print axioms ChartSum.ch_los
#print axioms ChartSum.los_box
