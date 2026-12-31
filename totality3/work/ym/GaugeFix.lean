/-
  ym/GaugeFix — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 46c): the links of a tree can be set to 1.
  The configuration has n + m links, the first m of them form a tree: one after the other, the link i joins two different vertices of the graph
  in which the earlier links are contracted (Tree).
    fix       **for a gauge invariant polynomial the sum over n + m links is the sum over the n other links with the m tree links = 1**
    fix2      the same for a function of two configurations, invariant in each: the sum of the squares of a gauge invariant kernel
  After this the three links which close the periodic directions carry the flat directions.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FlatLoss
import ym.GaugeAct

namespace GaugeFix

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss GaugeAct
open FlatLoss (join)

/-! ## transformations -/

/-- the transformation u at the vertex a -/
def pt : (v : Nat) → Nat → Un ratR → Cf ratR v
  | 0, _, _ => ()
  | v + 1, 0, u => (u, (cfG ratR v).on)
  | v + 1, a + 1, u => ((unG ratR).on, pt v a u)

theorem pt_a : ∀ v a u, a < v → ul v (pt v a u) a = u
  | 0, a, _, h => absurd h (Nat.not_lt_zero a)
  | _ + 1, 0, _, _ => rfl
  | v + 1, a + 1, u, h => pt_a v a u (Nat.lt_of_succ_lt_succ h)
theorem pt_o : ∀ v a u i, i ≠ a → ul v (pt v a u) i = (unG ratR).on
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, 0, h => absurd rfl h
  | v + 1, 0, _, i + 1, _ => ul_on v i
  | _ + 1, _ + 1, _, 0, _ => rfl
  | v + 1, a + 1, u, i + 1, h => pt_o v a u i (fun e => h (congrArg Nat.succ e))

theorem ul_ge : ∀ n (x : Cf ratR n) i, n ≤ i → ul n x i = (unG ratR).on
  | 0, _, _, _ => rfl
  | n + 1, _, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, x, i + 1, h => ul_ge n x.2 i (Nat.le_of_succ_le_succ h)

variable (v : Nat)

theorem ul_en (h : Cf ratR v) : ∀ n (s : Nat → Nat) i, i < n → ul n (en v n s h) i = ul v h (s i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ + 1, _, 0, _ => rfl
  | n + 1, s, i + 1, hi => ul_en h n (fun i => s (i + 1)) i (Nat.lt_of_succ_lt_succ hi)

theorem ga_ex (h h' : Cf ratR v) : ∀ n (s t s' t' : Nat → Nat) x, (∀ i, ul v h (s i) = ul v h' (s' i)) → (∀ i, ul v h (t i) = ul v h' (t' i)) → ga v n s t h x = ga v n s' t' h' x
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, s, t, s', t', x, a, b => by
    refine Prod.ext ?_ (ga_ex h h' n _ _ _ _ x.2 (fun i => a (i + 1)) (fun i => b (i + 1)))
    show (unG ratR).mu ((unG ratR).mu (ul v h (s 0)) x.1) ((unG ratR).iv (ul v h (t 0))) = (unG ratR).mu ((unG ratR).mu (ul v h' (s' 0)) x.1) ((unG ratR).iv (ul v h' (t' 0)))
    rw [a 0, b 0]

/-- the vertex a is moved to b -/
def rp (a b i : Nat) : Nat := match Nat.decEq i a with
  | isTrue _ => b
  | isFalse _ => i
theorem rp_a (a b : Nat) : rp a b a = b := by
  unfold rp
  cases Nat.decEq a a with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h
theorem rp_o (a b i : Nat) (h : i ≠ a) : rp a b i = i := by
  unfold rp
  cases Nat.decEq i a with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

/-- a transformation of the contracted graph as a transformation of the graph -/
theorem ul_rp (a b : Nat) (ha : a < v) (h : Cf ratR v) (i : Nat) : ul v (en v v (rp a b) h) i = ul v h (rp a b i) := by
  cases Nat.lt_or_ge i v with
  | inl q => exact ul_en v h v (rp a b) i q
  | inr q =>
    have ne : i ≠ a := fun e => Nat.not_lt_of_le q (by rw [e]; exact ha)
    rw [rp_o a b i ne, ul_ge v _ i q, ul_ge v _ i q]

/-- **the first m links form a tree** -/
def Tree : (m : Nat) → (s t : Nat → Nat) → Prop
  | 0, _, _ => True
  | m + 1, s, t => s 0 < v ∧ t 0 ≠ s 0 ∧ Tree m (fun i => rp (s 0) (t 0) (s (i + 1))) (fun i => rp (s 0) (t 0) (t (i + 1)))

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (w1 : sm ratR w l = ratR.one) (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f)

include w1 in
theorem cst (c : Q) : I ratR w l (fun _ => c) = c := by
  refine (sm_cg ratR _ (fun h => ratR.mul c (w h)) (fun h => ratR.mul_comm _ _) l).trans ?_
  rw [sm_sc, w1, ratR.mul_comm, ratR.one_mul]

/-- the first link is set to 1 by a transformation at its first vertex -/
theorem one_l (n : Nat) (s t : Nat → Nat) (hs : s 0 < v) (hn : t 0 ≠ s 0) (x : Un ratR) (y : Cf ratR n) :
    ga v (n + 1) s t (pt v (s 0) ((unG ratR).iv x)) (x, y) = ((unG ratR).on, ga v n (fun i => s (i + 1)) (fun i => t (i + 1)) (pt v (s 0) ((unG ratR).iv x)) y) := by
  refine Prod.ext ?_ rfl
  show (unG ratR).mu ((unG ratR).mu (ul v (pt v (s 0) ((unG ratR).iv x)) (s 0)) x) ((unG ratR).iv (ul v (pt v (s 0) ((unG ratR).iv x)) (t 0))) = (unG ratR).on
  rw [pt_a v _ _ hs, pt_o v _ _ _ hn, (unG ratR).iv1, (unG ratR).mu1, asU.il]

/-- the invariance of the contracted function -/
theorem inv1 (n : Nat) (s t : Nat → Nat) (hs : s 0 < v) (hn : t 0 ≠ s 0) (F : Cf ratR (n + 1) → Q) (hF : ∀ h z, F (ga v (n + 1) s t h z) = F z) (h : Cf ratR v) (y : Cf ratR n) :
    F ((unG ratR).on, ga v n (fun i => rp (s 0) (t 0) (s (i + 1))) (fun i => rp (s 0) (t 0) (t (i + 1))) h y) = F ((unG ratR).on, y) := by
  refine Eq.trans (congrArg F ?_) (hF (en v v (rp (s 0) (t 0)) h) ((unG ratR).on, y))
  refine Prod.ext ?_ (ga_ex v _ _ n _ _ _ _ y (fun i => (ul_rp v _ _ hs h _).symm) (fun i => (ul_rp v _ _ hs h _).symm))
  show (unG ratR).on = (unG ratR).mu ((unG ratR).mu (ul v (en v v (rp (s 0) (t 0)) h) (s 0)) (unG ratR).on) ((unG ratR).iv (ul v (en v v (rp (s 0) (t 0)) h) (t 0)))
  rw [ul_rp v _ _ hs, ul_rp v _ _ hs, rp_a, rp_o _ _ _ hn, (unG ratR).mu1, asU.ir]

include w1 hq in
/-- **the tree links are set to 1** -/
theorem fix (n : Nat) : ∀ (m : Nat) (s t : Nat → Nat) (F : Cf ratR (n + m) → Q), Tree v m s t → PN E (n + m) F → (∀ h z, F (ga v (n + m) s t h z) = F z) →
    I ratR (wn w (n + m)) (ln l (n + m)) F = I ratR (wn w n) (ln l n) (fun y => F (join n m (cfG ratR m).on y))
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, s, t, F, T, P, H => by
    obtain ⟨hs, hn, T'⟩ := T
    have e1 : ∀ x : Un ratR, I ratR (wn w (n + m)) (ln l (n + m)) (fun y => F (x, y)) = I ratR (wn w (n + m)) (ln l (n + m)) (fun y => F ((unG ratR).on, y)) := fun x => by
      refine Eq.trans (I_cg ratR _ _ _ _ (fun y => ?_)) (inv_ga v (n + m) E _ _ (conf w l E hq (n + m)) (fun i => s (i + 1)) (fun i => t (i + 1)) (pt v (s 0) ((unG ratR).iv x)) (fun y => F ((unG ratR).on, y)) (P.2 _))
      exact (H (pt v (s 0) ((unG ratR).iv x)) (x, y)).symm.trans (congrArg F (one_l v (n + m) s t hs hn x y))
    refine (I_pr ratR w l (wn w (n + m)) (ln l (n + m)) F).trans ((I_cg ratR w l _ _ e1).trans ((cst w l w1 _).trans ?_))
    exact fix n m _ _ (fun y => F ((unG ratR).on, y)) T' (P.2 _) (inv1 v (n + m) s t hs hn F H)

include w1 hq in
/-- **two configurations** -/
theorem fix2 (n m : Nat) (s t : Nat → Nat) (T : Tree v m s t) (F : Cf ratR (n + m) → Cf ratR (n + m) → Q) (P1 : ∀ y, PN E (n + m) (fun x => F x y)) (P2 : ∀ x, PN E (n + m) (F x))
    (H1 : ∀ h x y, F (ga v (n + m) s t h x) y = F x y) (H2 : ∀ h x y, F x (ga v (n + m) s t h y) = F x y) :
    I ratR (wn w (n + m)) (ln l (n + m)) (fun x => I ratR (wn w (n + m)) (ln l (n + m)) (F x)) =
      I ratR (wn w n) (ln l n) (fun x => I ratR (wn w n) (ln l n) (fun y => F (join n m (cfG ratR m).on x) (join n m (cfG ratR m).on y))) := by
  refine (I_cg ratR _ _ _ _ (fun x => fix v w l w1 E hq n m s t (F x) T (P2 x) (fun h y => H2 h x y))).trans ?_
  exact fix v w l w1 E hq n m s t (fun x => I ratR (wn w n) (ln l n) (fun y => F x (join n m (cfG ratR m).on y))) T
    (pn_sm E (wn w n) (ln l n) (n + m) (fun x y => F x (join n m (cfG ratR m).on y)) (fun y => P1 _))
    (fun h x => I_cg ratR _ _ _ _ (fun y => H1 h x _))

end

end GaugeFix

#print axioms GaugeFix.ul_rp
#print axioms GaugeFix.one_l
#print axioms GaugeFix.inv1
#print axioms GaugeFix.fix
#print axioms GaugeFix.fix2
