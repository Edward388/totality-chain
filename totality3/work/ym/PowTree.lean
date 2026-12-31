/-
  ym/PowTree — T45, CL1-b3 (Band0, region of BandP, step 47m-15aa): the modes of a twisted ring as the powers of one rational point of the circle.
  For rational points a, b of the unit circle with b^(2^j) near − 1 the twists of the modes are taken to be (a b^k)², k < 2^j.
    pt       the tree with the ends W, W ω, W ω², … in the order of ym/HalfOb;  **it fits, if ω^(2^(j−1)) is near − 1**
    lm_pt    the end x has the number ex x < 2^j (each number once) and the twist W ω^(ex x)
    msq      **the mass |(a b^k)² − 1|² is the square of s_k = 2 Im (a b^k)**, and s_(k+2) = 2 Re b s_(k+1) − s_k, both without error
    pow_cs   a ring of length 2^j whose twist is near a^(2^(j+1)) has modes with the masses s_k²
  These are the masses of ym/TwMass, except that s_(2^j) is only near − s_0.  Lower bounds of the masses and the existence of a, b are not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.NumSys

namespace PowTree

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open OrthSys HalfOb RingForm RingMode AddRing
open TwCirc (n2)

/-- the product of two points -/
def cm (z w : Q × Q) : Q × Q := (ratR.add (ratR.mul z.1 w.1) (ratR.neg (ratR.mul z.2 w.2)), ratR.add (ratR.mul z.1 w.2) (ratR.mul z.2 w.1))

/-- the square -/
def sq (z : Q × Q) : Q × Q := (ratR.add (ratR.mul z.1 z.1) (ratR.neg (ratR.mul z.2 z.2)), ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul z.1 z.2))

def cp (b : Q × Q) : Nat → Q × Q
  | 0 => (ratR.one, ratR.zero)
  | n + 1 => cm b (cp b n)

/-- z^(2^j) -/
def dq : Nat → Q × Q → Q × Q
  | 0, z => z
  | j + 1, z => sq (dq j z)

/-- on the circle -/
def C1 (z : Q × Q) : Prop := ratR.add (ratR.mul z.1 z.1) (ratR.mul z.2 z.2) = ratR.one

theorem pe {z w : Q × Q} (h : z.1 = w.1) (h' : z.2 = w.2) : z = w := by
  cases z
  cases w
  dsimp only at h h'
  rw [h, h']

theorem sq_cm (z : Q × Q) : sq z = cm z z := pe (by
  unfold sq cm
  dsimp only) (by
  unfold sq cm
  dsimp only
  lib_ring)

theorem cm_a (x y z : Q × Q) : cm (cm x y) z = cm x (cm y z) := pe (by
  unfold cm
  dsimp only
  lib_ring) (by
  unfold cm
  dsimp only
  lib_ring)

theorem cm_c (x y : Q × Q) : cm x y = cm y x := pe (by
  unfold cm
  dsimp only
  lib_ring) (by
  unfold cm
  dsimp only
  lib_ring)

theorem cm_1 (x : Q × Q) : cm x (ratR.one, ratR.zero) = x := pe (by
  unfold cm
  dsimp only
  lib_ring) (by
  unfold cm
  dsimp only
  lib_ring)

theorem sq_m (z w : Q × Q) : sq (cm z w) = cm (sq z) (sq w) := pe (by
  unfold sq cm
  dsimp only
  lib_ring) (by
  unfold sq cm
  dsimp only
  lib_ring)

theorem c1_m (z w : Q × Q) (h : C1 z) (h' : C1 w) : C1 (cm z w) := by
  unfold C1 at h h' ⊢
  have e : ratR.add (ratR.mul (cm z w).1 (cm z w).1) (ratR.mul (cm z w).2 (cm z w).2) = ratR.mul (ratR.add (ratR.mul z.1 z.1) (ratR.mul z.2 z.2)) (ratR.add (ratR.mul w.1 w.1) (ratR.mul w.2 w.2)) := by
    unfold cm
    dsimp only
    lib_ring
  rw [e, h, h', ratR.one_mul]

theorem c1_s (z : Q × Q) (h : C1 z) : C1 (sq z) := by
  rw [sq_cm]
  exact c1_m z z h h

theorem c1_p (b : Q × Q) (h : C1 b) : ∀ n, C1 (cp b n)
  | 0 => by
    show ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero ratR.zero) = ratR.one
    lib_ring
  | n + 1 => c1_m _ _ h (c1_p b h n)

theorem c1_d (z : Q × Q) (h : C1 z) : ∀ j, C1 (dq j z)
  | 0 => h
  | j + 1 => c1_s _ (c1_d z h j)

theorem dq_m (z w : Q × Q) : ∀ j, dq j (cm z w) = cm (dq j z) (dq j w)
  | 0 => rfl
  | j + 1 => by
    show sq (dq j (cm z w)) = cm (sq (dq j z)) (sq (dq j w))
    rw [dq_m z w j, sq_m]

theorem dq_s (z : Q × Q) : ∀ j, dq j (sq z) = dq (j + 1) z
  | 0 => rfl
  | j + 1 => congrArg sq (dq_s z j)

theorem cp_a (b : Q × Q) (m : Nat) : ∀ n, cp b (n + m) = cm (cp b n) (cp b m)
  | 0 => by
    rw [Nat.zero_add, cm_c]
    exact (cm_1 _).symm
  | n + 1 => by
    have e : n + 1 + m = (n + m) + 1 := by lib_nat
    rw [e]
    show cm b (cp b (n + m)) = cm (cm b (cp b n)) (cp b m)
    rw [cp_a b m n, cm_a]

theorem cp_s (b : Q × Q) (n : Nat) : cp (sq b) n = cp b (n + n) := by
  induction n with
  | zero => rfl
  | succ n i =>
    have e : n + 1 + (n + 1) = (n + n) + 1 + 1 := by lib_nat
    rw [e]
    show cm (sq b) (cp (sq b) n) = cm b (cm b (cp b (n + n)))
    rw [i, sq_cm, cm_a]

/-! ## the tree -/

def pt : (j : Nat) → Q × Q → Q × Q → Tr j
  | 0, w, _ => Tr.en w.1 w.2
  | j + 1, w, o => Tr.br (dq j w).1 (dq j w).2 (pt j w (sq o)) (pt j (cm w o) (sq o))

theorem rt_pt : ∀ (j : Nat) (w o : Q × Q), rt (pt j w o) = dq j w
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem on_pt : ∀ (j : Nat) (w o : Q × Q), C1 w → C1 o → On (pt j w o)
  | 0, _, _, h, _ => h
  | j + 1, w, o, h, h' => ⟨c1_d w h j, on_pt j w (sq o) h (c1_s o h'), on_pt j (cm w o) (sq o) (c1_m w o h h') (c1_s o h')⟩

theorem co1 (x y : Q) (h : ratR.add (ratR.mul x x) (ratR.mul y y) = ratR.one) : RadMom.ab ratR ratO x ratR.one := by
  refine SphPos.sq_ab _ _ (GaussPos.one_nn ratR ratO) (of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO y) ?_)
  rw [show ratR.add (ratR.mul ratR.one ratR.one) (ratR.neg (ratR.mul x x)) = ratR.add ratR.one (ratR.neg (ratR.mul x x)) from by lib_ring, ← h]
  lib_ring

theorem ab_nr (δ c s c' s' : Q) (h : Nr δ c s c' s') : RadMom.ab ratR ratO (ratR.add c' (ratR.neg c)) δ ∧ RadMom.ab ratR ratO (ratR.add s' (ratR.neg s)) δ := by
  have k : ∀ x : Q, ratO.le (ratR.neg δ) x → ratO.le (ratR.neg x) δ := fun x h => of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) (by lib_ring)
  exact ⟨⟨h.1.1, k _ h.1.2⟩, ⟨h.2.1, k _ h.2.2⟩⟩

/-- a point near − 1 times z is near − z -/
theorem near_m (δ : Q) (z o : Q × Q) (hz : C1 z) (h : Nr δ (ratR.neg ratR.one) ratR.zero o.1 o.2) : Nr (ratR.add δ δ) (cm z o).1 (cm z o).2 (ratR.neg z.1) (ratR.neg z.2) := by
  obtain ⟨a, b⟩ := ab_nr _ _ _ _ _ h
  have z1 := co1 z.1 z.2 hz
  have z2 := co1 z.2 z.1 (Eq.trans (ratR.add_comm _ _) hz)
  have m : ∀ x y : Q, RadMom.ab ratR ratO x ratR.one → RadMom.ab ratR ratO y δ → RadMom.ab ratR ratO (ratR.mul x y) δ := fun x y p q => by
    have t := HomPos.ab_mul2 x y ratR.one δ p q
    rw [ratR.one_mul] at t
    exact t
  refine nr_s _ _ _ _ _ (TreeFit.nr_ab _ _ _ _ _ ?_ ?_)
  · have t := RadMom.ab_add ratR ratO _ _ _ _ (m _ _ z1 a) (TreeFit.ng _ _ (m _ _ z2 b))
    have e : ratR.add (ratR.mul z.1 (ratR.add o.1 (ratR.neg (ratR.neg ratR.one)))) (ratR.neg (ratR.mul z.2 (ratR.add o.2 (ratR.neg ratR.zero)))) = ratR.add (cm z o).1 (ratR.neg (ratR.neg z.1)) := by
      unfold cm
      dsimp only
      lib_ring
    rw [e] at t
    exact t
  · have t := RadMom.ab_add ratR ratO _ _ _ _ (m _ _ z1 b) (m _ _ z2 a)
    have e : ratR.add (ratR.mul z.1 (ratR.add o.2 (ratR.neg ratR.zero))) (ratR.mul z.2 (ratR.add o.1 (ratR.neg (ratR.neg ratR.one)))) = ratR.add (cm z o).2 (ratR.neg (ratR.neg z.2)) := by
      unfold cm
      dsimp only
      lib_ring
    rw [e] at t
    exact t

theorem nr_0 (δ : Q) (d0 : ratO.le ratR.zero δ) (c s : Q) : Nr δ c s c s := by
  have z : ∀ x : Q, RadMom.ab ratR ratO (ratR.add x (ratR.neg x)) δ := fun x => by
    rw [show ratR.add x (ratR.neg x) = ratR.zero from by lib_ring]
    exact RadMom.ab_zero ratR ratO _ d0
  exact TreeFit.nr_ab δ c s c s (z c) (z s)

theorem fit_1 (δ : Q) (d0 : ratO.le ratR.zero δ) (j : Nat) (w o : Q × Q) (hw : C1 w) (h : Nr δ (ratR.neg ratR.one) ratR.zero (dq j o).1 (dq j o).2) :
    Nr (ratR.add δ δ) (rt (pt j w (sq o))).1 (rt (pt j w (sq o))).2 (dq j w).1 (dq j w).2 ∧
    Nr (ratR.add δ δ) (rt (pt j (cm w o) (sq o))).1 (rt (pt j (cm w o) (sq o))).2 (ratR.neg (dq j w).1) (ratR.neg (dq j w).2) := by
  rw [rt_pt, rt_pt, dq_m]
  exact ⟨nr_0 _ (nn_add ratR ratO _ _ d0 d0) _ _, near_m δ (dq j w) (dq j o) (c1_d w hw j) h⟩

/-- **the tree fits** -/
theorem fit_pt (δ : Q) (d0 : ratO.le ratR.zero δ) : ∀ (j : Nat) (w o : Q × Q), C1 w → C1 o → Nr δ (ratR.neg ratR.one) ratR.zero (dq j o).1 (dq j o).2 → Fit (ratR.add δ δ) (pt (j + 1) w o)
  | 0, w, o, hw, _, h => ⟨fit_1 δ d0 0 w o hw h, trivial, trivial⟩
  | i + 1, w, o, hw, ho, h =>
    have h' : Nr δ (ratR.neg ratR.one) ratR.zero (dq i (sq o)).1 (dq i (sq o)).2 := (dq_s o i).symm ▸ h
    ⟨fit_1 δ d0 (i + 1) w o hw h, fit_pt δ d0 i w (sq o) hw (c1_s o ho) h', fit_pt δ d0 i (cm w o) (sq o) (c1_m w o hw ho) (c1_s o ho) h'⟩

/-! ## the ends -/

/-- the number of an end -/
def ex : (j : Nat) → Pt j → Nat
  | 0, _ => 0
  | j + 1, Sum.inl x => ex j x + ex j x
  | j + 1, Sum.inr x => ex j x + ex j x + 1

theorem dbl_i : ∀ m n : Nat, m + m = n + n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => by
    have e : n + 1 + (n + 1) = (n + n + 1) + 1 := by lib_nat
    rw [e] at h
    exact Nat.noConfusion h
  | m + 1, 0, h => by
    have e : m + 1 + (m + 1) = (m + m + 1) + 1 := by lib_nat
    rw [e] at h
    exact Nat.noConfusion h
  | m + 1, n + 1, h => by
    have e : ∀ k : Nat, k + 1 + (k + 1) = (k + k + 1) + 1 := fun k => by lib_nat
    rw [e, e] at h
    exact congrArg Nat.succ (dbl_i m n (Nat.succ.inj (Nat.succ.inj h)))

theorem dbl_o : ∀ m n : Nat, m + m = n + n + 1 → False
  | 0, _, h => Nat.noConfusion h
  | m + 1, 0, h => by
    have e : m + 1 + (m + 1) = (m + m + 1) + 1 := by lib_nat
    rw [e] at h
    exact Nat.noConfusion (Nat.succ.inj h)
  | m + 1, n + 1, h => by
    have e : ∀ k : Nat, k + 1 + (k + 1) = (k + k + 1) + 1 := fun k => by lib_nat
    rw [e, e] at h
    exact dbl_o m n (Nat.succ.inj (Nat.succ.inj h))

/-- each number once -/
theorem ex_i : ∀ (j : Nat) (x y : Pt j), ex j x = ex j y → x = y
  | 0, _, _, _ => rfl
  | j + 1, Sum.inl x, Sum.inl y, h => congrArg Sum.inl (ex_i j x y (dbl_i _ _ h))
  | j + 1, Sum.inr x, Sum.inr y, h => congrArg Sum.inr (ex_i j x y (dbl_i _ _ (Nat.succ.inj h)))
  | _ + 1, Sum.inl _, Sum.inr _, h => (dbl_o _ _ h).elim
  | _ + 1, Sum.inr _, Sum.inl _, h => (dbl_o _ _ h.symm).elim

theorem ex_lt : ∀ (j : Nat) (x : Pt j), ex j x < NumSys.nj j 1
  | 0, _ => Nat.lt_succ_self 0
  | j + 1, Sum.inl x => Nat.add_lt_add (ex_lt j x) (ex_lt j x)
  | j + 1, Sum.inr x => by
    have h := ex_lt j x
    have a : ex j x + ex j x + 1 < (ex j x + 1) + (ex j x + 1) := by
      have e : (ex j x + 1) + (ex j x + 1) = (ex j x + ex j x + 1) + 1 := by lib_nat
      rw [e]
      exact Nat.lt_succ_self _
    exact Nat.lt_of_lt_of_le a (Nat.add_le_add h h)

/-- |z − 1|² -/
def d1 (z : Q × Q) : Q := n2 (ratR.add z.1 (ratR.neg ratR.one)) z.2

/-- **the masses at the ends** -/
theorem lm_pt : ∀ (j : Nat) (w o : Q × Q) (x : Pt j), lm (pt j w o) x = d1 (cm w (cp o (ex j x)))
  | 0, w, o, _ => by
    show d1 w = d1 (cm w (ratR.one, ratR.zero))
    rw [cm_1]
  | j + 1, w, o, Sum.inl x => by
    show lm (pt j w (sq o)) x = d1 (cm w (cp o (ex j x + ex j x)))
    rw [lm_pt j w (sq o) x, cp_s]
  | j + 1, w, o, Sum.inr x => by
    show lm (pt j (cm w o) (sq o)) x = d1 (cm w (cm o (cp o (ex j x + ex j x))))
    rw [lm_pt j (cm w o) (sq o) x, cp_s, cm_a]

/-- s_k = 2 Im (a b^k) -/
def sk (a b : Q × Q) (k : Nat) : Q := ratR.mul (ratR.add ratR.one ratR.one) (cm a (cp b k)).2

theorem d1_sq (u : Q × Q) (h : C1 u) : d1 (sq u) = ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) u.2) (ratR.mul (ratR.add ratR.one ratR.one) u.2) := by
  unfold C1 at h
  have q : ratR.add (d1 (sq u)) (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) u.2) (ratR.mul (ratR.add ratR.one ratR.one) u.2))) =
      ratR.mul (ratR.add (ratR.add (ratR.mul u.1 u.1) (ratR.mul u.2 u.2)) (ratR.neg ratR.one)) (ratR.add (ratR.add (ratR.mul u.1 u.1) (ratR.mul u.2 u.2)) (ratR.neg ratR.one)) := by
    unfold d1 sq n2
    dsimp only
    lib_ring
  rw [h] at q
  exact TwCirc.eq_of_sub _ _ (q.trans (by lib_ring))

theorem cp_sq (b : Q × Q) (k : Nat) : cp (sq b) k = sq (cp b k) := by
  rw [cp_s, cp_a, sq_cm]

/-- **the mass is a square** -/
theorem msq (a b : Q × Q) (ha : C1 a) (hb : C1 b) (j : Nat) (x : Pt j) : lm (pt j (sq a) (sq b)) x = ratR.mul (sk a b (ex j x)) (sk a b (ex j x)) := by
  rw [lm_pt, cp_sq, ← sq_m]
  exact d1_sq _ (c1_m _ _ ha (c1_p b hb _))

/-- **the rule of the numbers s_k** -/
theorem rec (a b : Q × Q) (hb : C1 b) (k : Nat) : sk a b (k + 2) = ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) b.1) (sk a b (k + 1))) (ratR.neg (sk a b k)) := by
  unfold C1 at hb
  unfold sk
  show ratR.mul (ratR.add ratR.one ratR.one) (cm a (cm b (cm b (cp b k)))).2 = ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) b.1) (ratR.mul (ratR.add ratR.one ratR.one) (cm a (cm b (cp b k))).2)) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (cm a (cp b k)).2))
  generalize cp b k = u
  have q : ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (cm a (cm b (cm b u))).2) (ratR.neg (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) b.1) (ratR.mul (ratR.add ratR.one ratR.one) (cm a (cm b u)).2)) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (cm a u).2)))) =
      ratR.mul (ratR.add ratR.one (ratR.neg (ratR.add (ratR.mul b.1 b.1) (ratR.mul b.2 b.2)))) (ratR.mul (ratR.add ratR.one ratR.one) (cm a u).2) := by
    unfold cm
    dsimp only
    lib_ring
  rw [hb] at q
  exact TwCirc.eq_of_sub _ _ (q.trans (by lib_ring))

/-! ## the ring -/

/-- a ring with a given tree -/
theorem ring_of (δ : Q) (δ0 : ratO.le ratR.zero δ) (δ1 : ratO.le δ ratR.one) (j : Nat) (c d : Q) (h : ratR.add (ratR.mul c c) (ratR.mul d d) = ratR.one) (t : Tr j) (t1 : On t) (t2 : Fit δ t)
    (t3 : Nr δ c d (rt t).1 (rt t).2) : Cs (ps j) (En j c d) (cT t) (cR t) (l2 j) (er δ (j + 1)) (lm t) := by
  have q : ∀ f : Sum (Pt j) (Pt j) → Q,
      ratO.le (ratR.mul (l2 j) (En j c d f)) (ratR.add (Di (ps j) (lm t) (cT t f)) (ratR.mul (l2 j) (ratR.mul (er δ (j + 1)) (Nm j f)))) ∧
      ratO.le (Di (ps j) (lm t) (cT t f)) (ratR.add (ratR.mul (l2 j) (En j c d f)) (ratR.mul (l2 j) (ratR.mul (er δ (j + 1)) (Nm j f)))) := fun f => by
    rw [← dg_di]
    obtain ⟨a, b⟩ := diag δ δ0 δ1 t t1 t2 f
    have u := nudgE j δ _ _ c d δ0 δ1 (rt_on t t1) (nr_s _ _ _ _ _ t3) f
    have v := nudgE j δ c d _ _ δ0 δ1 h t3 f
    have L0 := l2_nn j
    show ratO.le (ratR.mul (l2 j) (En j c d f)) (ratR.add (Dg t f) (ratR.mul (l2 j) (ratR.mul (ratR.add (er δ j) (kp δ)) (Nm j f)))) ∧
      ratO.le (Dg t f) (ratR.add (ratR.mul (l2 j) (En j c d f)) (ratR.mul (l2 j) (ratR.mul (ratR.add (er δ j) (kp δ)) (Nm j f))))
    generalize En j c d f = X at u v ⊢
    generalize En j (rt t).1 (rt t).2 f = Y at a b u v
    generalize Dg t f = S at a b ⊢
    generalize Nm j f = N at a b u v ⊢
    generalize l2 j = L at a b L0 ⊢
    generalize er δ j = e at a b ⊢
    generalize kp δ = κ at u v ⊢
    exact ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (ratO.mul_nonneg _ _ L0 (to_sub ratR ratO _ _ u))) (by lib_ring),
      of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b) (ratO.mul_nonneg _ _ L0 (to_sub ratR ratO _ _ v))) (by lib_ring)⟩
  refine ⟨ps_sm j, fun f h => (pt_le j f h).1, RingMode.full t t1, comm t t1, fun f g e => ?_, l2_nn j, fun f => (q f).1, fun f => (q f).2⟩
  unfold En
  rw [op_ex j _ _ _ _ (fun x => e (Sum.inl x)) (fun x => e (Sum.inr x)), e, e, e, e]

/-- **a ring with the powers of b as modes** -/
theorem pow_cs (δ : Q) (δ0 : ratO.le ratR.zero δ) (δ1 : ratO.le (ratR.add δ δ) ratR.one) (j : Nat) (a b : Q × Q) (ha : C1 a) (hb : C1 b) (c d : Q) (h : ratR.add (ratR.mul c c) (ratR.mul d d) = ratR.one)
    (n1 : Nr δ (ratR.neg ratR.one) ratR.zero (dq (j + 1) b).1 (dq (j + 1) b).2) (n2 : Nr (ratR.add δ δ) c d (dq (j + 2) a).1 (dq (j + 2) a).2) :
    Cs (ps (j + 1)) (En (j + 1) c d) (cT (pt (j + 1) (sq a) (sq b))) (cR (pt (j + 1) (sq a) (sq b))) (l2 (j + 1)) (er (ratR.add δ δ) (j + 2)) (fun x => ratR.mul (sk a b (ex (j + 1) x)) (sk a b (ex (j + 1) x))) := by
  have o := on_pt (j + 1) (sq a) (sq b) (c1_s a ha) (c1_s b hb)
  have f := fit_pt δ δ0 j (sq a) (sq b) (c1_s a ha) (c1_s b hb) (by
    rw [dq_s]
    exact n1)
  have r := ring_of (ratR.add δ δ) (nn_add ratR ratO _ _ δ0 δ0) δ1 (j + 1) c d h _ o f (by
    rw [rt_pt, dq_s]
    exact n2)
  have m := msq a b ha hb (j + 1)
  have di : ∀ g : Sum (Pt (j + 1)) (Pt (j + 1)) → Q, Di (ps (j + 1)) (fun x => ratR.mul (sk a b (ex (j + 1) x)) (sk a b (ex (j + 1) x))) g = Di (ps (j + 1)) (lm (pt (j + 1) (sq a) (sq b))) g := fun g =>
    (sm_d r.sm r.sm).ex _ _ (fun k => congrArg (fun z => ratR.mul z (ratR.mul (g k) (g k))) (m (pl k)).symm)
  exact ⟨r.sm, r.mn, r.ob, r.ji, r.fx, r.l0, fun f => by
    rw [di]
    exact r.up f, fun f => by
    rw [di]
    exact r.dn f⟩

end PowTree
#print axioms PowTree.pe
#print axioms PowTree.sq_cm
#print axioms PowTree.cm_a
#print axioms PowTree.cm_c
#print axioms PowTree.cm_1
#print axioms PowTree.sq_m
#print axioms PowTree.c1_m
#print axioms PowTree.c1_s
#print axioms PowTree.c1_p
#print axioms PowTree.c1_d
#print axioms PowTree.dq_m
#print axioms PowTree.dq_s
#print axioms PowTree.cp_a
#print axioms PowTree.cp_s
#print axioms PowTree.rt_pt
#print axioms PowTree.on_pt
#print axioms PowTree.co1
#print axioms PowTree.ab_nr
#print axioms PowTree.near_m
#print axioms PowTree.nr_0
#print axioms PowTree.fit_pt
#print axioms PowTree.dbl_i
#print axioms PowTree.dbl_o
#print axioms PowTree.ex_i
#print axioms PowTree.ex_lt
#print axioms PowTree.lm_pt
#print axioms PowTree.d1_sq
#print axioms PowTree.cp_sq
#print axioms PowTree.msq
#print axioms PowTree.rec
#print axioms PowTree.ring_of
#print axioms PowTree.pow_cs
#print axioms PowTree.fit_1
