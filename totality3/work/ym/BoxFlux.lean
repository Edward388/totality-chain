/-
  ym/BoxFlux — T45, CL1-b: the Wilson action of the doubly twisted box 2^k × 2^k × 2^k × 2^(k+1) has a positive lower bound that does
  not depend on k.  The planes (1,2) and (0,3) are twisted, as in ym/TwistRat.ratS.
    itr, itr_per   iterated steps on a circle
    pr_circle      a sign that sits at one point of a circle is met exactly once on a full round
    PL             the signed plaquette of a field u of unit quaternions
    loop_df        the signed commutator of two holonomies at x is bounded by the action on the full (μ,ν)-section through x
    site_low       **8 ≤ 3 · A · (the actions of the six sections through x)**, A the largest area (ym/TwistGap.gap)
    act_low        **Σ (1 − s_p re U_p) ≥ 2/3 for every field of unit quaternions on the box, for every k**
  The bound uses that SU(2) is not abelian: what commutes with two anticommuting elements is central.  It bounds the minimal action
  only; the partition functions and the coupling t_k are not bounded here.  Lean 4 core only, no axioms.
-/
import ym.RectStokes
import ym.TwistRat

namespace BoxFlux

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing TwistBox
open TwistGap (H4 qm qc qn tau thr)
open SheetSum (df qo)
open RectStokes (qs pa pb pq sg1 sg2 sd1 sd2 lp)
open RpPlaq (sl sl_ext sl_add sl_swap sl_rg SS pls_all inner inner_val sts_val sum_inc)
open SU2Char (cN cN_add)

/-! ## circles -/

def itr (s : Nat) : Nat → Nat → Nat
  | 0, x => x
  | i + 1, x => inc s (itr s i x)

theorem itr_inc (s x : Nat) : ∀ i, itr s i (inc s x) = inc s (itr s i x)
  | 0 => rfl
  | i + 1 => congrArg (inc s) (itr_inc s x i)

theorem itr_itr (s m x : Nat) : ∀ n, itr s m (itr s n x) = itr s n (itr s m x)
  | 0 => rfl
  | n + 1 => (itr_inc s (itr s n x) m).trans (congrArg (inc s) (itr_itr s m x n))

theorem inc_low (s x : Nat) (h : x + 1 < s) : inc s x = x + 1 := by
  unfold inc
  exact if_neg (fun e => by
    rw [e] at h
    exact Nat.lt_irrefl _ h)

theorem itr_low (s : Nat) : ∀ i, i < s → itr s i 0 = i
  | 0, _ => rfl
  | i + 1, h => (congrArg (inc s) (itr_low s i (Nat.lt_of_succ_lt h))).trans (inc_low s i h)

theorem itr_zero : ∀ s, itr s s 0 = 0
  | 0 => rfl
  | t + 1 => (congrArg (inc (t + 1)) (itr_low (t + 1) t (Nat.lt_succ_self t))).trans (if_pos rfl)

/-- a full round is the identity -/
theorem itr_per (s x : Nat) (h : x < s) : itr s s x = x := by
  have e := itr_itr s s 0 x
  rw [itr_low s x h, itr_zero, itr_low s x h] at e
  exact e

def pr (f : Nat → Q) : Nat → Q
  | 0 => ratR.one
  | n + 1 => ratR.mul (pr f n) (f n)

theorem pr_ext (f g : Nat → Q) : ∀ n, (∀ j, j < n → f j = g j) → pr f n = pr g n
  | 0, _ => rfl
  | n + 1, h => by
    show ratR.mul (pr f n) (f n) = ratR.mul (pr g n) (g n)
    rw [pr_ext f g n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem pr_shift (f : Nat → Q) (s x : Nat) : ∀ n, ratR.mul (f x) (pr (fun j => f (itr s j (inc s x))) n) = ratR.mul (pr (fun j => f (itr s j x)) n) (f (itr s n x))
  | 0 => by
    show ratR.mul (f x) ratR.one = ratR.mul ratR.one (f x)
    lib_ring
  | n + 1 => by
    show ratR.mul (f x) (ratR.mul (pr (fun j => f (itr s j (inc s x))) n) (f (itr s n (inc s x)))) =
      ratR.mul (ratR.mul (pr (fun j => f (itr s j x)) n) (f (itr s n x))) (f (inc s (itr s n x)))
    rw [← ratR.mul_assoc, pr_shift f s x n, itr_inc]

theorem pr_rot (f : Nat → Q) (hf : ∀ j, ratR.mul (f j) (f j) = ratR.one) (s : Nat) : ∀ x, x < s → pr (fun j => f (itr s j x)) s = pr f s
  | 0, _ => pr_ext _ _ s (fun j hj => congrArg f (itr_low s j hj))
  | x + 1, h => by
    have h' := Nat.lt_of_succ_lt h
    have e := pr_shift f s x s
    rw [inc_low s x h, itr_per s x h'] at e
    rw [← pr_rot f hf s x h']
    have c := congrArg (fun y => ratR.mul (f x) y) e
    have q := hf x
    generalize pr (fun j => f (itr s j (x + 1))) s = a at c ⊢
    generalize pr (fun j => f (itr s j x)) s = b at c ⊢
    generalize f x = y at c q
    refine Eq.trans (b := ratR.mul (ratR.mul y y) a) ?_ (Eq.trans (b := ratR.mul (ratR.mul y y) b) ?_ ?_)
    · rw [q]
      lib_ring
    · refine Eq.trans ?_ (Eq.trans c ?_)
      · lib_ring
      · show ratR.mul y (ratR.mul b y) = _
        lib_ring
    · rw [q]
      lib_ring

theorem pr_first (f : Nat → Q) (h : ∀ j, f (j + 1) = ratR.one) : ∀ n, pr f (n + 1) = f 0
  | 0 => by
    show ratR.mul ratR.one (f 0) = f 0
    lib_ring
  | n + 1 => by
    show ratR.mul (pr f (n + 1)) (f (n + 1)) = f 0
    rw [pr_first f h n, h n]
    lib_ring

def sgn (b : Bool) : Q := cond b (ratR.neg ratR.one) ratR.one

theorem sgn_sq (b : Bool) : ratR.mul (sgn b) (sgn b) = ratR.one := by
  cases b
  · show ratR.mul ratR.one ratR.one = ratR.one
    lib_ring
  · show ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one) = ratR.one
    lib_ring

/-- **a sign at the point 0 is met once on a full round** -/
theorem pr_circle (c : Bool) (s x : Nat) (h : x < s) : pr (fun j => sgn (c && Nat.beq (itr s j x) 0)) s = sgn c := by
  have r := pr_rot (fun j => sgn (c && Nat.beq j 0)) (fun _ => sgn_sq _) s x h
  refine r.trans ?_
  cases s with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n =>
    refine (pr_first _ (fun j => by cases c <;> rfl) n).trans ?_
    cases c <;> rfl

/-! ## shifts of sites -/

def side (k : Nat) : Nat → Nat
  | 0 => 2 ^ k
  | 1 => 2 ^ k
  | 2 => 2 ^ k
  | _ + 3 => 2 ^ (k + 1)

def sh (k μ : Nat) : Nat → St → St
  | 0, z => z
  | i + 1, z => up k (sh k μ i z) μ

theorem sh_in (k μ : Nat) (z : St) (h : InB k z) : ∀ i, InB k (sh k μ i z)
  | 0 => h
  | i + 1 => up_in k _ (sh_in k μ z h i) μ

theorem sh0 (k : Nat) (z : St) : ∀ i, sh k 0 i z = (itr (2 ^ k) i z.1, z.2.1, z.2.2.1, z.2.2.2)
  | 0 => rfl
  | i + 1 => congrArg (fun y => up k y 0) (sh0 k z i)
theorem sh1 (k : Nat) (z : St) : ∀ i, sh k 1 i z = (z.1, itr (2 ^ k) i z.2.1, z.2.2.1, z.2.2.2)
  | 0 => rfl
  | i + 1 => congrArg (fun y => up k y 1) (sh1 k z i)
theorem sh2 (k : Nat) (z : St) : ∀ i, sh k 2 i z = (z.1, z.2.1, itr (2 ^ k) i z.2.2.1, z.2.2.2)
  | 0 => rfl
  | i + 1 => congrArg (fun y => up k y 2) (sh2 k z i)
theorem sh3 (k : Nat) (z : St) : ∀ i, sh k 3 i z = (z.1, z.2.1, z.2.2.1, itr (2 ^ (k + 1)) i z.2.2.2)
  | 0 => rfl
  | i + 1 => congrArg (fun y => up k y 3) (sh3 k z i)

theorem per0 (k : Nat) (z : St) (h : InB k z) : sh k 0 (side k 0) z = z :=
  (sh0 k z _).trans (congrArg (fun a => (a, z.2.1, z.2.2.1, z.2.2.2)) (itr_per _ _ h.1))
theorem per1 (k : Nat) (z : St) (h : InB k z) : sh k 1 (side k 1) z = z :=
  (sh1 k z _).trans (congrArg (fun a => (z.1, a, z.2.2.1, z.2.2.2)) (itr_per _ _ h.2.1))
theorem per2 (k : Nat) (z : St) (h : InB k z) : sh k 2 (side k 2) z = z :=
  (sh2 k z _).trans (congrArg (fun a => (z.1, z.2.1, a, z.2.2.2)) (itr_per _ _ h.2.2.1))
theorem per3 (k : Nat) (z : St) (h : InB k z) : sh k 3 (side k 3) z = z :=
  (sh3 k z _).trans (congrArg (fun a => (z.1, z.2.1, z.2.2.1, a)) (itr_per _ _ h.2.2.2))

theorem per_l (k : Nat) (z : St) (h : InB k z) : ∀ p, p ∈ pls → sh k p.1 (side k p.1) z = z :=
  pls_all (fun p => sh k p.1 (side k p.1) z = z) (per0 k z h) (per0 k z h) (per0 k z h) (per1 k z h) (per1 k z h) (per2 k z h)
theorem per_r (k : Nat) (z : St) (h : InB k z) : ∀ p, p ∈ pls → sh k p.2 (side k p.2) z = z :=
  pls_all (fun p => sh k p.2 (side k p.2) z = z) (per1 k z h) (per2 k z h) (per3 k z h) (per2 k z h) (per3 k z h) (per3 k z h)

theorem up_comm (k : Nat) : ∀ p, p ∈ pls → ∀ z : St, up k (up k z p.1) p.2 = up k (up k z p.2) p.1 :=
  pls_all (fun p => ∀ z : St, up k (up k z p.1) p.2 = up k (up k z p.2) p.1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem sh_up (k μ ν : Nat) (h : ∀ z : St, up k (up k z μ) ν = up k (up k z ν) μ) (z : St) : ∀ j, sh k ν j (up k z μ) = up k (sh k ν j z) μ
  | 0 => rfl
  | j + 1 => (congrArg (fun y => up k y ν) (sh_up k μ ν h z j)).trans (h _)

/-! ## the field, its plaquettes and its holonomies -/

/-- the twisted planes -/
def FF : List (Nat × Nat) := [(1, 2), (0, 3)]
/-- the sign of the flux through the plane p -/
def ep (p : Nat × Nat) : Q := sgn (inF p FF)

/-- the sign over a full section is met once -/
theorem sign_sec (k : Nat) (x : St) (hx : InB k x) : ∀ p, p ∈ pls →
    pr (fun i => pr (fun j => sg FF (sh k p.2 j (sh k p.1 i x)) p) (side k p.2)) (side k p.1) = ep p := by
  have K : ∀ (c : Bool) (s t a b : Nat), a < s → b < t →
      pr (fun i => pr (fun j => sgn (c && (Nat.beq (itr s i a) 0 && Nat.beq (itr t j b) 0))) t) s = sgn c := fun c s t a b ha hb => by
    refine (pr_ext _ (fun i => sgn (c && Nat.beq (itr s i a) 0)) s (fun i _ => ?_)).trans (pr_circle c s a ha)
    refine (pr_ext _ (fun j => sgn ((c && Nat.beq (itr s i a) 0) && Nat.beq (itr t j b) 0)) t (fun j _ => ?_)).trans (pr_circle _ t b hb)
    cases c <;> rfl
  have E : ∀ (p : Nat × Nat) (s t a b : Nat), a < s → b < t → (∀ i j, co (sh k p.2 j (sh k p.1 i x)) p.1 = itr s i a) →
      (∀ i j, co (sh k p.2 j (sh k p.1 i x)) p.2 = itr t j b) →
      pr (fun i => pr (fun j => sg FF (sh k p.2 j (sh k p.1 i x)) p) t) s = ep p := fun p s t a b ha hb h1 h2 => by
    refine Eq.trans (pr_ext _ _ s (fun i _ => pr_ext _ _ t (fun j _ => ?_))) (K (inF p FF) s t a b ha hb)
    show sgn (inF p FF && (Nat.beq (co (sh k p.2 j (sh k p.1 i x)) p.1) 0 && Nat.beq (co (sh k p.2 j (sh k p.1 i x)) p.2) 0)) = _
    rw [h1, h2]
  exact pls_all (fun p => pr (fun i => pr (fun j => sg FF (sh k p.2 j (sh k p.1 i x)) p) (side k p.2)) (side k p.1) = ep p)
    (E (0, 1) _ _ x.1 x.2.1 hx.1 hx.2.1 (fun i j => by show co (sh k 1 j (sh k 0 i x)) 0 = _; rw [sh1, sh0]; rfl) (fun i j => by show co (sh k 1 j (sh k 0 i x)) 1 = _; rw [sh1, sh0]; rfl))
    (E (0, 2) _ _ x.1 x.2.2.1 hx.1 hx.2.2.1 (fun i j => by show co (sh k 2 j (sh k 0 i x)) 0 = _; rw [sh2, sh0]; rfl) (fun i j => by show co (sh k 2 j (sh k 0 i x)) 2 = _; rw [sh2, sh0]; rfl))
    (E (0, 3) _ _ x.1 x.2.2.2 hx.1 hx.2.2.2 (fun i j => by show co (sh k 3 j (sh k 0 i x)) 0 = _; rw [sh3, sh0]; rfl) (fun i j => by show co (sh k 3 j (sh k 0 i x)) 3 = _; rw [sh3, sh0]; rfl))
    (E (1, 2) _ _ x.2.1 x.2.2.1 hx.2.1 hx.2.2.1 (fun i j => by show co (sh k 2 j (sh k 1 i x)) 1 = _; rw [sh2, sh1]; rfl) (fun i j => by show co (sh k 2 j (sh k 1 i x)) 2 = _; rw [sh2, sh1]; rfl))
    (E (1, 3) _ _ x.2.1 x.2.2.2 hx.2.1 hx.2.2.2 (fun i j => by show co (sh k 3 j (sh k 1 i x)) 1 = _; rw [sh3, sh1]; rfl) (fun i j => by show co (sh k 3 j (sh k 1 i x)) 3 = _; rw [sh3, sh1]; rfl))
    (E (2, 3) _ _ x.2.2.1 x.2.2.2 hx.2.2.1 hx.2.2.2 (fun i j => by show co (sh k 3 j (sh k 2 i x)) 2 = _; rw [sh3, sh2]; rfl) (fun i j => by show co (sh k 3 j (sh k 2 i x)) 3 = _; rw [sh3, sh2]; rfl))

/-! ## sums -/

theorem nadd (a b : Q) (ha : ratO.le ratR.zero a) (hb : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.add a b) := UVRec.nn_add ratR ratO a b ha hb

theorem sl_nn {A : Type} (f : A → Q) (h : ∀ a, ratO.le ratR.zero (f a)) : ∀ l : List A, ratO.le ratR.zero (sl f l)
  | [] => ratO.le_refl _
  | a :: l => nadd _ _ (h a) (sl_nn f h l)

theorem sl_le {A : Type} (f g : A → Q) : ∀ l : List A, (∀ a, a ∈ l → ratO.le (f a) (g a)) → ratO.le (sl f l) (sl g l)
  | [], _ => ratO.le_refl _
  | a :: l, h => ratO.add_le_add _ _ _ _ (h a (List.Mem.head _)) (sl_le f g l (fun b hb => h b (List.Mem.tail _ hb)))

theorem sl_mul {A : Type} (c : Q) (f : A → Q) : ∀ l : List A, sl (fun a => ratR.mul c (f a)) l = ratR.mul c (sl f l)
  | [] => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring
  | a :: l => by
    show ratR.add (ratR.mul c (f a)) (sl (fun a => ratR.mul c (f a)) l) = ratR.mul c (ratR.add (f a) (sl f l))
    rw [sl_mul c f l]
    lib_ring

theorem sl_con (c : Q) : ∀ n, sl (fun _ => c) (rg n) = ratR.mul (cN ratR n) c
  | 0 => by
    show ratR.zero = ratR.mul ratR.zero c
    lib_ring
  | n + 1 => by
    show ratR.add c (sl (fun _ => c) (rg n)) = ratR.mul (ratR.add ratR.one (cN ratR n)) c
    rw [sl_con c n]
    lib_ring

theorem nest (k : Nat) (g : St → Q) :
    sl g (sts k) = sl (fun a => sl (fun b => sl (fun c => sl (fun d => g (a, b, c, d)) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k)) :=
  (sts_val k g).trans (sl_ext _ _ _ (fun a _ => inner_val k a g))

/-- the number of sites -/
def vol (k : Nat) : Nat := 2 ^ k * (2 ^ k * (2 ^ k * 2 ^ (k + 1)))

theorem sts_con (k : Nat) (c : Q) : sl (fun _ => c) (sts k) = ratR.mul (cN ratR (vol k)) c := by
  rw [nest]
  show sl (fun _ => sl (fun _ => sl (fun _ => sl (fun _ => c) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k)) = _
  rw [sl_con, sl_con, sl_con, sl_con]
  unfold vol
  rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
  lib_ring

/-- the sum over the sites does not change under a step -/
theorem sum_up (k : Nat) (g : St → Q) : ∀ μ, sl (fun z => g (up k z μ)) (sts k) = sl g (sts k)
  | 0 => (nest k _).trans ((sum_inc (fun a => sl (fun b => sl (fun c => sl (fun d => g (a, b, c, d)) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) (2 ^ k)).trans (nest k g).symm)
  | 1 => (nest k _).trans ((sl_ext _ _ _ (fun a _ => sum_inc (fun b => sl (fun c => sl (fun d => g (a, b, c, d)) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (2 ^ k))).trans (nest k g).symm)
  | 2 => (nest k _).trans ((sl_ext _ _ _ (fun a _ => sl_ext _ _ _ (fun b _ => sum_inc (fun c => sl (fun d => g (a, b, c, d)) (rg (2 ^ (k + 1)))) (2 ^ k)))).trans (nest k g).symm)
  | _ + 3 => (nest k _).trans ((sl_ext _ _ _ (fun a _ => sl_ext _ _ _ (fun b _ => sl_ext _ _ _ (fun c _ => sum_inc (fun d => g (a, b, c, d)) (2 ^ (k + 1)))))).trans (nest k g).symm)

theorem sum_sh (k μ : Nat) : ∀ (i : Nat) (g : St → Q), sl (fun z => g (sh k μ i z)) (sts k) = sl g (sts k)
  | 0, _ => rfl
  | i + 1, g => (sum_sh k μ i (fun z => g (up k z μ))).trans (sum_up k g μ)

/-! ## the bound -/

section
variable (k : Nat) (u : St → Nat → H4 Q)

/-- the signed plaquette -/
def PL (z : St) (p : Nat × Nat) : H4 Q :=
  qs ratR (sg FF z p) (qm ratR (qm ratR (qm ratR (u z p.1) (u (up k z p.1) p.2)) (qc ratR (u (up k z p.2) p.1))) (qc ratR (u z p.2)))

/-- the holonomy from x in direction μ, m steps -/
def ho (μ : Nat) (x : St) : Nat → H4 Q
  | 0 => qo ratR
  | m + 1 => qm ratR (ho μ x m) (u (sh k μ m x) μ)

/-- the action on the full section through x -/
def Rx (x : St) (p : Nat × Nat) : Q :=
  sl (fun i => sl (fun j => df ratR (PL k u (sh k p.2 j (sh k p.1 i x)) p)) (rg (side k p.2))) (rg (side k p.1))

/-- the largest area of a section -/
def ar : Nat := 2 ^ k * 2 ^ (k + 1)

theorem two_pow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm, Nat.two_mul]

theorem ar_le : ∀ p, p ∈ pls → side k p.1 * side k p.2 ≤ ar k := by
  have h : 2 ^ k * 2 ^ k ≤ ar k := Nat.mul_le_mul (Nat.le_refl _) (by
    rw [two_pow]
    exact Nat.le_add_right _ _)
  exact pls_all (fun p => side k p.1 * side k p.2 ≤ ar k) h h (Nat.le_refl _) h (Nat.le_refl _) (Nat.le_refl _)

theorem df_nn (q : H4 Q) : ratO.le ratR.zero (df ratR q) := SheetSum.qn0 ratR ratO _

theorem Rx_nn (x : St) (p : Nat × Nat) : ratO.le ratR.zero (Rx k u x p) := sl_nn _ (fun _ => sl_nn _ (fun _ => df_nn _) _) _

theorem sg_sq (z : St) (p : Nat × Nat) : ratR.mul (sg FF z p) (sg FF z p) = ratR.one := sgn_sq _

variable (hu : ∀ z μ, qn ratR (u z μ) = ratR.one)

include hu in
theorem ho_un (μ : Nat) (x : St) : ∀ m, qn ratR (ho k u μ x m) = ratR.one
  | 0 => RectStokes.qo_un ratR
  | m + 1 => RectStokes.un_mul ratR _ _ (ho_un μ x m) (hu _ _)

include hu in
/-- **the signed commutator of two holonomies against the action of the section** -/
theorem loop_df (x : St) (hx : InB k x) (p : Nat × Nat) (hp : p ∈ pls) :
    ratO.le (df ratR (qs ratR (ep p) (qm ratR (qm ratR (qm ratR (ho k u p.1 x (side k p.1)) (ho k u p.2 x (side k p.2)))
      (qc ratR (ho k u p.1 x (side k p.1)))) (qc ratR (ho k u p.2 x (side k p.2))))))
      (ratR.mul (cN ratR (ar k)) (Rx k u x p)) := by
  let a : Nat → Nat → H4 Q := fun i j => u (sh k p.2 j (sh k p.1 i x)) p.1
  let b : Nat → Nat → H4 Q := fun i j => u (sh k p.2 j (sh k p.1 i x)) p.2
  let s : Nat → Nat → Q := fun i j => sg FF (sh k p.2 j (sh k p.1 i x)) p
  have r := RectStokes.rect_df ratR a b s (fun _ _ => hu _ _) (fun _ _ => hu _ _) (fun _ _ => sg_sq _ _) ratO (side k p.1) (side k p.2)
  have ea : ∀ j, (∀ i, sh k p.2 j (sh k p.1 i x) = sh k p.1 i x) → ∀ m, pa ratR a j m = ho k u p.1 x m := fun j hj m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      show qm ratR (pa ratR a j m) (u (sh k p.2 j (sh k p.1 m x)) p.1) = qm ratR (ho k u p.1 x m) (u (sh k p.1 m x) p.1)
      rw [ih, hj]
  have eb : ∀ i, sh k p.1 i x = x → ∀ n, pb ratR b i n = ho k u p.2 x n := fun i hi n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      show qm ratR (pb ratR b i n) (u (sh k p.2 n (sh k p.1 i x)) p.2) = qm ratR (ho k u p.2 x n) (u (sh k p.2 n x) p.2)
      rw [ih, hi]
  have e1 : sg2 ratR s (side k p.2) (side k p.1) = ep p := by
    have i1 : ∀ i n, sg1 ratR s i n = pr (fun j => s i j) n := fun i n => by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (fun y => ratR.mul y (s i n)) ih
    have i2 : ∀ n m, sg2 ratR s n m = pr (fun i => pr (fun j => s i j) n) m := fun n m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        show ratR.mul (sg1 ratR s m n) (sg2 ratR s n m) = ratR.mul (pr (fun i => pr (fun j => s i j) n) m) (pr (fun j => s m j) n)
        rw [ih, i1, ratR.mul_comm]
    exact (i2 _ _).trans (sign_sec k x hx p hp)
  have e2 : sd2 ratR a b s (side k p.2) (side k p.1) = Rx k u x p := by
    have q : ∀ i j, pq ratR a b s i j = PL k u (sh k p.2 j (sh k p.1 i x)) p := fun i j => by
      show qs ratR _ (qm ratR (qm ratR (qm ratR _ (u (sh k p.2 j (up k (sh k p.1 i x) p.1)) p.2)) _) _) = _
      rw [sh_up k p.1 p.2 (up_comm k p hp)]
      rfl
    have i1 : ∀ i n, sd1 ratR a b s i n = sl (fun j => df ratR (PL k u (sh k p.2 j (sh k p.1 i x)) p)) (rg n) := fun i n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        show ratR.add (sd1 ratR a b s i n) (df ratR (pq ratR a b s i n)) = ratR.add (df ratR (PL k u (sh k p.2 n (sh k p.1 i x)) p)) (sl _ (rg n))
        rw [ih, q, ratR.add_comm]
    have i2 : ∀ n m, sd2 ratR a b s n m = sl (fun i => sl (fun j => df ratR (PL k u (sh k p.2 j (sh k p.1 i x)) p)) (rg n)) (rg m) := fun n m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        show ratR.add (sd1 ratR a b s m n) (sd2 ratR a b s n m) = ratR.add (sl _ (rg n)) (sl _ (rg m))
        rw [ih, i1]
    exact i2 _ _
  have e3 : lp ratR a b (side k p.1) (side k p.2) = qm ratR (qm ratR (qm ratR (ho k u p.1 x (side k p.1)) (ho k u p.2 x (side k p.2)))
      (qc ratR (ho k u p.1 x (side k p.1)))) (qc ratR (ho k u p.2 x (side k p.2))) := by
    unfold lp
    rw [ea 0 (fun _ => rfl), ea (side k p.2) (fun i => per_r k _ (sh_in k p.1 x hx i) p hp), eb _ (per_l k x hx p hp), eb 0 rfl]
  rw [e1, e2, e3] at r
  refine ratO.le_trans _ _ _ r (ratO.mul_le_mul_right _ _ _ (ThetaDErr.cN_le ratR ratO one_nn _ _ (ar_le k p hp)) (Rx_nn k u x p))

theorem tau_swap (a b : H4 Q) : tau ratR a b = tau ratR b a := by
  rw [TwistGap.com_re, TwistGap.com_re, TwistGap.cr_swap ratR a.v b.v, ratR.mul_comm (qn ratR a)]

include hu in
/-- the defect in terms of τ -/
theorem loop_tau (x : St) (hx : InB k x) (p : Nat × Nat) (hp : p ∈ pls) :
    ratO.le (ratR.add (ratR.add ratR.one (ratR.neg (ratR.mul (ep p) (tau ratR (ho k u p.1 x (side k p.1)) (ho k u p.2 x (side k p.2))))))
      (ratR.add ratR.one (ratR.neg (ratR.mul (ep p) (tau ratR (ho k u p.1 x (side k p.1)) (ho k u p.2 x (side k p.2)))))))
      (ratR.mul (cN ratR (ar k)) (Rx k u x p)) := by
  have l := loop_df k u hu x hx p hp
  have h1 := ho_un k u hu p.1 x (side k p.1)
  have h2 := ho_un k u hu p.2 x (side k p.2)
  generalize ho k u p.1 x (side k p.1) = a at l h1 ⊢
  generalize ho k u p.2 x (side k p.2) = b at l h2 ⊢
  have hun : qn ratR (qs ratR (ep p) (qm ratR (qm ratR (qm ratR a b) (qc ratR a)) (qc ratR b))) = ratR.one := by
    rw [RectStokes.qn_qs, show ratR.mul (ep p) (ep p) = ratR.one from sgn_sq _,
      RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ h1 h2) (by rw [RectStokes.qn_qc, h1])) (by rw [RectStokes.qn_qc, h2])]
    exact ratR.one_mul _
  rw [SheetSum.df_unit ratR _ hun, RectStokes.qm_assoc ratR (qm ratR a b)] at l
  exact l

def ei : Q := TwistGap.dbl ratR (TwistGap.dbl ratR (TwistGap.dbl ratR ratR.one))

include hu in
/-- **the six sections through a site cannot all have small action** -/
theorem site_low (x : St) (hx : InB k x) : ratO.le ei (thr ratR (sl (fun p => ratR.mul (cN ratR (ar k)) (Rx k u x p)) pls)) := by
  have m : ∀ p, p ∈ pls → ratO.le ratR.zero (ratR.mul (cN ratR (ar k)) (Rx k u x p)) := fun p _ =>
    ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn _) (Rx_nn k u x p)
  have P1 : (0, 1) ∈ pls := List.Mem.head _
  have P2 : (0, 2) ∈ pls := List.Mem.tail _ (List.Mem.head _)
  have P3 : (0, 3) ∈ pls := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have P4 : (1, 2) ∈ pls := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have P5 : (1, 3) ∈ pls := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have P6 : (2, 3) ∈ pls := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have l1 := UVRec.to_sub ratR ratO _ _ (loop_tau k u hu x hx (0, 1) P1)
  have l2 := UVRec.to_sub ratR ratO _ _ (loop_tau k u hu x hx (0, 2) P2)
  have l3 := UVRec.to_sub ratR ratO _ _ (loop_tau k u hu x hx (0, 3) P3)
  have l4 := UVRec.to_sub ratR ratO _ _ (loop_tau k u hu x hx (1, 2) P4)
  have l5 := UVRec.to_sub ratR ratO _ _ (loop_tau k u hu x hx (1, 3) P5)
  have l6 := UVRec.to_sub ratR ratO _ _ (loop_tau k u hu x hx (2, 3) P6)
  have m3 := m (0, 3) P3
  have m4 := m (1, 2) P4
  rw [show ep (0, 1) = ratR.one from rfl] at l1
  rw [show ep (0, 2) = ratR.one from rfl] at l2
  rw [show ep (0, 3) = ratR.neg ratR.one from rfl] at l3
  rw [show ep (1, 2) = ratR.neg ratR.one from rfl] at l4
  rw [show ep (1, 3) = ratR.one from rfl] at l5
  rw [show ep (2, 3) = ratR.one from rfl] at l6
  have g := UVRec.to_sub ratR ratO _ _ (TwistGap.gap ratR ratO (ho k u 0 x (side k 0)) (ho k u 3 x (side k 3)) (ho k u 1 x (side k 1)) (ho k u 2 x (side k 2))
    (ho_un k u hu _ _ _) (ho_un k u hu _ _ _) (ho_un k u hu _ _ _) (ho_un k u hu _ _ _))
  rw [tau_swap (ho k u 3 x (side k 3)) (ho k u 1 x (side k 1)), tau_swap (ho k u 3 x (side k 3)) (ho k u 2 x (side k 2))] at g
  show ratO.le ei (thr ratR (ratR.add _ (ratR.add _ (ratR.add _ (ratR.add _ (ratR.add _ (ratR.add _ ratR.zero)))))))
  dsimp only at l1 l2 l3 l4 l5 l6 m3 m4 ⊢
  generalize tau ratR (ho k u 0 x (side k 0)) (ho k u 1 x (side k 1)) = t1 at *
  generalize tau ratR (ho k u 0 x (side k 0)) (ho k u 2 x (side k 2)) = t2 at *
  generalize tau ratR (ho k u 0 x (side k 0)) (ho k u 3 x (side k 3)) = t3 at *
  generalize tau ratR (ho k u 1 x (side k 1)) (ho k u 2 x (side k 2)) = t4 at *
  generalize tau ratR (ho k u 1 x (side k 1)) (ho k u 3 x (side k 3)) = t5 at *
  generalize tau ratR (ho k u 2 x (side k 2)) (ho k u 3 x (side k 3)) = t6 at *
  generalize ratR.mul (cN ratR (ar k)) (Rx k u x (0, 1)) = X1 at *
  generalize ratR.mul (cN ratR (ar k)) (Rx k u x (0, 2)) = X2 at *
  generalize ratR.mul (cN ratR (ar k)) (Rx k u x (0, 3)) = X3 at *
  generalize ratR.mul (cN ratR (ar k)) (Rx k u x (1, 2)) = X4 at *
  generalize ratR.mul (cN ratR (ar k)) (Rx k u x (1, 3)) = X5 at *
  generalize ratR.mul (cN ratR (ar k)) (Rx k u x (2, 3)) = X6 at *
  have T : ∀ y, ratO.le ratR.zero y → ratO.le ratR.zero (thr ratR y) := fun y h => nadd _ _ (nadd _ _ h h) h
  have w1 := nadd _ _ (T _ (nadd _ _ l1 l2)) (T _ (nadd _ _ l5 l6))
  have w2 := nadd _ _ (nadd _ _ l3 l3) (nadd _ _ l4 l4)
  refine UVRec.of_cert ratR ratO _ _ _ (nadd _ _ (nadd _ _ w1 w2) (nadd _ _ (nadd _ _ g g) (nadd _ _ m3 m4))) ?_
  unfold ei thr TwistGap.dbl
  lib_ring

/-- the sum of the sections over all sites -/
theorem sum_Rx (p : Nat × Nat) (hp : p ∈ pls) :
    ratO.le (sl (fun x => Rx k u x p) (sts k)) (ratR.mul (cN ratR (ar k)) (sl (fun z => df ratR (PL k u z p)) (sts k))) := by
  have e : sl (fun x => Rx k u x p) (sts k) = ratR.mul (cN ratR (side k p.1 * side k p.2)) (sl (fun z => df ratR (PL k u z p)) (sts k)) := by
    unfold Rx
    refine (sl_swap (fun (x : St) (i : Nat) => sl (fun j => df ratR (PL k u (sh k p.2 j (sh k p.1 i x)) p)) (rg (side k p.2))) (rg (side k p.1)) (sts k)).trans ?_
    refine (sl_ext _ (fun _ => ratR.mul (cN ratR (side k p.2)) (sl (fun z => df ratR (PL k u z p)) (sts k))) _ (fun i _ => ?_)).trans ?_
    · refine (sl_swap (fun (x : St) (j : Nat) => df ratR (PL k u (sh k p.2 j (sh k p.1 i x)) p)) (rg (side k p.2)) (sts k)).trans ?_
      refine (sl_ext _ (fun _ => sl (fun z => df ratR (PL k u z p)) (sts k)) _ (fun j _ => ?_)).trans (sl_con _ _)
      exact (sum_sh k p.1 i (fun z => df ratR (PL k u (sh k p.2 j z) p))).trans (sum_sh k p.2 j (fun z => df ratR (PL k u z p)))
    · rw [sl_con, SU2CharExp.cN_mul]
      lib_ring
  rw [e]
  exact ratO.mul_le_mul_right _ _ _ (ThetaDErr.cN_le ratR ratO one_nn _ _ (ar_le k p hp)) (sl_nn _ (fun _ => df_nn _) _)

theorem ar_sq : ar k * ar k = vol k + vol k := by
  unfold ar vol
  rw [two_pow]
  generalize 2 ^ k = t
  lib_nat

include hu in
/-- the bound for the sum of the defects -/
theorem df_low : ratO.le ei (ratR.add (thr ratR (SS k (fun z p => df ratR (PL k u z p)))) (thr ratR (SS k (fun z p => df ratR (PL k u z p))))) := by
  let A := cN ratR (ar k)
  have A0 : ratO.le ratR.zero A := B2Box.cN_nn ratR ratO one_nn _
  have s1 := sl_le (fun _ => ei) _ (sts k) (fun x hx => site_low k u hu x (sts_in k x hx))
  rw [sts_con] at s1
  have s2 : sl (fun x => thr ratR (sl (fun p => ratR.mul A (Rx k u x p)) pls)) (sts k) = thr ratR (ratR.mul A (sl (fun p => sl (fun x => Rx k u x p) (sts k)) pls)) := by
    unfold thr
    rw [sl_add, sl_add]
    have e : sl (fun x => sl (fun p => ratR.mul A (Rx k u x p)) pls) (sts k) = ratR.mul A (sl (fun p => sl (fun x => Rx k u x p) (sts k)) pls) := by
      rw [← sl_swap (fun (x : St) (p : Nat × Nat) => Rx k u x p) pls (sts k), ← sl_mul]
      exact sl_ext _ _ _ (fun x _ => sl_mul A _ _)
    rw [e]
  have s3 : ratO.le (sl (fun p => sl (fun x => Rx k u x p) (sts k)) pls) (ratR.mul A (SS k (fun z p => df ratR (PL k u z p)))) := by
    have t := sl_le _ _ pls (fun p hp => sum_Rx k u p hp)
    rw [sl_mul, ← sl_swap (fun (z : St) (p : Nat × Nat) => df ratR (PL k u z p)) pls (sts k)] at t
    exact t
  have s4 := UVRec.to_sub ratR ratO _ _ s3
  have s5 := ratO.mul_nonneg _ _ A0 s4
  have s6 := UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ s1 (R2aAbs.leq ratR ratO _ _ s2))
  have q : ratR.mul A A = ratR.add (cN ratR (vol k)) (cN ratR (vol k)) := by
    show ratR.mul (cN ratR (ar k)) (cN ratR (ar k)) = _
    rw [← SU2CharExp.cN_mul, ar_sq, cN_add]
  have v1 : 1 ≤ vol k := Nat.mul_pos (RpBox.p2 k) (Nat.mul_pos (RpBox.p2 k) (Nat.mul_pos (RpBox.p2 k) (RpBox.p2 (k + 1))))
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos (vol k) v1)
  generalize SS k (fun z p => df ratR (PL k u z p)) = S at *
  generalize sl (fun p => sl (fun x => Rx k u x p) (sts k)) pls = B at *
  generalize cN ratR (vol k) = V at *
  generalize ei = E at *
  generalize A = a at *
  refine ratO.le_trans _ _ _ (nadd _ _ s6 (nadd _ _ (nadd _ _ s5 s5) s5)) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.add (thr ratR (ratR.mul (ratR.mul a a) S)) (ratR.neg (ratR.mul V E))) ?_ ?_
  · unfold thr
    lib_ring
  · rw [q]
    unfold thr
    lib_ring

include hu in
theorem PL_un (z : St) (p : Nat × Nat) : qn ratR (PL k u z p) = ratR.one := by
  unfold PL
  rw [RectStokes.qn_qs, sg_sq, RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ (hu _ _) (hu _ _)) (by rw [RectStokes.qn_qc, hu])) (by rw [RectStokes.qn_qc, hu])]
  exact ratR.one_mul _

include hu in
/-- **the action of the doubly twisted box is at least 2/3, for every k and every field of unit quaternions** -/
theorem act_low : ratO.le (ratR.add ratR.one ratR.one) (thr ratR (SS k (fun z p => ratR.add ratR.one (ratR.neg (PL k u z p).w)))) := by
  have d := df_low k u hu
  have e : SS k (fun z p => df ratR (PL k u z p)) = ratR.add (SS k (fun z p => ratR.add ratR.one (ratR.neg (PL k u z p).w))) (SS k (fun z p => ratR.add ratR.one (ratR.neg (PL k u z p).w))) :=
    (RpPlaq.SS_ext k _ _ (fun z p _ _ => SheetSum.df_unit ratR _ (PL_un k u hu z p))).trans (RpPlaq.SS_add k _ _)
  rw [e] at d
  have d' := UVRec.to_sub ratR ratO _ _ d
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 4 (Nat.succ_pos 3))
  generalize SS k (fun z p => ratR.add ratR.one (ratR.neg (PL k u z p).w)) = S at *
  refine ratO.le_trans _ _ _ d' (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _
  unfold ei thr TwistGap.dbl
  lib_ring

end

end BoxFlux

#print axioms BoxFlux.pr_circle
#print axioms BoxFlux.loop_df
#print axioms BoxFlux.site_low
#print axioms BoxFlux.df_low
#print axioms BoxFlux.act_low
