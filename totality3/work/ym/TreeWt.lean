/-
  ym/TreeWt — T45, CL1-b3 (Band0, region of BandP, step 47m-10r): a weight on the links of a tree has a constant mean over the gauge orbit.
  The vertices are numbered so that the link e_i (i < m) of the tree joins the vertex i to a vertex with a larger number, in one of the two directions.
  ψ is a polynomial on SU(2) with ψ(x⁻¹) = ψ(x) and the sum c.
    ulg      the link i of the transformed configuration is h(s i) z_i h(t i)⁻¹
    mean     **Σ_h Π_(i < m) ψ(h(a_i) y_i h(b_i)⁻¹) = c^m, for all y**: the vertices are summed one after the other, each from a leaf
    orbit    **so the mean over the orbit of s(z) = Π_i ψ(z_(e_i)) is c^m and does not depend on z**
    kap      with p = d and c^m d = 1 the hypothesis of ym/GaugePol holds with κ = 1: S p = 1, nothing is lost by this gauge fixing
  With ψ large near 1 the links of the tree are small; the other links are then the loops which close along the tree.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GaugeFix
import ym.GaugePol

namespace TreeWt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open GaussSum CellLoss PathShift GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss GaugeAct
open OrbitCell (sw2)

/-- the product of f 0, …, f (m-1) -/
def Pr : Nat → (Nat → Q) → Q
  | 0, _ => ratR.one
  | m + 1, f => ratR.mul (f 0) (Pr m (fun i => f (i + 1)))

theorem Pr_cg : ∀ m (f g : Nat → Q), (∀ i, i < m → f i = g i) → Pr m f = Pr m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    show ratR.mul (f 0) (Pr m (fun i => f (i + 1))) = ratR.mul (g 0) (Pr m (fun i => g (i + 1)))
    rw [h 0 (Nat.succ_pos m), Pr_cg m (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i q => h (i + 1) (Nat.succ_lt_succ q))]

/-- the link i of a transformed configuration -/
theorem ulg (v : Nat) (h : Cf ratR v) : ∀ (n : Nat) (s t : Nat → Nat) (z : Cf ratR n) (i : Nat), i < n →
    ul n (ga v n s t h z) i = (unG ratR).mu ((unG ratR).mu (ul v h (s i)) (ul n z i)) ((unG ratR).iv (ul v h (t i)))
  | 0, _, _, _, i, q => absurd q (Nat.not_lt_zero i)
  | _ + 1, _, _, _, 0, _ => rfl
  | n + 1, s, t, z, i + 1, q => ulg v h n (fun i => s (i + 1)) (fun i => t (i + 1)) z.2 i (Nat.lt_of_succ_lt_succ q)

/-- the inverse of g x⁻¹ -/
theorem inv_g {A : Type} (G : Gp A) (S : As G) (g x : A) : G.iv (G.mu g (G.iv x)) = G.mu x (G.iv g) := by
  have e : G.mu (G.mu g (G.iv x)) (G.mu x (G.iv g)) = G.on := by
    rw [S.as, ← S.as (G.iv x), S.il, S.lo, S.ir]
  have f := congrArg (G.mu (G.iv (G.mu g (G.iv x)))) e
  rw [← S.as, S.il, S.lo, G.mu1] at f
  exact f.symm

/-- the link i goes from i to a larger vertex, or back -/
def Lf (a b : Nat) (i : Nat) : Prop := (a = i ∧ i < b) ∨ (b = i ∧ i < a)

theorem pre (j i : Nat) (h : i < j) : j = Nat.pred j + 1 := by
  cases j with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ j => rfl

theorem lf_pre (a b i : Nat) (h : Lf a b (i + 1)) : Lf (Nat.pred a) (Nat.pred b) i ∧ a = Nat.pred a + 1 ∧ b = Nat.pred b + 1 := by
  cases h with
  | inl h =>
    have e := pre b _ h.2
    have q := h.2
    rw [e] at q
    refine ⟨Or.inl ⟨by rw [h.1]; rfl, Nat.lt_of_succ_lt_succ q⟩, ?_, e⟩
    rw [h.1]
    rfl
  | inr h =>
    have e := pre a _ h.2
    have q := h.2
    rw [e] at q
    refine ⟨Or.inr ⟨by rw [h.1]; rfl, Nat.lt_of_succ_lt_succ q⟩, e, ?_⟩
    rw [h.1]
    rfl

/-- the sum of a constant -/
theorem cs1 {A : Type} (u : A → Q) (m : List A) (U : sm ratR u m = ratR.one) (c : Q) : I ratR u m (fun _ => c) = c := by
  refine (sm_cg ratR _ (fun h => ratR.mul c (u h)) (fun h => ratR.mul_comm _ _) m).trans ?_
  rw [sm_sc, U, ratR.mul_comm, ratR.one_mul]

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (w1 : sm ratR w l = ratR.one)
  (ψ : Un ratR → Q) (hR : Ri ratR (unG ratR) w l ψ) (hs : ∀ x, ψ ((unG ratR).iv x) = ψ x)

/-- the factor of one link -/
def fc (v : Nat) (a b : Nat → Nat) (y : Nat → Un ratR) (h : Cf ratR v) (i : Nat) : Q :=
  ψ ((unG ratR).mu ((unG ratR).mu (ul v h (a i)) (y i)) ((unG ratR).iv (ul v h (b i))))

include hR hs in
/-- the sum over a leaf -/
theorem leaf (v : Nat) (a b : Nat → Nat) (y : Nat → Un ratR) (h : Cf ratR v) (H : Lf (a 0) (b 0) 0) : I ratR w l (fun x => fc ψ (v + 1) a b y (x, h) 0) = I ratR w l ψ := by
  unfold fc
  cases H with
  | inl H =>
    rw [H.1, pre (b 0) 0 H.2]
    refine Eq.trans (I_cg ratR w l _ _ (fun x => ?_)) (hR ((unG ratR).mu (y 0) ((unG ratR).iv (ul v h (Nat.pred (b 0))))))
    exact congrArg ψ (asU.as x (y 0) _)
  | inr H =>
    rw [H.1, pre (a 0) 0 H.2]
    refine Eq.trans (I_cg ratR w l _ _ (fun x => ?_)) (hR ((unG ratR).iv ((unG ratR).mu (ul v h (Nat.pred (a 0))) (y 0))))
    exact (hs _).symm.trans (congrArg ψ (inv_g (unG ratR) asU _ x))

include w1 hR hs in
/-- **the mean over the vertices** -/
theorem mean : ∀ (m v : Nat) (a b : Nat → Nat) (y : Nat → Un ratR), m ≤ v → (∀ i, i < m → Lf (a i) (b i) i) →
    I ratR (wn w v) (ln l v) (fun h => Pr m (fc ψ v a b y h)) = MomSize.pw ratR (I ratR w l ψ) m
  | 0, v, _, _, _, _, _ => cs1 (wn w v) (ln l v) (wn_one w l w1 v) ratR.one
  | m + 1, 0, _, _, _, q, _ => absurd q (Nat.not_succ_le_zero m)
  | m + 1, v + 1, a, b, y, q, H => by
    have i := mean m v (fun i => Nat.pred (a (i + 1))) (fun i => Nat.pred (b (i + 1))) (fun i => y (i + 1)) (Nat.le_of_succ_le_succ q) (fun i r => (lf_pre _ _ i (H (i + 1) (Nat.succ_lt_succ r))).1)
    have e : ∀ x h, Pr (m + 1) (fc ψ (v + 1) a b y (x, h)) =
        ratR.mul (Pr m (fc ψ v (fun i => Nat.pred (a (i + 1))) (fun i => Nat.pred (b (i + 1))) (fun i => y (i + 1)) h)) (fc ψ (v + 1) a b y (x, h) 0) := fun x h => by
      refine Eq.trans ?_ (ratR.mul_comm _ _)
      refine congrArg (ratR.mul (fc ψ (v + 1) a b y (x, h) 0)) (Pr_cg m _ _ (fun i r => ?_))
      have p := lf_pre _ _ i (H (i + 1) (Nat.succ_lt_succ r))
      unfold fc
      rw [p.2.1, p.2.2]
      rfl
    refine (I_pr ratR w l (wn w v) (ln l v) _).trans ?_
    refine (sw2 ratR (wn w v) (ln l v) w l (fun x h => Pr (m + 1) (fc ψ (v + 1) a b y (x, h)))).trans ?_
    refine (I_cg ratR _ _ _ (fun h => ratR.mul (I ratR w l ψ) (Pr m (fc ψ v (fun i => Nat.pred (a (i + 1))) (fun i => Nat.pred (b (i + 1))) (fun i => y (i + 1)) h))) (fun h => ?_)).trans ?_
    · refine (I_cg ratR w l _ _ (fun x => e x h)).trans ?_
      rw [I_c, leaf w l ψ hR hs v a b y h (H 0 (Nat.succ_pos m))]
      exact ratR.mul_comm _ _
    · rw [I_c, i]
      rfl

/-- **the weight of a configuration: ψ on the links of the tree** -/
def tw (n m : Nat) (e : Nat → Nat) (z : Cf ratR n) : Q := Pr m (fun i => ψ (ul n z (e i)))

include w1 hR hs in
/-- **the mean over the orbit is constant** -/
theorem orbit (n v m : Nat) (s t e : Nat → Nat) (hm : m ≤ v) (he : ∀ i, i < m → e i < n) (H : ∀ i, i < m → Lf (s (e i)) (t (e i)) i) (z : Cf ratR n) :
    GaugePol.Sm ratR (wn w v) (ln l v) (ga v n s t) (tw ψ n m e) z = MomSize.pw ratR (I ratR w l ψ) m := by
  refine Eq.trans (I_cg ratR _ _ _ _ (fun h => ?_)) (mean w l w1 ψ hR hs m v (fun i => s (e i)) (fun i => t (e i)) (fun i => ul n z (e i)) hm H)
  exact Pr_cg m _ _ (fun i r => congrArg ψ (ulg v h n s t z (e i) (he i r)))

include w1 hR hs in
/-- **nothing is lost: κ = 1** -/
theorem kap (n v m : Nat) (s t e : Nat → Nat) (hm : m ≤ v) (he : ∀ i, i < m → e i < n) (H : ∀ i, i < m → Lf (s (e i)) (t (e i)) i) (d : Q)
    (hd : ratR.mul (MomSize.pw ratR (I ratR w l ψ) m) d = ratR.one) (z : Cf ratR n) : ratR.mul (GaugePol.Sm ratR (wn w v) (ln l v) (ga v n s t) (tw ψ n m e) z) d = ratR.one := by
  rw [orbit w l w1 ψ hR hs n v m s t e hm he H z]
  exact hd
end

end TreeWt
#print axioms TreeWt.Pr_cg
#print axioms TreeWt.ulg
#print axioms TreeWt.inv_g
#print axioms TreeWt.pre
#print axioms TreeWt.lf_pre
#print axioms TreeWt.leaf
#print axioms TreeWt.mean
#print axioms TreeWt.orbit
#print axioms TreeWt.kap
#print axioms TreeWt.cs1
