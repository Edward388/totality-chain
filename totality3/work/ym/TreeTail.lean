/-
  ym/TreeTail — T45, CL1-b3 (Band0, region of BandP, step 47m-10u): with the gauge fixed along a tree the links of the tree are small, whatever the kernel is.
  s = Π ψ over the m links of a tree, c = Σ ψ, d c^m = 1, and G ≥ 0 a gauge invariant polynomial (for instance the closed paths through one configuration).
    mean     ym/TreeWt with a different function on each link
    orbs     Σ s_f G = Π_i (Σ f_i) Σ G for a product s_f of functions f_i on the links of the tree
    tail     **if ψ ≤ ρ at the bad links, then c Σ_(link i bad) d s G ≤ ρ Σ G**, for each link i of the tree
    pk_pd    ψ_k = ((1 + re)/2)^k is such a function, a polynomial of degree k
    link     **with ψ_k and bad = outside the ball |u| ≤ θ/2 (tangent of the half angle): c_k Σ_(link i bad) d s G ≤ r^k Σ G**, r (4 + θ²) ≥ 4
  c_k² (k + 1)³ ≥ 1 (ym/BallMass), so the probability of a large link of the tree is at most (k + 1)^(3/2) r^k at each time: by hand, k θ² of the size of a power of log β makes this small.
  The action does not enter.  The links outside the tree are not bounded here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.KerFix
import ym.BallMass

namespace TreeTail

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussSum CellLoss PathShift GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss GaugeAct
open OrbitCell (sw2)
open TreeWt (Pr Pr_cg ulg Lf lf_pre fc leaf cs1 tw)
open SlicePath (s1b)
open BallMass (hx1 hx0)

/-! ## a different function on each link -/

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (w1 : sm ratR w l = ratR.one)

include w1 in
/-- **the mean over the vertices** -/
theorem mean : ∀ (m v : Nat) (ψ : Nat → Un ratR → Q) (a b : Nat → Nat) (y : Nat → Un ratR), m ≤ v → (∀ i, Ri ratR (unG ratR) w l (ψ i)) → (∀ i x, ψ i ((unG ratR).iv x) = ψ i x) →
    (∀ i, i < m → Lf (a i) (b i) i) → I ratR (wn w v) (ln l v) (fun h => Pr m (fun i => fc (ψ i) v a b y h i)) = Pr m (fun i => I ratR w l (ψ i))
  | 0, v, _, _, _, _, _, _, _, _ => cs1 (wn w v) (ln l v) (wn_one w l w1 v) ratR.one
  | m + 1, 0, _, _, _, _, q, _, _, _ => absurd q (Nat.not_succ_le_zero m)
  | m + 1, v + 1, ψ, a, b, y, q, hR, hs, H => by
    have i := mean m v (fun i => ψ (i + 1)) (fun i => Nat.pred (a (i + 1))) (fun i => Nat.pred (b (i + 1))) (fun i => y (i + 1)) (Nat.le_of_succ_le_succ q) (fun i => hR (i + 1)) (fun i => hs (i + 1))
      (fun i r => (lf_pre _ _ i (H (i + 1) (Nat.succ_lt_succ r))).1)
    have e : ∀ x h, Pr (m + 1) (fun i => fc (ψ i) (v + 1) a b y (x, h) i) =
        ratR.mul (Pr m (fun i => fc (ψ (i + 1)) v (fun i => Nat.pred (a (i + 1))) (fun i => Nat.pred (b (i + 1))) (fun i => y (i + 1)) h i)) (fc (ψ 0) (v + 1) a b y (x, h) 0) := fun x h => by
      refine Eq.trans ?_ (ratR.mul_comm _ _)
      refine congrArg (ratR.mul (fc (ψ 0) (v + 1) a b y (x, h) 0)) (Pr_cg m _ _ (fun i r => ?_))
      have p := lf_pre _ _ i (H (i + 1) (Nat.succ_lt_succ r))
      show ψ (i + 1) ((unG ratR).mu ((unG ratR).mu (ul (v + 1) ((x, h) : Cf ratR (v + 1)) (a (i + 1))) (y (i + 1))) ((unG ratR).iv (ul (v + 1) ((x, h) : Cf ratR (v + 1)) (b (i + 1))))) =
        ψ (i + 1) ((unG ratR).mu ((unG ratR).mu (ul v h (Nat.pred (a (i + 1)))) (y (i + 1))) ((unG ratR).iv (ul v h (Nat.pred (b (i + 1))))))
      rw [p.2.1, p.2.2]
      rfl
    refine (I_pr ratR w l (wn w v) (ln l v) _).trans ?_
    refine (sw2 ratR (wn w v) (ln l v) w l (fun x h => Pr (m + 1) (fun i => fc (ψ i) (v + 1) a b y (x, h) i))).trans ?_
    refine (I_cg ratR _ _ _ (fun h => ratR.mul (I ratR w l (ψ 0)) (Pr m (fun i => fc (ψ (i + 1)) v (fun i => Nat.pred (a (i + 1))) (fun i => Nat.pred (b (i + 1))) (fun i => y (i + 1)) h i))) (fun h => ?_)).trans ?_
    · refine (I_cg ratR w l _ _ (fun x => e x h)).trans ?_
      rw [I_c, leaf w l (ψ 0) (hR 0) (hs 0) v a b y h (H 0 (Nat.succ_pos m))]
      exact ratR.mul_comm _ _
    · rw [I_c, i]
      rfl
end

/-! ## one link left out -/

/-- 1 at the link i, ψ at the others -/
def sk (ψ : Un ratR → Q) : Nat → Nat → Un ratR → Q
  | 0, 0 => fun _ => ratR.one
  | 0, _ + 1 => ψ
  | _ + 1, 0 => ψ
  | i + 1, j + 1 => sk ψ i j

theorem sk_all (T : (Un ratR → Q) → Prop) (ψ : Un ratR → Q) (h1 : T (fun _ => ratR.one)) (hψ : T ψ) : ∀ i j, T (sk ψ i j)
  | 0, 0 => h1
  | 0, _ + 1 => hψ
  | _ + 1, 0 => hψ
  | i + 1, j + 1 => sk_all T ψ h1 hψ i j

theorem sk_le (ψ : Un ratR → Q) (ψ0 : ∀ x, ratO.le ratR.zero (ψ x)) (ρ : Q) : ∀ (m i : Nat) (y : Nat → Un ratR), i < m → ratO.le (ψ (y i)) ρ →
    ratO.le (Pr m (fun j => ψ (y j))) (ratR.mul ρ (Pr m (fun j => sk ψ i j (y j))))
  | 0, i, _, q, _ => absurd q (Nat.not_lt_zero i)
  | m + 1, 0, y, _, h => by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) (TreeBox.pr_nn m (fun j => ψ (y (j + 1))) (fun j => ψ0 _))) ?_
    show ratR.add (ratR.mul ρ (ratR.mul ratR.one (Pr m (fun j => ψ (y (j + 1)))))) (ratR.neg (ratR.mul (ψ (y 0)) (Pr m (fun j => ψ (y (j + 1)))))) = _
    generalize Pr m (fun j => ψ (y (j + 1))) = x1
    generalize ψ (y 0) = x2
    lib_ring
  | m + 1, i + 1, y, q, h => by
    have a := sk_le ψ ψ0 ρ m i (fun j => y (j + 1)) (Nat.lt_of_succ_lt_succ q) h
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ψ0 (y 0)) (to_sub ratR ratO _ _ a)) ?_
    show ratR.add (ratR.mul ρ (ratR.mul (ψ (y 0)) (Pr m (fun j => sk ψ i j (y (j + 1)))))) (ratR.neg (ratR.mul (ψ (y 0)) (Pr m (fun j => ψ (y (j + 1)))))) = _
    generalize Pr m (fun j => ψ (y (j + 1))) = x1
    generalize Pr m (fun j => sk ψ i j (y (j + 1))) = x3
    generalize ψ (y 0) = x2
    lib_ring

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (w1 : sm ratR w l = ratR.one)

theorem pr_c (c : Q) : ∀ m, Pr m (fun _ => c) = MomSize.pw ratR c m
  | 0 => rfl
  | m + 1 => congrArg (ratR.mul c) (pr_c c m)

include w1 in
theorem sk_I (ψ : Un ratR → Q) : ∀ m i, i < m → ratR.mul (I ratR w l ψ) (Pr m (fun j => I ratR w l (sk ψ i j))) = MomSize.pw ratR (I ratR w l ψ) m
  | 0, i, q => absurd q (Nat.not_lt_zero i)
  | m + 1, 0, _ => by
    show ratR.mul (I ratR w l ψ) (ratR.mul (I ratR w l (fun _ => ratR.one)) (Pr m (fun _ => I ratR w l ψ))) = ratR.mul (I ratR w l ψ) (MomSize.pw ratR (I ratR w l ψ) m)
    rw [cs1 w l w1, pr_c, ratR.one_mul]
  | m + 1, i + 1, q => by
    have a := sk_I ψ m i (Nat.lt_of_succ_lt_succ q)
    show ratR.mul (I ratR w l ψ) (ratR.mul (I ratR w l ψ) (Pr m (fun j => I ratR w l (sk ψ i j)))) = ratR.mul (I ratR w l ψ) (MomSize.pw ratR (I ratR w l ψ) m)
    rw [a]

variable (w0 : ∀ u, ratO.le ratR.zero (w u)) (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f)
  (n v : Nat) (s t : Nat → Nat) (c m : Nat) (e : Nat → Nat) (hm : m ≤ v) (he : ∀ i, i < m → e i < n) (H : ∀ i, i < m → Lf (s (e i)) (t (e i)) i) (hc : c ≤ E)
  (D : Nat) (G : Cf ratR n → Q) (hG : PN D n G) (iG : ∀ h x, G (ga v n s t h x) = G x) (hE : m * c + D ≤ E)

include w1 hq hm he H hc hG iG hE in
/-- **a product over the links of the tree is independent of an invariant function** -/
theorem orbs (f : Nat → Un ratR → Q) (hf : ∀ i, Pd c (f i)) (hs : ∀ i x, f i ((unG ratR).iv x) = f i x) :
    I ratR (wn w n) (ln l n) (fun z => ratR.mul (Pr m (fun i => f i (ul n z (e i)))) (G z)) = ratR.mul (Pr m (fun i => I ratR w l (f i))) (I ratR (wn w n) (ln l n) G) := by
  have pf : PN (m * c) n (fun z => Pr m (fun i => f i (ul n z (e i)))) := TreeBox.pr_pn c n m (fun z i => f i (ul n z (e i))) (fun i => TreeBox.pnl c (f i) (hf i) n (e i))
  have iv : GaugePol.Iv ratR (wn w n) (ln l n) (ga v n s t) (fun z => Pr m (fun i => f i (ul n z (e i)))) G := fun h => by
    refine Eq.trans (I_cg ratR _ _ _ _ (fun z => ?_)) (inv_ga v n E (wn w n) (ln l n) (LinkInv.conf w l E hq n) s t h _ (pn_le _ E hE n _ (pn_mu (m * c) D n _ _ pf hG)))
    exact congrArg (ratR.mul (Pr m (fun i => f i (ul n (ga v n s t h z) (e i))))) (iG h z).symm
  refine (GaugePol.orb ratR (wn w n) (ln l n) (wn w v) (ln l v) (ga v n s t) _ (wn_one w l w1 v) G iv).trans ?_
  rw [← I_c]
  refine I_cg ratR _ _ _ _ (fun z => congrArg (fun q => ratR.mul q (G z)) ?_)
  refine Eq.trans (I_cg ratR _ _ _ _ (fun h => ?_)) (mean w l w1 m v f (fun i => s (e i)) (fun i => t (e i)) (fun i => ul n z (e i)) hm (fun i => (hq (f i) (pd_le c E hc _ (hf i))).1) hs H)
  exact Pr_cg m _ _ (fun i r => congrArg (f i) (ulg v h n s t z (e i) (he i r)))

include w0 w1 hq hm he H hc hG iG hE in
/-- **a bad link of the tree** -/
theorem tail (G0 : ∀ z, ratO.le ratR.zero (G z)) (ψ : Un ratR → Q) (hψ : Pd c ψ) (ψ0 : ∀ x, ratO.le ratR.zero (ψ x)) (hs : ∀ x, ψ ((unG ratR).iv x) = ψ x)
    (d : Q) (d0 : ratO.le ratR.zero d) (hd : ratR.mul (MomSize.pw ratR (I ratR w l ψ) m) d = ratR.one) (bad : Un ratR → Bool) (ρ : Q) (ρ0 : ratO.le ratR.zero ρ)
    (hb : ∀ u, bad u = true → ratO.le (ψ u) ρ) (i : Nat) (hi : i < m) :
    ratO.le (ratR.mul (I ratR w l ψ) (I ratR (wn w n) (ln l n) (fun z => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero)))
      (ratR.mul ρ (I ratR (wn w n) (ln l n) G)) := by
  have o := orbs w l w1 E hq n v s t c m e hm he H hc D G hG iG hE (sk ψ i) (sk_all (Pd c) ψ (pd_c c ratR.one) hψ i) (sk_all (fun f => ∀ x, f ((unG ratR).iv x) = f x) ψ (fun _ => rfl) hs i)
  have c0 : ratO.le ratR.zero (I ratR w l ψ) := I_nn ratR ratO w l w0 _ ψ0
  have a : ratO.le (I ratR (wn w n) (ln l n) (fun z => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero))
      (ratR.mul (ratR.mul ρ d) (I ratR (wn w n) (ln l n) (fun z => ratR.mul (Pr m (fun j => sk ψ i j (ul n z (e j)))) (G z)))) := by
    rw [← I_c]
    refine I_mo ratR ratO _ _ (wn_nn w w0 n) _ _ (fun z => ?_)
    have p0 : ratO.le ratR.zero (Pr m (fun j => sk ψ i j (ul n z (e j)))) := TreeBox.pr_nn m _ (fun j => sk_all (fun f => ∀ x, ratO.le ratR.zero (f x)) ψ (fun _ => IntBox.one_nn') ψ0 i j _)
    show ratO.le (cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero) (ratR.mul (ratR.mul ρ d) (ratR.mul (Pr m (fun j => sk ψ i j (ul n z (e j)))) (G z)))
    cases q : bad (ul n z (e i)) with
    | false => exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ρ0 d0) (ratO.mul_nonneg _ _ p0 (G0 z))
    | true =>
      have r := sk_le ψ ψ0 ρ m i (fun j => ul n z (e j)) hi (hb _ q)
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ r) (ratO.mul_nonneg _ _ d0 (G0 z))) ?_
      show ratR.add _ (ratR.neg (ratR.mul (ratR.mul (Pr m (fun j => ψ (ul n z (e j)))) d) (G z))) = _
      generalize Pr m (fun j => ψ (ul n z (e j))) = x1
      generalize Pr m (fun j => sk ψ i j (ul n z (e j))) = x2
      generalize G z = x3
      lib_ring
  rw [o] at a
  have k := sk_I w l w1 ψ m i hi
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ a)) ?_
  generalize I ratR (wn w n) (ln l n) (fun z => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero) = x1
  generalize I ratR (wn w n) (ln l n) G = x2
  rw [← k] at hd
  generalize Pr m (fun i_1 => I ratR w l (sk ψ i i_1)) = x3 at hd ⊢
  generalize I ratR w l ψ = x4 at hd ⊢
  refine Eq.trans (b := ratR.add (ratR.mul ρ (ratR.mul (ratR.mul (ratR.mul x4 x3) d) x2)) (ratR.neg (ratR.mul x4 x1))) ?_ (by lib_ring)
  rw [hd, ratR.one_mul]

/-! ## the weight which concentrates at 1 -/

/-- ((1 + re)/2)^k -/
def ps (k : Nat) (u : Un ratR) : Q := PolyCut.pw ratR (hx1 u) k

theorem ps_nn (k : Nat) (u : Un ratR) : ratO.le ratR.zero (ps k u) := BallMass.pw_nn _ (hx0 u) k

theorem ps_iv (k : Nat) (u : Un ratR) : ps k ((unG ratR).iv u) = ps k u := rfl

/-- **a polynomial of degree k** -/
theorem pk_pd : ∀ k, Pd k (ps k)
  | 0 => pd_c 0 ratR.one
  | k + 1 => pd_le (1 + k) (k + 1) (Nat.le_of_eq (Nat.add_comm 1 k)) _ (pd_mu 1 k _ _ (pd_sc 1 WedgeLoss.hf _ (pd_ad 1 _ _ (pd_c 1 ratR.one) (pm_id 0))) (pk_pd k))

include w0 w1 hq hm he H hG iG in
/-- **a link of the tree outside a ball** -/
theorem link (G0 : ∀ z, ratO.le ratR.zero (G z)) (k : Nat) (hk : k ≤ E) (hE : m * k + D ≤ E) (d : Q) (d0 : ratO.le ratR.zero d) (hd : ratR.mul (MomSize.pw ratR (I ratR w l (ps k)) m) d = ratR.one)
    (θ r : Q) (r0 : ratO.le ratR.zero r) (hr : ratO.le (SU2Char.cN ratR 4) (ratR.mul (ratR.add (SU2Char.cN ratR 4) (ratR.mul θ θ)) r)) (i : Nat) (hi : i < m) :
    ratO.le (ratR.mul (I ratR w l (ps k)) (I ratR (wn w n) (ln l n) (fun z => cond (not (s1b θ (ul n z (e i)).1)) (ratR.mul (ratR.mul (tw (ps k) n m e z) d) (G z)) ratR.zero)))
      (ratR.mul (PolyCut.pw ratR r k) (I ratR (wn w n) (ln l n) G)) :=
  tail w l w1 w0 E hq n v s t k m e hm he H hk D G hG iG hE G0 (ps k) (pk_pd k) (ps_nn k) (ps_iv k) d d0 hd (fun u => not (s1b θ u.1)) (PolyCut.pw ratR r k) (BallMass.pw_nn r r0 k)
    (fun u h => PolyCut.pw_mo ratR ratO IntBox.one_nn' _ _ (hx0 u) (BallMass.far θ r hr u (by
      cases q : s1b θ u.1 with
      | false => rfl
      | true =>
        rw [q] at h
        exact h.symm)) k) i hi
end

end TreeTail
#print axioms TreeTail.mean
#print axioms TreeTail.sk_all
#print axioms TreeTail.sk_le
#print axioms TreeTail.pr_c
#print axioms TreeTail.sk_I
#print axioms TreeTail.orbs
#print axioms TreeTail.tail
#print axioms TreeTail.ps_nn
#print axioms TreeTail.ps_iv
#print axioms TreeTail.pk_pd
#print axioms TreeTail.link
