/-
  ym/TreeBox — T45, CL1-b3 (Band0, region of BandP, step 47m-10s): the loss of a gauge invariant kernel from the loss with the gauge fixed along a tree.
  W ≥ 0 is a kernel of two configurations of n links of SU(2), a polynomial in each argument and invariant in each under the transformations of the v vertices.
  ψ ≥ 0 is a polynomial with ψ(x⁻¹) = ψ(x), s = Π ψ over the m links of a tree, d (Σ ψ)^m = 1.
    tw_pn    s is a polynomial
    gone     **if the powers of W summed with the weights d s satisfy tr(k)² ≤ R tr(2 k + 1), the powers summed with the invariant weights satisfy it too**
    lfb      the tree of the periodic slice of a box (ym/SliceTree) is numbered as ym/TreeWt asks
  No factor is lost.  The bound with the gauge fixed is a hypothesis.  The kernel of the box is not put in for W here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TreeWt
import ym.SliceTree

namespace TreeBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open GaussSum CellLoss PathShift GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss GaugeAct
open TreeWt (Pr Lf tw kap)

/-! ## polynomials -/

/-- a function of one link -/
theorem pnl (c : Nat) (ψ : Un ratR → Q) (hψ : Pd c ψ) : ∀ (n i : Nat), PN c n (fun z => ψ (ul n z i))
  | 0, _ => trivial
  | n + 1, 0 => ⟨fun _ => hψ, fun x => pn_c c (ψ x) n⟩
  | n + 1, i + 1 => ⟨fun y => pd_c c (ψ (ul n y i)), fun _ => pnl c ψ hψ n i⟩

theorem pr_pn (c n : Nat) : ∀ (m : Nat) (f : Cf ratR n → Nat → Q), (∀ i, PN c n (fun z => f z i)) → PN (m * c) n (fun z => Pr m (f z))
  | 0, _, _ => pn_c _ ratR.one n
  | m + 1, f, h => pn_le (c + m * c) ((m + 1) * c) (Nat.le_of_eq (by lib_nat)) n _ (pn_mu c (m * c) n _ _ (h 0) (pr_pn c n m (fun z i => f z (i + 1)) (fun i => h (i + 1))))

/-- **the weight is a polynomial** -/
theorem tw_pn (c : Nat) (ψ : Un ratR → Q) (hψ : Pd c ψ) (n m : Nat) (e : Nat → Nat) : PN (m * c) n (tw ψ n m e) :=
  pr_pn c n m (fun z i => ψ (ul n z (e i))) (fun i => pnl c ψ hψ n (e i))

theorem pr_nn : ∀ (m : Nat) (f : Nat → Q), (∀ i, ratO.le ratR.zero (f i)) → ratO.le ratR.zero (Pr m f)
  | 0, _, _ => IntBox.one_nn'
  | m + 1, f, h => ratO.mul_nonneg _ _ (h 0) (pr_nn m (fun i => f (i + 1)) (fun i => h (i + 1)))

theorem pw1 : ∀ n, MomSize.pw ratR ratR.one n = ratR.one
  | 0 => rfl
  | n + 1 => by
    show ratR.mul ratR.one (MomSize.pw ratR ratR.one n) = ratR.one
    rw [pw1 n]
    exact ratR.one_mul _

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w u)) (w1 : sm ratR w l = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f)
  (n v : Nat) (s t : Nat → Nat) (D : Nat) (W : Cf ratR n → Cf ratR n → Q)
  (W1 : ∀ h x y, W (ga v n s t h x) y = W x y) (W2 : ∀ h x y, W x (ga v n s t h y) = W x y)
  (P1 : ∀ y, PN D n (fun x => W x y)) (P2 : ∀ x, PN D n (W x)) (Pd0 : PN (D + D) n (fun x => W x x))

/-- the powers -/
def pq (k : Nat) (x y : Cf ratR n) : Q := pow ratR (wn w n) W (ln l n) k x y

include W1 in
theorem inv_l : ∀ k h x y, pq w l n W k (ga v n s t h x) y = pq w l n W k x y
  | 0, h, x, y => W1 h x y
  | k + 1, h, x, y => by
    unfold pq
    rw [PowSym.pow_s, PowSym.pow_s]
    exact I_cg ratR _ _ _ _ (fun z => by rw [W1])

include W2 in
theorem inv_r : ∀ k h x y, pq w l n W k x (ga v n s t h y) = pq w l n W k x y
  | 0, h, x, y => W2 h x y
  | k + 1, h, x, y => by
    have i := fun z => inv_r k h z y
    unfold pq at i ⊢
    rw [PowSym.pow_s, PowSym.pow_s]
    exact I_cg ratR _ _ _ _ (fun z => by rw [i z])

include P1 in
theorem pq_l (y : Cf ratR n) : ∀ k, PN D n (fun x => pq w l n W k x y)
  | 0 => P1 y
  | k + 1 => by
    refine pn_cg D n _ _ (fun x => PowSym.pow_s ratR (wn w n) (ln l n) W k x y) ?_
    exact pn_sm D (wn w n) (ln l n) n (fun x z => ratR.mul (W x z) (pow ratR (wn w n) W (ln l n) k z y)) (fun z => pn_mu D 0 n _ _ (P1 z) (pn_c 0 _ n))

include P2 in
theorem pq_r : ∀ k (x : Cf ratR n), PN D n (pq w l n W k x)
  | 0, x => P2 x
  | k + 1, x => by
    refine pn_cg D n _ _ (fun y => PowSym.pow_s ratR (wn w n) (ln l n) W k x y) ?_
    exact pn_sm D (wn w n) (ln l n) n (fun y z => ratR.mul (W x z) (pow ratR (wn w n) W (ln l n) k z y))
      (fun z => pn_le (0 + D) D (Nat.le_of_eq (Nat.zero_add D)) n _ (pn_mu 0 D n _ _ (pn_c 0 _ n) (pq_r k z)))

include P1 P2 Pd0 in
theorem pq_d : ∀ k, PN (D + D) n (fun x => pq w l n W k x x)
  | 0 => Pd0
  | k + 1 => by
    refine pn_cg (D + D) n _ _ (fun x => PowSym.pow_s ratR (wn w n) (ln l n) W k x x) ?_
    exact pn_sm (D + D) (wn w n) (ln l n) n (fun x z => ratR.mul (W x z) (pow ratR (wn w n) W (ln l n) k z x)) (fun z => pn_mu D D n _ _ (P1 z) (pq_r w l n D W P2 k z))

variable (c : Nat) (ψ : Un ratR → Q) (hψ : Pd c ψ) (ψ0 : ∀ x, ratO.le ratR.zero (ψ x)) (hs : ∀ x, ψ ((unG ratR).iv x) = ψ x) (hc : c ≤ E)
  (m : Nat) (e : Nat → Nat) (hm : m ≤ v) (he : ∀ i, i < m → e i < n) (H : ∀ i, i < m → Lf (s (e i)) (t (e i)) i)
  (d : Q) (d0 : ratO.le ratR.zero d) (hd : ratR.mul (MomSize.pw ratR (I ratR w l ψ) m) d = ratR.one) (hE : m * c + (0 + (D + D)) ≤ E)

include hq hψ hE in
/-- the invariance which ym/GaugePol asks for -/
theorem ivt (G : Cf ratR n → Q) (hG : PN (D + D) n G) (iG : ∀ h x, G (ga v n s t h x) = G x) :
    GaugePol.Iv ratR (wn w n) (ln l n) (ga v n s t) (tw ψ n m e) (fun z => ratR.mul d (G z)) := fun h => by
  have p : PN E n (fun z => ratR.mul (tw ψ n m e z) (ratR.mul d (G z))) := pn_le _ E hE n _ (pn_mu (m * c) (0 + (D + D)) n _ _ (tw_pn c ψ hψ n m e) (pn_mu 0 (D + D) n _ _ (pn_c 0 d n) hG))
  refine Eq.trans (I_cg ratR _ _ _ _ (fun z => ?_)) (inv_ga v n E (wn w n) (ln l n) (LinkInv.conf w l E hq n) s t h _ p)
  exact congrArg (fun q => ratR.mul (tw ψ n m e (ga v n s t h z)) (ratR.mul d q)) (iG h z).symm

/-- the closed paths with the gauge fixed -/
def TF (k : Nat) : Q := GaugePol.Tr ratR (ln l n) W (GaugePol.wf ratR (wn w n) (tw ψ n m e) (fun _ => d)) k
/-- the closed paths -/
def TG (k : Nat) : Q := GaugePol.Tr ratR (ln l n) W (wn w n) k

include w0 w1 hq W1 W2 P1 P2 Pd0 hψ ψ0 hs hc hm he H d0 hd hE in
/-- **the loss from the loss with the gauge fixed** -/
theorem gone (W0 : ∀ x y, ratO.le ratR.zero (W x y)) (k : Nat) (Rr : Q) (R0 : ratO.le ratR.zero Rr)
    (h : ratO.le (ratR.mul (TF w l n W ψ m e d k) (TF w l n W ψ m e d k)) (ratR.mul Rr (TF w l n W ψ m e d (k + k + 1)))) :
    ratO.le (ratR.mul (TG w l n W k) (TG w l n W k)) (ratR.mul Rr (TG w l n W (k + k + 1))) := by
  have K1 := fun z => kap w l w1 ψ (hq ψ (pd_le c E hc ψ hψ)).1 hs n v m s t e hm he H d hd z
  have a := GaugePol.loss ratR ratO (wn w n) (ln l n) (wn w v) (ln l v) (ga v n s t) (tw ψ n m e) (fun _ => d) (wn_nn w w0 n) (fun z => pr_nn m _ (fun i => ψ0 _)) (fun _ => d0)
    (wn_one w l w1 v) ratR.one IntBox.one_nn' (fun z => R2aAbs.leq ratR ratO _ _ (K1 z).symm) (fun z => R2aAbs.leq ratR ratO _ _ (K1 z)) W W0
    (fun j x y => ivt w l E hq n v s t D c ψ hψ m e d hE (fun z => ratR.mul (W x z) (pow ratR (wn w n) W (ln l n) j z y)) (pn_mu D D n _ _ (P2 x) (pq_l w l n D W P1 y j))
      (fun h z => by
        have q := inv_l w l n v s t W W1 j h z y
        unfold pq at q
        rw [W2, q]))
    IntBox.one_nn' k
    (fun j => ivt w l E hq n v s t D c ψ hψ m e d hE (fun x => pow ratR (wn w n) W (ln l n) j x x) (pq_d w l n D W P1 P2 Pd0 j)
      (fun h z => (inv_l w l n v s t W W1 j h z _).trans (inv_r w l n v s t W W2 j h z z)))
    Rr R0 h
  rw [pw1, ratR.one_mul] at a
  exact a
end

/-! ## the slice of a box -/

section
open SliceTree (sL tL un_lo dz_in td_gt td)
variable (L : Nat × Nat × Nat) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1)

include hV in
/-- **the tree of the slice is numbered as needed** -/
theorem lfb (i : Nat) (hi : i < m) : Lf (sL L m i) (tL L m i) i := by
  have b := dz_in L m hV i (Nat.lt_succ_of_lt hi)
  have g := td_gt L m hV _ b.1 (fun q => Nat.ne_of_lt hi (b.2.symm.trans q))
  rw [b.2] at g
  refine Or.inl ⟨?_, ?_⟩
  · unfold sL
    rw [un_lo L m i hi]
  · unfold tL
    rw [un_lo L m i hi]
    exact g
end

end TreeBox
#print axioms TreeBox.pnl
#print axioms TreeBox.pr_pn
#print axioms TreeBox.tw_pn
#print axioms TreeBox.pr_nn
#print axioms TreeBox.pw1
#print axioms TreeBox.inv_l
#print axioms TreeBox.inv_r
#print axioms TreeBox.pq_l
#print axioms TreeBox.pq_r
#print axioms TreeBox.pq_d
#print axioms TreeBox.ivt
#print axioms TreeBox.gone
#print axioms TreeBox.lfb
