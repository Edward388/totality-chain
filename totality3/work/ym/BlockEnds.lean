/-
  ym/BlockEnds — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47d-2): the comparison of the diagonal blocks of a slice.
  Notation of ym/BlockMove; D(x) = h(x,x).  Both ends are moved by the same small displacement g of the closing links: the path goes from g to
  1 in k + 1 steps and from 1 to g turned by the time links in k + 1 steps.
    two_end    W^T(p,q)² ≤ κ^T W^T(p g, q g) W^T(p g⁻¹, q g⁻¹)
    diag       **D(x)² ≤ κ^(2T) D(x g) D(x g⁻¹)**
    bd         1 ≤ D(x) ≤ K₀^(2T), K₀ a bound of the kernel
    rho        **D(x g) ≤ ρ D(x) when κ^(2T m(m−1)/2) K₀^(2T) ≤ ρ^m, m = 2^e** (ym/SemiConv along x, x g, x g², …): the second inequality of
               ym/FibMove
  K₀ is exponential in the coupling times the volume, so m is of the order of their product with T, and κ must be as near to 1 as 1/(T m):
  a power of the coupling and of the side for the scale of g (an estimate, not proved here).
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BlockMove
import ym.SemiConv

namespace BlockEnds

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SlicePath SliceLoss SliceEnd MoveLocal BlockMove
open SU2Char (cN)
open FlatLoss (join V')
open HolLoss (Wp V0)
open HolMove (kk kk_nn)

/-! ## a path with two pieces -/

/-- f K, …, f 1, f' 0, f' 1, … -/
def zz {A : Type} (f f' : Nat → A) : Nat → Nat → A
  | 0, i => f' i
  | K + 1, 0 => f (K + 1)
  | K + 1, i + 1 => zz f f' K i
theorem zz0 {A : Type} (f f' : Nat → A) (e : f 0 = f' 0) : ∀ K, zz f f' K 0 = f K
  | 0 => e.symm
  | _ + 1 => rfl
theorem zzT {A : Type} (f f' : Nat → A) (i : Nat) : ∀ K, zz f f' K (K + i) = f' i
  | 0 => by
    rw [Nat.zero_add]
    rfl
  | K + 1 => by
    rw [Nat.succ_add]
    exact zzT f f' i K
theorem zz_s {A : Type} (f f' : Nat → A) (e : f 0 = f' 0) (S : A → A → Prop) (h : ∀ i, S (f (i + 1)) (f i)) (h' : ∀ i, S (f' i) (f' (i + 1))) :
    ∀ K i, S (zz f f' K i) (zz f f' K (i + 1))
  | 0, i => h' i
  | K + 1, 0 => by
    show S (f (K + 1)) (zz f f' K 0)
    rw [zz0 f f' e K]
    exact h K
  | K + 1, i + 1 => zz_s f f' e S h h' K i
theorem zz_a {A : Type} (f f' : Nat → A) (S : A → Prop) (h : ∀ i, S (f i)) (h' : ∀ i, S (f' i)) : ∀ K i, S (zz f f' K i)
  | 0, i => h' i
  | K + 1, 0 => h (K + 1)
  | K + 1, i + 1 => zz_a f f' S h h' K i

theorem two_sy (n : Nat) (t τ : Q) (g h : Cf ratR n) (T : Two n t τ g h) : Two n t τ h g := by
  have e : ∀ a b : H4 Q, qc ratR (qm ratR a (qc ratR b)) = qm ratR b (qc ratR a) := fun a b => by rw [qc_qm, TorusComb.qcc]
  have e' : ∀ a b : H4 Q, qc ratR (qm ratR (qc ratR b) a) = qm ratR (qc ratR a) b := fun a b => by rw [qc_qm, TorusComb.qcc]
  refine ⟨T.dh, T.dg, fun l => ?_, fun l => ?_⟩
  · have c := congrArg (qc ratR) (T.cm l)
    rw [e, e'] at c
    exact c
  · have c : (qm ratR (vl ratR n h l) (qc ratR (vl ratR n g l))).w = (qm ratR (vl ratR n g l) (qc ratR (vl ratR n h l))).w := by
      rw [← e (vl ratR n g l) (vl ratR n h l)]
      rfl
    rw [c]
    exact T.ht l

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : n * (dgr a b L P (N + d) * 2) ≤ E)
variable (r : Nat → Bool) (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir k) (ir k))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct r L) (ct (rp r) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ0 : ratO.le ratR.zero κ)

include hL hP a0 b0 hN w0 w11 hq hE hE' θ0 τ0 c0 hτ hc hκ κ0 in
/-- **both ends of the power of the slice kernel are moved** -/
theorem two_end (g : Cf ratR n) (o : Off n r g) (hs : smb θ n g = true) (x y : Cf ratR n) :
    ratO.le (ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) x y) (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) x y))
      (ratR.mul (kk ratR κ (k + k + 1)) (ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) ((cfG ratR n).mu x g) ((cfG ratR n).mu y g))
        (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) ((cfG ratR n).mu x ((cfG ratR n).iv g)) ((cfG ratR n).mu y ((cfG ratR n).iv g))))) := by
  have H := conf w1 l1 E hq n
  have hv := conf w1 l1 E hq v
  have U := wn_one w1 l1 w11 v
  have S := SliceTK.sl n v s t a b L P hL hP (cof (Mx a b L P) (N + d)) (fun _ => ratR.one) 0 (pn_c 0 ratR.one _) (wn w1 n) (ln l1 n) E
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) hE) H (wn w1 v) (ln l1 v) E hE' U hv (k + k + 1)
  have cs' : ∀ h : Cf ratR v, smb θ n (SliceTK.cj n v t h g) = true := fun h => (sm_cj θ n v t h g).trans hs
  have st0' : ∀ h : Cf ratR v, SliceEnd.mv θ n k g 0 = SliceEnd.mv θ n k (SliceTK.cj n v t h g) 0 := fun h => (mv0 θ n k g).trans (mv0 θ n k _).symm
  have two : ∀ h : Cf ratR v, ∀ i, Two n θ τ (zz (SliceEnd.mv θ n k g) (SliceEnd.mv θ n k (SliceTK.cj n v t h g)) (k + 1) i) (zz (SliceEnd.mv θ n k g) (SliceEnd.mv θ n k (SliceTK.cj n v t h g)) (k + 1) (i + 1)) :=
    fun h => zz_s _ _ (st0' h) (Two n θ τ) (fun i => two_sy n θ τ _ _ (mv_two θ τ n k hτ τ0 g hs i)) (fun i => mv_two θ τ n k hτ τ0 _ (cs' h) i) (k + 1)
  have off : ∀ h : Cf ratR v, ∀ i, Off n r (zz (SliceEnd.mv θ n k g) (SliceEnd.mv θ n k (SliceTK.cj n v t h g)) (k + 1) i) :=
    fun h => zz_a _ _ (Off n r) (fun i => off_mv n r θ k g hs o i) (fun i => off_mv n r θ k _ (cs' h) (off_cj n v t r h g o) i) (k + 1)
  exact HolMove.lift ratR ratO (cfG ratR n) (wn w1 n) (ln l1 n) (Ve n a b L P (N + d)) (wn w1 v) (ln l1 v) (ga v n s t) (SliceTK.cj n v t) (SliceTK.tc n v s t) (SliceTK.ci n v t)
    rtQ IntBox.one_nn' (wn_nn w1 w0 n) (wn_nn w1 w0 v) (ve_nn n a b L P a0 b0 (N + d)) κ κ0 S.2.2.1 (k + k + 1) S.1
    g g (fun h => zz (SliceEnd.mv θ n k g) (SliceEnd.mv θ n k (SliceTK.cj n v t h g)) (k + 1)) (fun h => mvT θ n k g) (fun h => by
      rw [show 0 + (k + k + 1) + 1 = (k + 1) + (k + 1) by lib_nat, zzT]
      exact mvT θ n k _)
    (fun h i x' y' => MoveLocal.step n r a b L P a0 b0 N d hN θ τ c κ θ0 c0 hc hκ _ _ (two h i) (off h i) (off h (i + 1)) x' y') x y
end

/-! ## bounds of the powers -/

section
variable {A : Type} (w : A → Q) (l : List A) (w0 : ∀ z, ratO.le ratR.zero (w z)) (W1 : sm ratR w l = ratR.one)

include w0 W1 in
theorem av_ge (f : A → Q) (h : ∀ x, ratO.le ratR.one (f x)) : ratO.le ratR.one (I ratR w l f) := by
  have e : I ratR w l (fun _ => ratR.one) = ratR.one := (sm_cg ratR _ _ (fun x => by rw [ratR.mul_comm, ratR.one_mul]) l).trans W1
  exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ e.symm) (I_mo ratR ratO w l w0 _ _ h)

theorem mul1 (x y : Q) (hx : ratO.le ratR.one x) (hy : ratO.le ratR.one y) : ratO.le ratR.one (ratR.mul x y) := by
  have a := to_sub ratR ratO _ _ hx
  have b := to_sub ratR ratO _ _ hy
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a b) a) b) (by lib_ring)

include w0 W1 in
theorem pow_bd (V : A → A → Q) (K0 : Q) (V1 : ∀ x y, ratO.le ratR.one (V x y)) (VK : ∀ x y, ratO.le (V x y) K0) :
    ∀ n x y, ratO.le ratR.one (pow ratR w V l n x y) ∧ ratO.le (pow ratR w V l n x y) (kk ratR K0 n)
  | 0, x, y => ⟨V1 x y, VK x y⟩
  | n + 1, x, y => by
    have i := pow_bd V K0 V1 VK n
    refine ⟨av_ge w l w0 W1 _ (fun z => mul1 _ _ (V1 x z) (i z y).1), av_le w l W1 w0 _ _ (fun z => ?_)⟩
    exact PlaqMove.mul_sq ratR ratO _ _ _ _ (ratO.le_trans _ _ _ one_nn (V1 x z)) (ratO.le_trans _ _ _ one_nn (ratO.le_trans _ _ _ (i z y).1 (i z y).2)) (VK x z) (i z y).2
end

/-! ## the diagonal blocks -/

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)
variable (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir k) (ir k))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (rk m j) L) (ct (rp (rk m j)) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ0 : ratO.le ratR.zero κ)

include hL hP a0 b0 hN w0 w11 hq hE hE' θ0 τ0 c0 hτ hc hκ κ0 in
/-- **the diagonal blocks are log-convex up to a constant** -/
theorem diag (g : Cf ratR j) (hs : smb θ (n + j + m) (gj n j m g) = true) (x : Cf ratR j) :
    ratO.le (ratR.mul (hb v n j m s t a b L P N d w1 l1 k x x) (hb v n j m s t a b L P N d w1 l1 k x x))
      (ratR.mul (ratR.mul (kk ratR κ (k + k + 1)) (kk ratR κ (k + k + 1)))
        (ratR.mul (hb v n j m s t a b L P N d w1 l1 k ((cfG ratR j).mu x g) ((cfG ratR j).mu x g))
          (hb v n j m s t a b L P N d w1 l1 k ((cfG ratR j).mu x ((cfG ratR j).iv g)) ((cfG ratR j).mu x ((cfG ratR j).iv g))))) := by
  have W0 : ∀ p q, ratO.le ratR.zero (Wp v n j m s t a b L P (N + d) w1 l1 k p q) := pow_nn ratR ratO _ _ _ (wn_nn w1 w0 _)
    (fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 (N + d) _ _)) (k + k + 1)
  refine hs_two (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) (kk ratR κ (k + k + 1)) (kk_nn ratR ratO κ κ0 _)
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) (x, y) (x, y'))
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) ((cfG ratR j).mu x g, y) ((cfG ratR j).mu x g, y'))
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) ((cfG ratR j).mu x ((cfG ratR j).iv g), y) ((cfG ratR j).mu x ((cfG ratR j).iv g), y'))
    (fun _ _ => W0 _ _) (fun _ _ => W0 _ _) (fun _ _ => W0 _ _) (fun y y' => ?_)
  have e := two_end (n + j + m) v s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' (rk m j) θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 (gj n j m g) (off_gj n j g m) hs
    (join (n + j) m (cfG ratR m).on (join n j x y)) (join (n + j) m (cfG ratR m).on (join n j x y'))
  rw [gj_iv, gj_mu, gj_mu, gj_mu, gj_mu] at e
  exact e

variable (K0 : Q) (hK : ratO.le (ExpGain.ex (N + d) (ratR.add (Mx a b L P) (Mx a b L P))) K0)

include a0 b0 w0 w11 hK in
/-- **bounds of the blocks** -/
theorem bd (x x' : Cf ratR j) : ratO.le ratR.one (hb v n j m s t a b L P N d w1 l1 k x x') ∧
    ratO.le (hb v n j m s t a b L P N d w1 l1 k x x') (ratR.mul (kk ratR K0 (k + k + 1)) (kk ratR K0 (k + k + 1))) := by
  have Uv := wn_one w1 l1 w11 v
  have Un' := wn_one w1 l1 w11 n
  have p := pow_bd (wn w1 (n + j + m)) (ln l1 (n + j + m)) (wn_nn w1 w0 _) (wn_one w1 l1 w11 _) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) K0
    (fun x y => av_ge (wn w1 v) (ln l1 v) (wn_nn w1 w0 v) Uv _ (fun h => (ve_bd (n + j + m) a b L P a0 b0 (N + d) x (ga v (n + j + m) s t h y)).1))
    (fun x y => av_le (wn w1 v) (ln l1 v) Uv (wn_nn w1 w0 v) _ K0 (fun h => ratO.le_trans _ _ _ (ve_bd (n + j + m) a b L P a0 b0 (N + d) x (ga v (n + j + m) s t h y)).2 hK)) (k + k + 1)
  refine ⟨av_ge _ _ (wn_nn w1 w0 n) Un' _ (fun y => av_ge _ _ (wn_nn w1 w0 n) Un' _ (fun y' => mul1 _ _ (p _ _).1 (p _ _).1)),
    av_le _ _ Un' (wn_nn w1 w0 n) _ _ (fun y => av_le _ _ Un' (wn_nn w1 w0 n) _ _ (fun y' => ?_))⟩
  have q := p (join (n + j) m (cfG ratR m).on (join n j x y)) (join (n + j) m (cfG ratR m).on (join n j x' y'))
  exact PlaqMove.mul_sq ratR ratO _ _ _ _ (ratO.le_trans _ _ _ one_nn q.1) (ratO.le_trans _ _ _ one_nn (ratO.le_trans _ _ _ q.1 q.2)) q.2 q.2

/-- x g^i -/
def pg (x g : Cf ratR j) : Nat → Cf ratR j
  | 0 => x
  | i + 1 => (cfG ratR j).mu (pg x g i) g

include hL hP a0 b0 hN w0 w11 hq hE hE' θ0 τ0 c0 hτ hc hκ κ0 hK in
/-- **the second inequality of ym/FibMove for the slice** -/
theorem rho (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (e : Nat)
    (hρ : ratO.le (ratR.mul (SemiConv.pw ratR (ratR.mul (kk ratR κ (k + k + 1)) (kk ratR κ (k + k + 1))) (SemiConv.tri (2 ^ e))) (ratR.mul (kk ratR K0 (k + k + 1)) (kk ratR K0 (k + k + 1)))) (SemiConv.pw ratR ρ (2 ^ e)))
    (g : Cf ratR j) (hs : smb θ (n + j + m) (gj n j m g) = true) (x : Cf ratR j) :
    ratO.le (hb v n j m s t a b L P N d w1 l1 k ((cfG ratR j).mu x g) ((cfG ratR j).mu x g)) (ratR.mul ρ (hb v n j m s t a b L P N d w1 l1 k x x)) := by
  have B := bd v n j m s t a b L P a0 b0 N d w1 l1 w0 w11 k K0 hK
  have kn := kk_nn ratR ratO κ κ0 (k + k + 1)
  refine SemiConv.main ratR ratO (fun i => hb v n j m s t a b L P N d w1 l1 k (pg j x g i) (pg j x g i)) (ratR.mul (kk ratR κ (k + k + 1)) (kk ratR κ (k + k + 1)))
    (fun i => HomPos.pos_ge _ (B _ _).1) (ratO.mul_nonneg _ _ kn kn) (fun i => ?_) rtQ IntBox.one_nn' (ratR.mul (kk ratR K0 (k + k + 1)) (kk ratR K0 (k + k + 1))) ρ ρ0 e ?_ hρ
  · have q := diag v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 g hs (pg j x g (i + 1))
    have back : (cfG ratR j).mu (pg j x g (i + 1)) ((cfG ratR j).iv g) = pg j x g i := by
      show (cfG ratR j).mu ((cfG ratR j).mu (pg j x g i) g) ((cfG ratR j).iv g) = _
      rw [(asC j).as, (asC j).ir, (cfG ratR j).mu1]
    rw [back] at q
    exact q
  · obtain ⟨p1, _⟩ := B x x
    obtain ⟨q1, q2⟩ := B (pg j x g (2 ^ e)) (pg j x g (2 ^ e))
    have z := ratO.le_trans _ _ _ one_nn (ratO.le_trans _ _ _ q1 q2)
    refine ratO.le_trans _ _ _ q2 (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ z (to_sub ratR ratO _ _ p1)) ?_)
    show ratR.add (ratR.mul _ (hb v n j m s t a b L P N d w1 l1 k x x)) _ = _
    generalize hb v n j m s t a b L P N d w1 l1 k x x = u
    generalize ratR.mul (kk ratR K0 (k + k + 1)) (kk ratR K0 (k + k + 1)) = y
    lib_ring
end

end BlockEnds

#print axioms BlockEnds.zz_s
#print axioms BlockEnds.two_end
#print axioms BlockEnds.diag
#print axioms BlockEnds.bd
#print axioms BlockEnds.rho
