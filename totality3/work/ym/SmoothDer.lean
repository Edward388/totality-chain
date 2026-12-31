/-
  ym/SmoothDer — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14w2): the derivative of a smoothed polynomial field in one link.
  p_n = (1 − h B* B)^n g as in ym/GramOp, with B and g polynomials in the coordinates of a link; D is the derivative along that link and D B* B the change of the operator.
    d_step   D p_(n+1) = S (D p_n) − h (D B* B) p_n
    p_b      |p_n| ≤ κ^n G when |g| ≤ G, κ = 1 + h r c
    rem      **|D p_n − Sⁿ D g| ≤ κ^n n h δ G at every link**: the change of the operator enters with the factor G, the size of the field g
    d_b      so |D p_n| ≤ κ^n (G' + n h δ G) when |D g| ≤ G'
  r, c bound the row and column sums of B, and δ those of its derivative with B; for one link of the lattice they do not depend on the size of the box.
  κ^n is the price of the largest component; for a fixed number of steps it is a constant.  The sum over the links with a local factor is not treated here.  DefClos.FamB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GramOp
import ym.GradRest
import ym.LocClose

namespace SmoothDer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono NeuField GramOp LinkPart
open CurlOp (Ab ab_nn ab_mul ab_add)
open LocClose (ab_le ab_c)
open LinkIntegral (pwR)
open SU2Char (cN)

theorem ab_ng (a b : Q) (h : Ab a b) : Ab (ratR.neg a) b := by
  refine ⟨?_, h.1⟩
  refine ratO.le_trans _ _ _ h.2 (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem ab_sm {A : Type} (f g : A → Q) (h : ∀ a, Ab (f a) (g a)) : ∀ l : List A, Ab (sm ratR f l) (sm ratR g l)
  | [] => ⟨R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero)
      lib_ring), R2aAbs.leq ratR ratO _ _ (ratR.zero_add _).symm⟩
  | a :: l => ab_add _ _ _ _ (h a) (ab_sm f g h l)

theorem sm_r {A : Type} (f : A → Q) (M : Q) (l : List A) : sm ratR (fun a => ratR.mul (f a) M) l = ratR.mul (sm ratR f l) M := by
  rw [ratR.mul_comm (sm ratR f l) M, ← sm_sc]
  exact sm_cg ratR _ _ (fun _ => ratR.mul_comm _ _) l

theorem mul_r (a b M : Q) (h : ratO.le a b) (hM : ratO.le ratR.zero M) : ratO.le (ratR.mul a M) (ratR.mul b M) := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hM (UVRec.to_sub ratR ratO _ _ h)) ?_
  lib_ring

section
variable (ρ δ : Nat → Q)

theorem dP_s {K : Type} (f : K → MP) : ∀ l : List K, dP ρ δ (sP f l) = sm ratR (fun k => dP ρ δ (f k)) l
  | [] => rfl
  | k :: l => by
    show dP ρ δ (f k ++ sP f l) = ratR.add (dP ρ δ (f k)) (sm ratR (fun k => dP ρ δ (f k)) l)
    rw [GradRest.dP_app, dP_s f l]

theorem dP_k (c : Q) (P : MP) : dP ρ δ (mpMul (mpC c) P) = ratR.mul c (dP ρ δ P) := by
  rw [GradRest.dP_mul]
  show ratR.add (ratR.mul (ratR.add (ratR.mul c ratR.one) ratR.zero) (dP ρ δ P)) (ratR.mul (ratR.add (ratR.mul c ratR.zero) ratR.zero) (evP ρ P)) = _
  generalize evP ρ P = x
  generalize dP ρ δ P = y
  lib_ring

variable {A B : Type} (L : List A) (R : List B) (M : B → A → MP) (g : A → MP) (h : Q)

/-- the values of B and its derivative -/
def mv (p : B) (i : A) : Q := evP ρ (M p i)
def md (p : B) (i : A) : Q := dP ρ δ (M p i)
/-- **the change of B* B** -/
def Et (x : A → Q) (i : A) : Q := sm ratR (fun p => ratR.add (ratR.mul (mv ρ M p i) (ip L (md ρ δ M p) x)) (ratR.mul (md ρ δ M p i) (ip L (mv ρ M p) x))) R
/-- p_n and its derivative -/
def pv (n : Nat) (i : A) : Q := evP ρ (pm L R M g h n i)
def pd (n : Nat) (i : A) : Q := dP ρ δ (pm L R M g h n i)

theorem d_T (x : A → MP) (i : A) : dP ρ δ (Tm L R M x i) = ratR.add (GramOp.T L R (mv ρ M) (fun j => dP ρ δ (x j)) i) (Et ρ δ L R M (fun j => evP ρ (x j)) i) := by
  unfold Tm GramOp.T Et
  rw [dP_s, ← sm_ad]
  refine sm_cg ratR _ _ (fun p => ?_) R
  rw [GradRest.dP_mul, dP_s, ev_s]
  have e1 : sm ratR (fun j => dP ρ δ (mpMul (M p j) (x j))) L = ratR.add (ip L (mv ρ M p) (fun j => dP ρ δ (x j))) (ip L (md ρ δ M p) (fun j => evP ρ (x j))) := by
    show _ = ratR.add (sm ratR (fun j => ratR.mul (mv ρ M p j) (dP ρ δ (x j))) L) (sm ratR (fun j => ratR.mul (md ρ δ M p j) (evP ρ (x j))) L)
    rw [← sm_ad]
    exact sm_cg ratR _ _ (fun j => GradRest.dP_mul ρ δ (x j) (M p j)) L
  have e2 : sm ratR (fun j => evP ρ (mpMul (M p j) (x j))) L = ip L (mv ρ M p) (fun j => evP ρ (x j)) := sm_cg ratR _ _ (fun j => evP_mul _ _ _) L
  rw [e1, e2]
  show ratR.add (ratR.mul (mv ρ M p i) _) (ratR.mul (md ρ δ M p i) _) = _
  generalize ip L (mv ρ M p) (fun j => dP ρ δ (x j)) = a
  generalize ip L (md ρ δ M p) (fun j => evP ρ (x j)) = b
  generalize ip L (mv ρ M p) (fun j => evP ρ (x j)) = c
  generalize mv ρ M p i = u
  generalize md ρ δ M p i = v
  lib_ring

/-- **one step** -/
theorem d_step (n : Nat) (i : A) : pd ρ δ L R M g h (n + 1) i =
    ratR.add (S1 (GramOp.T L R (mv ρ M)) h (pd ρ δ L R M g h n) i) (ratR.mul (ratR.neg h) (Et ρ δ L R M (pv ρ L R M g h n) i)) := by
  show dP ρ δ (pm L R M g h n i ++ mpMul (mpC (ratR.neg h)) (Tm L R M (pm L R M g h n) i)) = _
  rw [GradRest.dP_app, dP_k, d_T]
  show ratR.add (dP ρ δ (pm L R M g h n i)) (ratR.mul (ratR.neg h) (ratR.add (GramOp.T L R (mv ρ M) (pd ρ δ L R M g h n) i) (Et ρ δ L R M (pv ρ L R M g h n) i))) =
    ratR.add (ratR.add (dP ρ δ (pm L R M g h n i)) (ratR.mul (ratR.neg h) (GramOp.T L R (mv ρ M) (pd ρ δ L R M g h n) i))) _
  generalize GramOp.T L R (mv ρ M) (pd ρ δ L R M g h n) i = a
  generalize Et ρ δ L R M (pv ρ L R M g h n) i = b
  generalize dP ρ δ (pm L R M g h n i) = c
  lib_ring

theorem v_step (n : Nat) (i : A) : pv ρ L R M g h (n + 1) i = S1 (GramOp.T L R (mv ρ M)) h (pv ρ L R M g h n) i := by
  show evP ρ (mpAdd (pm L R M g h n i) (mpMul (mpC (ratR.neg h)) (Tm L R M (pm L R M g h n) i))) = _
  rw [evP_add, ev_k, ev_T L R ρ M _ _ (fun _ => rfl)]
  rfl

/-! ## the bounds -/

variable (n0 n1 : B → A → Q) (r c dl : Q) (h0 : ratO.le ratR.zero h) (r0 : ratO.le ratR.zero r) (c0 : ratO.le ratR.zero c) (dl0 : ratO.le ratR.zero dl)
  (b0 : ∀ p i, Ab (mv ρ M p i) (n0 p i)) (b1 : ∀ p i, Ab (md ρ δ M p i) (n1 p i))
  (hr : ∀ p, ratO.le (sm ratR (fun i => n0 p i) L) r) (hc : ∀ i, ratO.le (sm ratR (fun p => n0 p i) R) c)
  (hd : ∀ i, ratO.le (sm ratR (fun p => ratR.add (ratR.mul (n0 p i) (sm ratR (fun j => n1 p j) L)) (ratR.mul (n1 p i) r)) R) dl)

theorem ip_b (m n : A → Q) (hm : ∀ i, Ab (m i) (n i)) (x : A → Q) (X : Q) (hx : ∀ i, Ab (x i) X) : Ab (ip L m x) (ratR.mul (sm ratR n L) X) := by
  rw [← sm_r]
  exact ab_sm _ _ (fun i => ab_mul _ _ _ _ (hm i) (hx i)) L

/-- κ -/
def kp : Q := ratR.add ratR.one (ratR.mul h (ratR.mul r c))

include h0 r0 b0 hr hc in
theorem S_b (x : A → Q) (X : Q) (X0 : ratO.le ratR.zero X) (hx : ∀ i, Ab (x i) X) (i : A) : Ab (S1 (GramOp.T L R (mv ρ M)) h x i) (ratR.mul (kp h r c) X) := by
  have a : Ab (GramOp.T L R (mv ρ M) x i) (ratR.mul c (ratR.mul r X)) := by
    refine ab_le _ (sm ratR (fun p => ratR.mul (n0 p i) (ratR.mul r X)) R) _ (ab_sm _ _ (fun p => ab_mul _ _ _ _ (b0 p i) ?_) R) ?_
    · exact ab_le _ _ _ (ip_b L _ _ (b0 p) x X hx) (mul_r _ _ _ (hr p) X0)
    · rw [sm_r]
      exact mul_r _ _ _ (hc i) (ratO.mul_nonneg _ _ r0 X0)
  have b := ab_add _ _ _ _ (hx i) (ab_ng _ _ (ab_c h _ _ h0 a))
  have e1 : S1 (GramOp.T L R (mv ρ M)) h x i = ratR.add (x i) (ratR.neg (ratR.mul h (GramOp.T L R (mv ρ M) x i))) := by
    show ratR.add (x i) (ratR.mul (ratR.neg h) (GramOp.T L R (mv ρ M) x i)) = _
    generalize GramOp.T L R (mv ρ M) x i = y
    lib_ring
  have e2 : ratR.mul (kp h r c) X = ratR.add X (ratR.mul h (ratR.mul c (ratR.mul r X))) := by
    unfold kp
    lib_ring
  rw [e1, e2]
  exact b

include b0 b1 hr hd in
theorem E_b (x : A → Q) (X : Q) (X0 : ratO.le ratR.zero X) (hx : ∀ i, Ab (x i) X) (i : A) : Ab (Et ρ δ L R M x i) (ratR.mul dl X) := by
  refine ab_le _ _ _ (ab_sm _ (fun p => ratR.mul (ratR.add (ratR.mul (n0 p i) (sm ratR (fun j => n1 p j) L)) (ratR.mul (n1 p i) r)) X) (fun p => ?_) R) ?_
  · have a := ab_add _ _ _ _ (ab_mul _ _ _ _ (b0 p i) (ip_b L _ _ (b1 p) x X hx))
      (ab_mul _ _ _ _ (b1 p i) (ab_le _ _ _ (ip_b L _ _ (b0 p) x X hx) (mul_r _ _ _ (hr p) X0)))
    refine ab_le _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
    generalize sm ratR (fun j => n1 p j) L = s
    generalize n0 p i = u
    generalize n1 p i = v
    lib_ring
  · rw [sm_r]
    exact mul_r _ _ _ (hd i) X0

include h0 r0 c0 in
theorem kp_1 : ratO.le ratR.one (kp h r c) := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ h0 (ratO.mul_nonneg _ _ r0 c0)) ?_
  unfold kp
  lib_ring

include h0 r0 c0 in
theorem kpn (n : Nat) : ratO.le ratR.zero (pwR ratR (kp h r c) n) := by
  induction n with
  | zero => exact LimLe.one_pos.1
  | succ n ih => exact ratO.mul_nonneg _ _ ih (ratO.le_trans _ _ _ LimLe.one_pos.1 (kp_1 h r c h0 r0 c0))

variable (G : Q) (G0 : ratO.le ratR.zero G) (hG : ∀ i, Ab (evP ρ (g i)) G)

include h0 r0 c0 b0 hr hc G0 hG in
/-- **the size of p_n** -/
theorem p_b : ∀ n i, Ab (pv ρ L R M g h n i) (ratR.mul (pwR ratR (kp h r c) n) G)
  | 0, i => by
    rw [show ratR.mul (pwR ratR (kp h r c) 0) G = G from ratR.one_mul G]
    exact hG i
  | n + 1, i => by
    rw [v_step]
    refine ab_le _ _ _ (S_b ρ L R M h n0 r c h0 r0 b0 hr hc _ _ (ratO.mul_nonneg _ _ (kpn h r c h0 r0 c0 n) G0) (p_b n) i) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.mul (ratR.mul (pwR ratR (kp h r c) n) (kp h r c)) G
    generalize pwR ratR (kp h r c) n = x
    generalize kp h r c = y
    lib_ring

include h0 r0 c0 dl0 b0 b1 hr hc hd G0 hG in
/-- **the change of the operator** -/
theorem rem : ∀ n i, Ab (ratR.add (pd ρ δ L R M g h n i) (ratR.neg (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i)))
    (ratR.mul (pwR ratR (kp h r c) n) (ratR.mul (cN ratR n) (ratR.mul h (ratR.mul dl G))))
  | 0, i => by
    have e : ratR.add (pd ρ δ L R M g h 0 i) (ratR.neg (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) 0 i)) = ratR.zero := ratR.add_neg _
    rw [e]
    have z : ratO.le ratR.zero (ratR.mul (pwR ratR (kp h r c) 0) (ratR.mul (cN ratR 0) (ratR.mul h (ratR.mul dl G)))) :=
      ratO.mul_nonneg _ _ (kpn h r c h0 r0 c0 0) (ratO.mul_nonneg _ _ (ratO.le_refl _) (ratO.mul_nonneg _ _ h0 (ratO.mul_nonneg _ _ dl0 G0)))
    generalize ratR.mul (pwR ratR (kp h r c) 0) (ratR.mul (cN ratR 0) (ratR.mul h (ratR.mul dl G))) = y at z
    refine ⟨ratO.le_trans _ _ _ z (R2aAbs.leq ratR ratO _ _ ?_), ratO.le_trans _ _ _ z (R2aAbs.leq ratR ratO _ _ ?_)⟩ <;> lib_ring
  | n + 1, i => by
    have H := op L R (mv ρ M)
    have y0 := kpn h r c h0 r0 c0 n
    have k1 := kp_1 h r c h0 r0 c0
    have hz := ratO.mul_nonneg _ _ h0 (ratO.mul_nonneg _ _ dl0 G0)
    have a := S_b ρ L R M h n0 r c h0 r0 b0 hr hc _ _
      (ratO.mul_nonneg _ _ y0 (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO LimLe.one_pos.1 n) hz)) (rem n) i
    have b := ab_ng _ _ (ab_c h _ _ h0 (E_b ρ δ L R M n0 n1 r dl b0 b1 hr hd _ _ (ratO.mul_nonneg _ _ y0 G0)
      (p_b ρ L R M g h n0 r c h0 r0 c0 b0 hr hc G G0 hG n) i))
    have s := ab_add _ _ _ _ a b
    have e : ratR.add (pd ρ δ L R M g h (n + 1) i) (ratR.neg (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) (n + 1) i)) =
        ratR.add (S1 (GramOp.T L R (mv ρ M)) h (fun i => ratR.add (pd ρ δ L R M g h n i) (ratR.neg (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i))) i)
          (ratR.neg (ratR.mul h (Et ρ δ L R M (pv ρ L R M g h n) i))) := by
      rw [d_step]
      show ratR.add (ratR.add (ratR.add (pd ρ δ L R M g h n i) (ratR.mul (ratR.neg h) (GramOp.T L R (mv ρ M) (pd ρ δ L R M g h n) i))) _)
          (ratR.neg (ratR.add (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i) (ratR.mul (ratR.neg h) (GramOp.T L R (mv ρ M) (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n) i)))) =
        ratR.add (ratR.add (ratR.add (pd ρ δ L R M g h n i) (ratR.neg (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i))) (ratR.mul (ratR.neg h) (GramOp.T L R (mv ρ M) _ i))) _
      rw [H.cg (fun i => ratR.add (pd ρ δ L R M g h n i) (ratR.neg (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i)))
        (fun i => ratR.add (pd ρ δ L R M g h n i) (ratR.mul (ratR.neg ratR.one) (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i))) (fun i => by
          generalize pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i = x
          generalize pd ρ δ L R M g h n i = y
          lib_ring) i, H.ad, H.sc]
      generalize GramOp.T L R (mv ρ M) (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n) i = x1
      generalize GramOp.T L R (mv ρ M) (pd ρ δ L R M g h n) i = x2
      generalize Et ρ δ L R M (pv ρ L R M g h n) i = x3
      generalize pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i = x4
      generalize pd ρ δ L R M g h n i = x5
      lib_ring
    rw [e]
    refine ab_le _ _ _ s ?_
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ y0 hz) (UVRec.to_sub ratR ratO _ _ k1)) ?_
    show ratR.add (ratR.mul (ratR.mul (pwR ratR (kp h r c) n) (kp h r c)) (ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.mul h (ratR.mul dl G)))) _ = _
    generalize pwR ratR (kp h r c) n = x
    generalize kp h r c = y
    generalize cN ratR n = z
    lib_ring

include h0 r0 c0 b0 hr hc in
theorem pw_b (x : A → Q) (X : Q) (X0 : ratO.le ratR.zero X) (hx : ∀ i, Ab (x i) X) : ∀ n i, Ab (pw (GramOp.T L R (mv ρ M)) h x n i) (ratR.mul (pwR ratR (kp h r c) n) X)
  | 0, i => by
    rw [show ratR.mul (pwR ratR (kp h r c) 0) X = X from ratR.one_mul X]
    exact hx i
  | n + 1, i => by
    refine ab_le _ _ _ (S_b ρ L R M h n0 r c h0 r0 b0 hr hc _ _ (ratO.mul_nonneg _ _ (kpn h r c h0 r0 c0 n) X0) (pw_b x X X0 hx n) i) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.mul (ratR.mul (pwR ratR (kp h r c) n) (kp h r c)) X
    generalize pwR ratR (kp h r c) n = u
    generalize kp h r c = v
    lib_ring

include h0 r0 c0 dl0 b0 b1 hr hc hd G0 hG in
/-- **the derivative of p_n** -/
theorem d_b (G' : Q) (G0' : ratO.le ratR.zero G') (hG' : ∀ i, Ab (dP ρ δ (g i)) G') (n : Nat) (i : A) :
    Ab (pd ρ δ L R M g h n i) (ratR.mul (pwR ratR (kp h r c) n) (ratR.add G' (ratR.mul (cN ratR n) (ratR.mul h (ratR.mul dl G))))) := by
  have a := ab_add _ _ _ _ (rem ρ δ L R M g h n0 n1 r c dl h0 r0 c0 dl0 b0 b1 hr hc hd G G0 hG n i) (pw_b ρ L R M h n0 r c h0 r0 c0 b0 hr hc _ G' G0' hG' n i)
  have e : pd ρ δ L R M g h n i = ratR.add (ratR.add (pd ρ δ L R M g h n i) (ratR.neg (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i))) (pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i) := by
    generalize pd ρ δ L R M g h n i = x
    generalize pw (GramOp.T L R (mv ρ M)) h (fun j => dP ρ δ (g j)) n i = y
    lib_ring
  rw [e]
  refine ab_le _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
  generalize pwR ratR (kp h r c) n = x
  generalize cN ratR n = z
  lib_ring
end

end SmoothDer
#print axioms SmoothDer.ab_ng
#print axioms SmoothDer.ab_sm
#print axioms SmoothDer.sm_r
#print axioms SmoothDer.mul_r
#print axioms SmoothDer.dP_s
#print axioms SmoothDer.dP_k
#print axioms SmoothDer.d_T
#print axioms SmoothDer.d_step
#print axioms SmoothDer.v_step
#print axioms SmoothDer.ip_b
#print axioms SmoothDer.S_b
#print axioms SmoothDer.E_b
#print axioms SmoothDer.kp_1
#print axioms SmoothDer.kpn
#print axioms SmoothDer.p_b
#print axioms SmoothDer.rem
#print axioms SmoothDer.pw_b
#print axioms SmoothDer.d_b
