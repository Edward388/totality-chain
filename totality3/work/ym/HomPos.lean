/-
  ym/HomPos — T45, CL1-b2, step 2: a homogeneous polynomial of even degree in the four quaternion coordinates that is ≥ 0 at every
  rational point has S³-moment ≥ 0.  No certificate (sum of squares) is needed.
    S4 n f      the sum of f over four independent sums of n signs
    L c B f     (n+1) |f n − c B n| ≤ C B n for all n: f = c B up to lower order;  L_mul, L_add, L_smul
    L_mono      S4 of a monomial is its Gaussian moment times 16^n N^M up to lower order (ym/RadMom.lead)
    L_pos       if f ≥ 0 and B > 0 then c ≥ 0 (Archimedes)
    hom_pos     **the theorem**
  Lean 4 core only, no axioms.
-/
import ym.RadMom
import ym.UpperRat
import stmt.clay.HaarScale
import lib.SqrtLip

namespace HomPos

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing RadMom
open Open.YangMillsC.HaarScale (V4 z0 o1 sumL_ex)
open Open.YangMillsC.HaarGM (ex wq momP_WL)
open Gauss (gm GM)
open SU2Char (cN cN_add)

/-! ## leading terms -/

theorem ab_mul2 (x y a b : Q) (h : ab ratR ratO x a) (g : ab ratR ratO y b) : ab ratR ratO (ratR.mul x y) (ratR.mul a b) := by
  have half : ∀ z : Q, ratO.le ratR.zero (ratR.add z z) → ratO.le ratR.zero z := fun z hz => by
    cases ratO.le_total ratR.zero z with
    | inl a => exact a
    | inr a => exact ratO.le_trans _ _ _ hz (UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ a) (by lib_ring))
  have p1 := UVRec.to_sub ratR ratO _ _ h.1
  have p2 := UVRec.to_sub ratR ratO _ _ h.2
  have q1 := UVRec.to_sub ratR ratO _ _ g.1
  have q2 := UVRec.to_sub ratR ratO _ _ g.2
  constructor
  · refine UVRec.of_sub ratR ratO _ _ (half _ ?_)
    refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ p1 q2) (ratO.mul_nonneg _ _ p2 q1)) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring
  · refine UVRec.of_sub ratR ratO _ _ (half _ ?_)
    refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ p1 q1) (ratO.mul_nonneg _ _ p2 q2)) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring

/-- f = c B up to lower order -/
def L (c : Q) (B f : Nat → Q) : Prop :=
  ∃ C, ratO.le ratR.zero C ∧ ∀ n, ab ratR ratO (ratR.mul (cN ratR (n + 1)) (ratR.add (f n) (ratR.neg (ratR.mul c (B n))))) (ratR.mul C (B n))

theorem L_ext (c c' : Q) (B B' f f' : Nat → Q) (hc : c = c') (hB : ∀ n, B n = B' n) (hf : ∀ n, f n = f' n) (h : L c B f) : L c' B' f' := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun n => by
    rw [← hc, ← hB, ← hf]
    exact h n⟩

theorem L_add (c d : Q) (B f g : Nat → Q) (hf : L c B f) (hg : L d B g) : L (ratR.add c d) B (fun n => ratR.add (f n) (g n)) := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨D, hD, k⟩ := hg
  refine ⟨ratR.add C D, UVRec.nn_add ratR ratO _ _ hC hD, fun n => ?_⟩
  have s := ab_add ratR ratO _ _ _ _ (h n) (k n)
  rw [show ratR.mul (ratR.add C D) (B n) = ratR.add (ratR.mul C (B n)) (ratR.mul D (B n)) from by lib_ring,
    show ratR.mul (cN ratR (n + 1)) (ratR.add (ratR.add (f n) (g n)) (ratR.neg (ratR.mul (ratR.add c d) (B n)))) =
      ratR.add (ratR.mul (cN ratR (n + 1)) (ratR.add (f n) (ratR.neg (ratR.mul c (B n))))) (ratR.mul (cN ratR (n + 1)) (ratR.add (g n) (ratR.neg (ratR.mul d (B n))))) from by lib_ring]
  exact s

theorem L_smul (a c : Q) (B f : Nat → Q) (hf : L c B f) : L (ratR.mul a c) B (fun n => ratR.mul a (f n)) := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨D, hD, d⟩ := ab_c ratR ratO a
  refine ⟨ratR.mul D C, ratO.mul_nonneg _ _ hD hC, fun n => ?_⟩
  have s := d _ _ (h n)
  rw [show ratR.mul (ratR.mul D C) (B n) = ratR.mul D (ratR.mul C (B n)) from by lib_ring,
    show ratR.mul (cN ratR (n + 1)) (ratR.add (ratR.mul a (f n)) (ratR.neg (ratR.mul (ratR.mul a c) (B n)))) =
      ratR.mul a (ratR.mul (cN ratR (n + 1)) (ratR.add (f n) (ratR.neg (ratR.mul c (B n))))) from by lib_ring]
  exact s

theorem L_zero (B f : Nat → Q) (hB : ∀ n, ratO.le ratR.zero (B n)) (h : ∀ n, f n = ratR.zero) : L ratR.zero B f := ⟨ratR.zero, ratO.le_refl _, fun n => by
  rw [h, show ratR.mul (cN ratR (n + 1)) (ratR.add ratR.zero (ratR.neg (ratR.mul ratR.zero (B n)))) = ratR.zero from by lib_ring,
    show ratR.mul ratR.zero (B n) = ratR.zero from by lib_ring]
  exact ab_zero ratR ratO _ (ratO.le_refl _)⟩

theorem cN1 (n : Nat) : ratO.le ratR.one (cN ratR (n + 1)) := N_ge ratR ratO one_nn n

/-- |f| ≤ C B -/
theorem L_bd (c : Q) (B f : Nat → Q) (hB : ∀ n, ratO.le ratR.zero (B n)) (h : L c B f) : ∃ C, ratO.le ratR.zero C ∧ ∀ n, ab ratR ratO (f n) (ratR.mul C (B n)) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, d⟩ := ab_c ratR ratO c
  refine ⟨ratR.add C D, UVRec.nn_add ratR ratO _ _ hC hD, fun n => ?_⟩
  have one : ∀ x b : Q, ratO.le ratR.zero b → ratO.le (ratR.mul (cN ratR (n + 1)) x) b → ratO.le x b := fun x b hb hx => by
    cases ratO.le_total ratR.zero x with
    | inl a => exact ratO.le_trans _ _ _ (UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (cN1 n)) a) (by lib_ring)) hx
    | inr a => exact ratO.le_trans _ _ _ a hb
  have b0 := ratO.mul_nonneg _ _ hC (hB n)
  have e : ab ratR ratO (ratR.add (f n) (ratR.neg (ratR.mul c (B n)))) (ratR.mul C (B n)) :=
    ⟨one _ _ b0 (h n).1, one _ _ b0 (by
      rw [show ratR.mul (cN ratR (n + 1)) (ratR.neg (ratR.add (f n) (ratR.neg (ratR.mul c (B n))))) =
        ratR.neg (ratR.mul (cN ratR (n + 1)) (ratR.add (f n) (ratR.neg (ratR.mul c (B n))))) from by lib_ring]
      exact (h n).2)⟩
  have bb : ab ratR ratO (B n) (B n) := ⟨ratO.le_refl _, UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (hB n) (hB n)) (by lib_ring)⟩
  have s := ab_add ratR ratO _ _ _ _ e (d _ _ bb)
  rw [show ratR.add (ratR.add (f n) (ratR.neg (ratR.mul c (B n)))) (ratR.mul c (B n)) = f n from by lib_ring,
    show ratR.add (ratR.mul C (B n)) (ratR.mul D (B n)) = ratR.mul (ratR.add C D) (B n) from by lib_ring] at s
  exact s

/-- **leading terms multiply** -/
theorem L_mul (c d : Q) (B E f g : Nat → Q) (hB : ∀ n, ratO.le ratR.zero (B n)) (hE : ∀ n, ratO.le ratR.zero (E n)) (hf : L c B f) (hg : L d E g) :
    L (ratR.mul c d) (fun n => ratR.mul (B n) (E n)) (fun n => ratR.mul (f n) (g n)) := by
  obtain ⟨F, hF, bf⟩ := L_bd c B f hB hf
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨D, hD, k⟩ := hg
  obtain ⟨A, hA, a⟩ := ab_c ratR ratO d
  refine ⟨ratR.add (ratR.mul F D) (ratR.mul A C), UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hF hD) (ratO.mul_nonneg _ _ hA hC), fun n => ?_⟩
  have s1 := ab_mul2 _ _ _ _ (bf n) (k n)
  have s2 := a _ _ (ab_mul ratR ratO _ _ _ (hE n) (h n))
  have s := ab_add ratR ratO _ _ _ _ s1 s2
  rw [show ratR.mul (cN ratR (n + 1)) (ratR.add (ratR.mul (f n) (g n)) (ratR.neg (ratR.mul (ratR.mul c d) (ratR.mul (B n) (E n))))) =
      ratR.add (ratR.mul (f n) (ratR.mul (cN ratR (n + 1)) (ratR.add (g n) (ratR.neg (ratR.mul d (E n))))))
        (ratR.mul d (ratR.mul (E n) (ratR.mul (cN ratR (n + 1)) (ratR.add (f n) (ratR.neg (ratR.mul c (B n))))))) from by lib_ring,
    show ratR.mul (ratR.add (ratR.mul F D) (ratR.mul A C)) (ratR.mul (B n) (E n)) =
      ratR.add (ratR.mul (ratR.mul F (B n)) (ratR.mul D (E n))) (ratR.mul A (ratR.mul (E n) (ratR.mul C (B n)))) from by lib_ring]
  exact s

/-- **a nonnegative sequence has a nonnegative leading coefficient** -/
theorem L_pos (c : Q) (B f : Nat → Q) (hB : ∀ n, YMChain.Pos ratR ratO (B n)) (hf : ∀ n, ratO.le ratR.zero (f n)) (h : L c B f) : ratO.le ratR.zero c := by
  obtain ⟨C, _, h⟩ := h
  cases ratO.le_total ratR.zero c with
  | inl a => exact a
  | inr a =>
    have a' : ratO.le ratR.zero (ratR.neg c) := ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ a) (R2aAbs.leq ratR ratO _ _ (by lib_ring))
    cases LibSqrtLip.decQ (ratR.neg c) ratR.zero with
    | isTrue e =>
      refine R2aAbs.leq ratR ratO _ _ ?_
      refine Eq.trans (b := ratR.neg (ratR.neg c)) ?_ (by lib_ring)
      rw [e]
      lib_ring
    | isFalse e =>
      obtain ⟨n, hn⟩ := UpperRat.harchQ (ratR.neg c) C a' e
      refine absurd ?_ hn
      apply UVRec.of_sub ratR ratO
      apply B2Box.nn_cancel ratR ratO _ _ (hB n)
      have t1 := UVRec.to_sub ratR ratO _ _ (h n).1
      have t2 := ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ one_nn (cN1 n)) (hf n)
      have t3 := ratO.mul_nonneg _ _ a' (hB n).1
      refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ t1 t2) t3) (R2aAbs.leq ratR ratO _ _ ?_)
      show _ = ratR.mul (B n) (ratR.add C (ratR.neg (ratR.mul (cN ratR n) (ratR.neg c))))
      rw [show cN ratR (n + 1) = ratR.add ratR.one (cN ratR n) from rfl]
      lib_ring

/-! ## four sums -/

def S4 (n : Nat) (f : Q → Q → Q → Q → Q) : Q :=
  Sm ratR n (fun a => Sm ratR n (fun b => Sm ratR n (fun c => Sm ratR n (fun d => f a b c d) ratR.zero) ratR.zero) ratR.zero) ratR.zero

theorem S4_ext (n : Nat) (f g : Q → Q → Q → Q → Q) (h : ∀ a b c d, f a b c d = g a b c d) : S4 n f = S4 n g :=
  Sm_ext ratR _ _ (fun a => Sm_ext ratR _ _ (fun b => Sm_ext ratR _ _ (fun c => Sm_ext ratR _ _ (fun d => h a b c d) n _) n _) n _) n _

theorem S4_add (n : Nat) (f g : Q → Q → Q → Q → Q) : S4 n (fun a b c d => ratR.add (f a b c d) (g a b c d)) = ratR.add (S4 n f) (S4 n g) :=
  (Sm_ext ratR _ _ (fun a => (Sm_ext ratR _ _ (fun b => (Sm_ext ratR _ _ (fun c => Sm_add ratR _ _ n _) n _).trans (Sm_add ratR _ _ n _)) n _).trans (Sm_add ratR _ _ n _)) n _).trans (Sm_add ratR _ _ n _)

theorem S4_smul (n : Nat) (e : Q) (f : Q → Q → Q → Q → Q) : S4 n (fun a b c d => ratR.mul e (f a b c d)) = ratR.mul e (S4 n f) :=
  (Sm_ext ratR _ _ (fun a => (Sm_ext ratR _ _ (fun b => (Sm_ext ratR _ _ (fun c => Sm_smul ratR _ _ n _) n _).trans (Sm_smul ratR _ _ n _)) n _).trans (Sm_smul ratR _ _ n _)) n _).trans (Sm_smul ratR _ _ n _)

theorem S4_nn (n : Nat) (f : Q → Q → Q → Q → Q) (h : ∀ a b c d, ratO.le ratR.zero (f a b c d)) : ratO.le ratR.zero (S4 n f) :=
  Sm_nn ratR ratO _ (fun a => Sm_nn ratR ratO _ (fun b => Sm_nn ratR ratO _ (fun c => Sm_nn ratR ratO _ (fun d => h a b c d) n _) n _) n _) n _

/-- the sum of a product of four functions -/
theorem S4_prod (n : Nat) (f g h k : Q → Q) : S4 n (fun a b c d => ratR.mul (f a) (ratR.mul (g b) (ratR.mul (h c) (k d)))) =
    ratR.mul (Sm ratR n f ratR.zero) (ratR.mul (Sm ratR n g ratR.zero) (ratR.mul (Sm ratR n h ratR.zero) (Sm ratR n k ratR.zero))) := by
  have r : ∀ (F : Q → Q) (e : Q), Sm ratR n (fun y => ratR.mul (F y) e) ratR.zero = ratR.mul (Sm ratR n F ratR.zero) e := fun F e =>
    ((Sm_ext ratR _ _ (fun y => ratR.mul_comm _ _) n _).trans (Sm_smul ratR e F n _)).trans (ratR.mul_comm _ _)
  refine Eq.trans (Sm_ext ratR _ (fun a => ratR.mul (f a) (ratR.mul (Sm ratR n g ratR.zero) (ratR.mul (Sm ratR n h ratR.zero) (Sm ratR n k ratR.zero)))) (fun a => ?_) n _) (r _ _)
  refine Eq.trans (Sm_ext ratR _ (fun b => ratR.mul (f a) (ratR.mul (g b) (ratR.mul (Sm ratR n h ratR.zero) (Sm ratR n k ratR.zero)))) (fun b => ?_) n _)
    ((Sm_smul ratR _ (fun b => ratR.mul (g b) (ratR.mul (Sm ratR n h ratR.zero) (Sm ratR n k ratR.zero))) n _).trans (congrArg (ratR.mul (f a)) (r _ _)))
  refine Eq.trans (Sm_ext ratR _ (fun c => ratR.mul (f a) (ratR.mul (g b) (ratR.mul (h c) (Sm ratR n k ratR.zero)))) (fun c => ?_) n _)
    ((Sm_smul ratR _ (fun c => ratR.mul (g b) (ratR.mul (h c) (Sm ratR n k ratR.zero))) n _).trans (congrArg (ratR.mul (f a))
      ((Sm_smul ratR _ (fun c => ratR.mul (h c) (Sm ratR n k ratR.zero)) n _).trans (congrArg (ratR.mul (g b)) (r _ _)))))
  exact (Sm_smul ratR _ (fun d => ratR.mul (g b) (ratR.mul (h c) (k d))) n _).trans (congrArg (ratR.mul (f a))
    ((Sm_smul ratR _ (fun d => ratR.mul (h c) (k d)) n _).trans (congrArg (ratR.mul (g b)) (Sm_smul ratR _ k n _))))

/-! ## monomials -/

/-- the point (a, b, c, d) -/
def pt4 (a b c d : Q) : Nat → Q
  | 0 => a
  | 1 => b
  | 2 => c
  | _ + 3 => d

theorem mono4 (a b c d : Q) : ∀ m : List Nat, V4 m → evMono (pt4 a b c d) m =
    ratR.mul (p ratR a (cntN 0 m)) (ratR.mul (p ratR b (cntN 1 m)) (ratR.mul (p ratR c (cntN 2 m)) (p ratR d (cntN 3 m))))
  | [], _ => by
    show ratR.one = ratR.mul ratR.one (ratR.mul ratR.one (ratR.mul ratR.one ratR.one))
    lib_ring
  | v :: m, h => by
    have ih := mono4 a b c d m (fun w hw => h w (List.Mem.tail _ hw))
    show ratR.mul (pt4 a b c d v) (evMono (pt4 a b c d) m) = _
    rw [ih]
    rcases GaussQuat.lt4 v (h v (List.Mem.head _)) with e | e | e | e <;> subst e
    · show _ = ratR.mul (p ratR a (1 + cntN 0 m)) (ratR.mul (p ratR b (0 + cntN 1 m)) (ratR.mul (p ratR c (0 + cntN 2 m)) (p ratR d (0 + cntN 3 m))))
      rw [z0, z0, z0, o1]
      show ratR.mul a _ = ratR.mul (ratR.mul (p ratR a (cntN 0 m)) a) _
      lib_ring
    · show _ = ratR.mul (p ratR a (0 + cntN 0 m)) (ratR.mul (p ratR b (1 + cntN 1 m)) (ratR.mul (p ratR c (0 + cntN 2 m)) (p ratR d (0 + cntN 3 m))))
      rw [z0, z0, z0, o1]
      show ratR.mul b _ = ratR.mul _ (ratR.mul (ratR.mul (p ratR b (cntN 1 m)) b) _)
      lib_ring
    · show _ = ratR.mul (p ratR a (0 + cntN 0 m)) (ratR.mul (p ratR b (0 + cntN 1 m)) (ratR.mul (p ratR c (1 + cntN 2 m)) (p ratR d (0 + cntN 3 m))))
      rw [z0, z0, z0, o1]
      show ratR.mul c _ = ratR.mul _ (ratR.mul _ (ratR.mul (ratR.mul (p ratR c (cntN 2 m)) c) _))
      lib_ring
    · show _ = ratR.mul (p ratR a (0 + cntN 0 m)) (ratR.mul (p ratR b (0 + cntN 1 m)) (ratR.mul (p ratR c (0 + cntN 2 m)) (p ratR d (1 + cntN 3 m))))
      rw [z0, z0, z0, o1]
      show ratR.mul d _ = ratR.mul _ (ratR.mul _ (ratR.mul _ (ratR.mul (p ratR d (cntN 3 m)) d)))
      lib_ring

/-- 16^n N^M -/
def B4 (M n : Nat) : Q := ratR.mul (ratR.mul (w ratR n) (ratR.mul (w ratR n) (ratR.mul (w ratR n) (w ratR n)))) (p ratR (cN ratR (n + 1)) M)

theorem p_add (y : Q) (a : Nat) : ∀ b, p ratR y (a + b) = ratR.mul (p ratR y a) (p ratR y b)
  | 0 => by
    show p ratR y a = ratR.mul (p ratR y a) ratR.one
    lib_ring
  | b + 1 => by
    show ratR.mul (p ratR y (a + b)) y = ratR.mul (p ratR y a) (ratR.mul (p ratR y b) y)
    rw [p_add y a b]
    lib_ring

theorem pos_mul (x y : Q) (hx : YMChain.Pos ratR ratO x) (hy : YMChain.Pos ratR ratO y) : YMChain.Pos ratR ratO (ratR.mul x y) :=
  ⟨ratO.mul_nonneg _ _ hx.1 hy.1, fun e => by
    have a : ratO.le ratR.zero (ratR.mul x (ratR.neg y)) := R2aAbs.leq ratR ratO _ _ (by
      refine Eq.trans (b := ratR.neg (ratR.mul x y)) ?_ (by lib_ring)
      rw [e]
      lib_ring)
    have b := B2Box.nn_cancel ratR ratO _ _ hx a
    exact hy.2 (ratO.le_antisymm _ _ (UVRec.of_cert ratR ratO _ _ _ b (by lib_ring)) hy.1)⟩

theorem pos_ge (x : Q) (h : ratO.le ratR.one x) : YMChain.Pos ratR ratO x := ⟨ratO.le_trans _ _ _ one_nn h, fun e => by
  rw [e] at h
  exact HaarGenS.one_ne (ratO.le_antisymm _ _ h one_nn)⟩

theorem w_ge : ∀ n, ratO.le ratR.one (w ratR n)
  | 0 => ratO.le_refl _
  | n + 1 => UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ (w_ge n)) (ratO.le_trans _ _ _ one_nn (w_ge n))) (by
      show ratR.add (ratR.add (w ratR n) (w ratR n)) (ratR.neg ratR.one) = _
      lib_ring)

theorem p_pos (y : Q) (hy : YMChain.Pos ratR ratO y) : ∀ M, YMChain.Pos ratR ratO (p ratR y M)
  | 0 => pos_ge _ (ratO.le_refl _)
  | M + 1 => pos_mul _ _ (p_pos y hy M) hy

theorem B4_pos (M n : Nat) : YMChain.Pos ratR ratO (B4 M n) := by
  have a := pos_ge _ (w_ge n)
  exact pos_mul _ _ (pos_mul _ _ a (pos_mul _ _ a (pos_mul _ _ a a))) (p_pos _ (pos_ge _ (cN1 n)) M)

theorem A_nn' (j n : Nat) : ratO.le ratR.zero (A ratR j n) := A_nn ratR ratO one_nn j n

theorem gm_dd : ∀ j, cN ratR (gm (dd j)) = oc ratR j
  | 0 => by
    show ratR.add ratR.one ratR.zero = ratR.one
    lib_ring
  | j + 1 => by
    show cN ratR ((dd j + 1) * gm (dd j)) = ratR.mul (cN ratR (dd j + 1)) (oc ratR j)
    rw [SU2CharExp.cN_mul, gm_dd j]

theorem gm_odd : ∀ j, gm (dd j + 1) = 0
  | 0 => rfl
  | j + 1 => by
    show (dd j + 1 + 1) * gm (dd j + 1) = 0
    rw [gm_odd j]
    rfl

theorem L_mu (j : Nat) : L (cN ratR (gm (dd j))) (A ratR j) (mu ratR (dd j)) := by
  rw [gm_dd]
  exact lead ratR ratO one_nn j

theorem dd_add (a : Nat) : ∀ b, dd (a + b) = dd a + dd b
  | 0 => rfl
  | b + 1 => congrArg (fun x => x + 2) (dd_add a b)

theorem dd_inj (a b : Nat) (h : dd a = dd b) : a = b := by
  cases Nat.lt_or_ge a b with
  | inl l =>
    obtain ⟨d, e⟩ := LibNatSub.le_ex l
    have := dd_mono (a + 1) d
    rw [← e, ← h] at this
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self (dd a))) this) (Nat.lt_irrefl _)
  | inr l =>
    cases Nat.lt_or_ge b a with
    | inl l' =>
      obtain ⟨d, e⟩ := LibNatSub.le_ex l'
      have := dd_mono (b + 1) d
      rw [← e, h] at this
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self (dd b))) this) (Nat.lt_irrefl _)
    | inr l' => exact Nat.le_antisymm l' l

/-- **the leading term of a monomial** -/
theorem L_mono (e0 e1 e2 e3 M : Nat) (h : e0 + (e1 + (e2 + e3)) = dd M) :
    L (cN ratR (GM [e0, e1, e2, e3])) (B4 M) (fun n => ratR.mul (mu ratR e0 n) (ratR.mul (mu ratR e1 n) (ratR.mul (mu ratR e2 n) (mu ratR e3 n)))) := by
  have g : cN ratR (GM [e0, e1, e2, e3]) = ratR.mul (cN ratR (gm e0)) (ratR.mul (cN ratR (gm e1)) (ratR.mul (cN ratR (gm e2)) (cN ratR (gm e3)))) := by
    show cN ratR (gm e0 * (gm e1 * (gm e2 * (gm e3 * 1)))) = _
    rw [Nat.mul_one, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
  rw [g]
  have zz : ∀ j, cN ratR (gm (dd j + 1)) = ratR.zero := fun j => by
    rw [gm_odd]
    rfl
  have b0 : ∀ n, ratO.le ratR.zero (B4 M n) := fun n => (B4_pos M n).1
  have oz := fun j n => odd0 ratR ratO j n
  obtain ⟨l0, h0⟩ := half_cases e0
  obtain ⟨l1, h1⟩ := half_cases e1
  obtain ⟨l2, h2⟩ := half_cases e2
  obtain ⟨l3, h3⟩ := half_cases e3
  cases h0 with
  | inr h0 =>
    rw [h0, zz, show ∀ x : Q, ratR.mul ratR.zero x = ratR.zero from fun x => by lib_ring]
    exact L_zero _ _ b0 (fun n => by
      show ratR.mul (mu ratR (dd l0 + 1) n) _ = ratR.zero
      rw [oz]
      generalize ratR.mul (mu ratR e1 n) (ratR.mul (mu ratR e2 n) (mu ratR e3 n)) = x
      lib_ring)
  | inl h0 =>
    cases h1 with
    | inr h1 =>
      rw [h1, zz, show ∀ x y : Q, ratR.mul x (ratR.mul ratR.zero y) = ratR.zero from fun x y => by lib_ring]
      exact L_zero _ _ b0 (fun n => by
        show ratR.mul _ (ratR.mul (mu ratR (dd l1 + 1) n) _) = ratR.zero
        rw [oz]
        generalize ratR.mul (mu ratR e2 n) (mu ratR e3 n) = x
        generalize mu ratR e0 n = y
        lib_ring)
    | inl h1 =>
      cases h2 with
      | inr h2 =>
        rw [h2, zz, show ∀ x y z : Q, ratR.mul x (ratR.mul y (ratR.mul ratR.zero z)) = ratR.zero from fun x y z => by lib_ring]
        exact L_zero _ _ b0 (fun n => by
          show ratR.mul _ (ratR.mul _ (ratR.mul (mu ratR (dd l2 + 1) n) _)) = ratR.zero
          rw [oz]
          generalize mu ratR e3 n = x
          generalize mu ratR e0 n = y
          generalize mu ratR e1 n = z
          lib_ring)
      | inl h2 =>
        cases h3 with
        | inr h3 =>
          rw [h3, zz, show ∀ x y z : Q, ratR.mul x (ratR.mul y (ratR.mul z ratR.zero)) = ratR.zero from fun x y z => by lib_ring]
          exact L_zero _ _ b0 (fun n => by
            show ratR.mul _ (ratR.mul _ (ratR.mul _ (mu ratR (dd l3 + 1) n))) = ratR.zero
            rw [oz]
            generalize mu ratR e2 n = x
            generalize mu ratR e0 n = y
            generalize mu ratR e1 n = z
            lib_ring)
        | inl h3 =>
          rw [h0, h1, h2, h3, ← dd_add, ← dd_add, ← dd_add] at h
          have hM := dd_inj _ _ h
          rw [h0, h1, h2, h3]
          have k23 := L_mul _ _ _ _ _ _ (A_nn' l2) (A_nn' l3) (L_mu l2) (L_mu l3)
          have n23 : ∀ n, ratO.le ratR.zero (ratR.mul (A ratR l2 n) (A ratR l3 n)) := fun n => ratO.mul_nonneg _ _ (A_nn' l2 n) (A_nn' l3 n)
          have k123 := L_mul _ _ _ _ _ _ (A_nn' l1) n23 (L_mu l1) k23
          have k := L_mul _ _ _ _ _ _ (A_nn' l0) (fun n => ratO.mul_nonneg _ _ (A_nn' l1 n) (n23 n)) (L_mu l0) k123
          refine L_ext _ _ _ _ _ _ rfl (fun n => ?_) (fun _ => rfl) k
          show ratR.mul (ratR.mul (w ratR n) (p ratR (cN ratR (n + 1)) l0)) (ratR.mul (ratR.mul (w ratR n) (p ratR (cN ratR (n + 1)) l1))
            (ratR.mul (ratR.mul (w ratR n) (p ratR (cN ratR (n + 1)) l2)) (ratR.mul (w ratR n) (p ratR (cN ratR (n + 1)) l3)))) = B4 M n
          unfold B4
          rw [← hM, p_add, p_add, p_add]
          lib_ring

/-! ## the theorem -/

/-- the Gaussian moment -/
def gs : MP → Q
  | [] => ratR.zero
  | (c, m) :: r => ratR.add (ratR.mul c (cN ratR (GM (ex m)))) (gs r)

theorem momP_gs (s : Nat) : ∀ F : MP, (∀ t, t ∈ F → V4 t.2) → (∀ t, t ∈ F → t.2.length = s) → momP F = ratR.mul (gs F) (wq s)
  | [], _, _ => by
    show ratR.zero = ratR.mul ratR.zero (wq s)
    lib_ring
  | (c, m) :: r, hv, hl => by
    show ratR.add (ratR.mul c (momMono m)) (momP r) = ratR.mul (ratR.add (ratR.mul c (cN ratR (GM (ex m)))) (gs r)) (wq s)
    have e : momMono m = ratR.mul (qN (GM (ex m))) (wq s) := by
      have a := Open.YangMillsC.HaarGM.ms_gm (cntN 0 m) (cntN 1 m) (cntN 2 m) (cntN 3 m)
      have b : cntN 0 m + (cntN 1 m + (cntN 2 m + (cntN 3 m + 0))) = s := (sumL_ex m (hv _ (List.Mem.head _))).trans (hl _ (List.Mem.head _))
      rw [b] at a
      exact a
    rw [momP_gs s r (fun t ht => hv t (List.Mem.tail _ ht)) (fun t ht => hl t (List.Mem.tail _ ht)), e, Open.YangMillsC.HaarPos.cN_q]
    lib_ring

theorem L_F (M : Nat) : ∀ F : MP, (∀ t, t ∈ F → V4 t.2) → (∀ t, t ∈ F → t.2.length = dd M) →
    L (gs F) (B4 M) (fun n => S4 n (fun a b c d => evP (pt4 a b c d) F))
  | [], _, _ => L_zero _ _ (fun n => (B4_pos M n).1) (fun n => by
      show S4 n (fun _ _ _ _ => ratR.zero) = ratR.zero
      refine Eq.trans (S4_ext n _ (fun _ _ _ _ => ratR.mul ratR.zero ratR.zero) (fun _ _ _ _ => by lib_ring)) ?_
      rw [S4_smul n ratR.zero (fun _ _ _ _ => ratR.zero)]
      lib_ring)
  | (c, m) :: r, hv, hl => by
    have i := L_F M r (fun t ht => hv t (List.Mem.tail _ ht)) (fun t ht => hl t (List.Mem.tail _ ht))
    have b : cntN 0 m + (cntN 1 m + (cntN 2 m + cntN 3 m)) = dd M := (sumL_ex m (hv _ (List.Mem.head _))).trans (hl _ (List.Mem.head _))
    have j := L_smul c _ _ _ (L_mono _ _ _ _ M b)
    refine L_ext _ _ _ _ _ _ rfl (fun _ => rfl) (fun n => ?_) (L_add _ _ _ _ _ j i)
    show ratR.add (ratR.mul c _) (S4 n (fun a b c d => evP (pt4 a b c d) r)) =
      S4 n (fun x y z u => ratR.add (ratR.mul c (evMono (pt4 x y z u) m)) (evP (pt4 x y z u) r))
    rw [S4_add, S4_smul]
    refine congrArg (fun q => ratR.add (ratR.mul c q) _) ?_
    refine Eq.trans ?_ (S4_ext n _ _ (fun x y z u => (mono4 x y z u m (hv _ (List.Mem.head _))).symm))
    exact (S4_prod n (fun y => p ratR y (cntN 0 m)) (fun y => p ratR y (cntN 1 m)) (fun y => p ratR y (cntN 2 m)) (fun y => p ratR y (cntN 3 m))).symm

theorem wq_nn (s : Nat) : ratO.le ratR.zero (wq s) := by
  have d : ∀ k, 1 ≤ denF k := fun k => by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  have h := pos_ge _ (ratO.le_trans _ _ _ (N_ge ratR ratO one_nn 0) (ThetaDErr.cN_le ratR ratO one_nn 1 (denF (halfN s)) (d _)))
  rw [Open.YangMillsC.HaarPos.cN_q] at h
  exact PlaqW.inv_nn _ h.1 h.2

/-- **a homogeneous polynomial of even degree that is ≥ 0 at every rational point has moment ≥ 0** -/
theorem hom_pos (M : Nat) (F : MP) (hv : ∀ t, t ∈ F → V4 t.2) (hl : ∀ t, t ∈ F → t.2.length = dd M) (h : ∀ ρ, ratO.le ratR.zero (evP ρ F)) :
    ratO.le ratR.zero (momP F) := by
  rw [momP_gs (dd M) F hv hl]
  exact ratO.mul_nonneg _ _ (L_pos _ _ _ (B4_pos M) (fun n => S4_nn n _ (fun a b c d => h (pt4 a b c d))) (L_F M F hv hl)) (wq_nn _)

end HomPos

#print axioms HomPos.L_mul
#print axioms HomPos.L_pos
#print axioms HomPos.L_mono
#print axioms HomPos.momP_gs
#print axioms HomPos.hom_pos
