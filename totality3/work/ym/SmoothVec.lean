/-
  ym/SmoothVec — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14w1): the decay of the curvature under the covariant smoothing of ym/SmoothCov.
    adj     Σ_l (B* w)(l) · y(l) = Σ_p w(p) · (B y)(p), when every link of a plaquette occurs once in the list of the links
    top     Σ_p |B y (p)|² ≤ r c Σ_l |y(l)|², r the number of links of a plaquette and c the number of plaquettes at a link
    decay   **(2n + 1) h Σ_p |B Sⁿ A (p)|² ≤ Σ_l |A(l)|² for every configuration, when h r c ≤ 1**
  With ym/SmoothCov both sides are gauge covariant for a field A which moves with the frames.  The constants do not depend on the size of the box or on the configuration.
  The right side is the field, not its curvature.  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SmoothCov
import ym.SmoothDec

namespace SmoothVec

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap SheetSum UVRec GaussSum CellLoss CurlVar
open CurlOp (Ab at1 rv)
open CovShift (rv_dl C3 vc pk pk_ad pk_sc)
open SmoothCov (v0 sv vs av Bv Av Sv)
open NeuField (ip Op S1)
open SU2Char (cN)

/-! ## sums -/

section
variable {A : Type}
theorem s_ad (f g : A → Q) : ∀ l : List A, sm ratR (fun a => ratR.add (f a) (g a)) l = ratR.add (sm ratR f l) (sm ratR g l)
  | [] => (ratR.zero_add _).symm
  | a :: l => by
    show ratR.add (ratR.add (f a) (g a)) (sm ratR (fun a => ratR.add (f a) (g a)) l) = ratR.add (ratR.add (f a) (sm ratR f l)) (ratR.add (g a) (sm ratR g l))
    rw [s_ad f g l]
    lib_ring
theorem s_sc (c : Q) (f : A → Q) : ∀ l : List A, sm ratR (fun a => ratR.mul c (f a)) l = ratR.mul c (sm ratR f l)
  | [] => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring
  | a :: l => by
    show ratR.add (ratR.mul c (f a)) (sm ratR (fun a => ratR.mul c (f a)) l) = ratR.mul c (ratR.add (f a) (sm ratR f l))
    rw [s_sc c f l]
    lib_ring
theorem s_cg (f g : A → Q) : ∀ l : List A, (∀ a, a ∈ l → f a = g a) → sm ratR f l = sm ratR g l
  | [], _ => rfl
  | a :: l, h => by
    show ratR.add (f a) (sm ratR f l) = ratR.add (g a) (sm ratR g l)
    rw [h a (List.Mem.head _), s_cg f g l (fun b hb => h b (List.Mem.tail _ hb))]
theorem s_le (f g : A → Q) : ∀ l : List A, (∀ a, a ∈ l → ratO.le (f a) (g a)) → ratO.le (sm ratR f l) (sm ratR g l)
  | [], _ => ratO.le_refl _
  | a :: l, h => ratO.add_le_add _ _ _ _ (h a (List.Mem.head _)) (s_le f g l (fun b hb => h b (List.Mem.tail _ hb)))
theorem s_nn (f : A → Q) (h : ∀ a, ratO.le ratR.zero (f a)) : ∀ l : List A, ratO.le ratR.zero (sm ratR f l)
  | [] => ratO.le_refl _
  | a :: l => nn_add ratR ratO _ _ (h a) (s_nn f h l)
end

theorem dot_ad (u v w : V3 Q) : dot ratR (ad ratR u v) w = ratR.add (dot ratR u w) (dot ratR v w) := by
  cases u with | mk a b c =>
  cases v with | mk a' b' c' =>
  cases w with | mk x y z =>
  dsimp only [dot, ad]
  lib_ring
theorem dot_0 (w : V3 Q) : dot ratR v0 w = ratR.zero := by
  cases w with | mk x y z =>
  dsimp only [dot, v0]
  lib_ring
theorem dot_sy (u w : V3 Q) : dot ratR u w = dot ratR w u := by
  cases u with | mk a b c =>
  cases w with | mk x y z =>
  dsimp only [dot]
  lib_ring
theorem dot_sv (s : Bool) (u w : V3 Q) : dot ratR (sv s u) w = dot ratR u (sv s w) := by
  cases s with
  | true => rfl
  | false =>
    cases u with | mk a b c =>
    cases w with | mk x y z =>
    show dot ratR (ng ratR _) _ = dot ratR _ (ng ratR _)
    dsimp only [dot, ng]
    lib_ring
theorem nr_nn (u : V3 Q) : ratO.le ratR.zero (nr ratR u) := by
  cases u with | mk a b c =>
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (SphPos.sq0 a) (SphPos.sq0 b)) (SphPos.sq0 c)) ?_
  dsimp only [nr, dot]
  lib_ring
theorem nr_sv (s : Bool) (u : V3 Q) : nr ratR (sv s u) = nr ratR u := by
  cases s with
  | true => rfl
  | false =>
    cases u with | mk a b c =>
    show nr ratR (ng ratR _) = _
    dsimp only [nr, dot, ng]
    lib_ring

theorem dot_vs {A : Type} (f : A → V3 Q) (w : V3 Q) : ∀ l : List A, dot ratR (vs f l) w = sm ratR (fun a => dot ratR (f a) w) l
  | [] => dot_0 w
  | a :: l => by
    show dot ratR (ad ratR (f a) (vs f l)) w = ratR.add (dot ratR (f a) w) (sm ratR (fun a => dot ratR (f a) w) l)
    rw [dot_ad, dot_vs f w l]

theorem pk_vs {A : Type} (f : A → V3 Q) (k : C3) : ∀ l : List A, pk (vs f l) k = sm ratR (fun a => pk (f a) k) l
  | [] => by
    cases k with
    | a => rfl
    | b => rfl
    | c => rfl
  | a :: l => by
    show pk (ad ratR (f a) (vs f l)) k = ratR.add (pk (f a) k) (sm ratR (fun a => pk (f a) k) l)
    rw [pk_ad, pk_vs f k l]

theorem nr_pk (u : V3 Q) : nr ratR u = ratR.add (ratR.add (ratR.mul (pk u C3.a) (pk u C3.a)) (ratR.mul (pk u C3.b) (pk u C3.b))) (ratR.mul (pk u C3.c) (pk u C3.c)) := by
  cases u with | mk a b c =>
  rfl

/-- the square of a sum of numbers -/
theorem cs1 {A : Type} (x : A → Q) (l : List A) : ratO.le (ratR.mul (sm ratR x l) (sm ratR x l)) (ratR.mul (cN ratR l.length) (sm ratR (fun a => ratR.mul (x a) (x a)) l)) := by
  have o : Ab ratR.one ratR.one := ⟨R2aAbs.leq ratR ratO _ _ (by lib_ring), nn_add ratR ratO _ _ LimLe.one_pos.1 LimLe.one_pos.1⟩
  have r := CurlOp.row (fun _ : A => ratR.one) (fun _ => ratR.one) (fun _ => o) x l
  have e1 : ip l (fun _ => ratR.one) x = sm ratR x l := s_cg _ _ l (fun a _ => ratR.one_mul _)
  have e2 : ∀ l : List A, sm ratR (fun _ => ratR.one) l = cN ratR l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (ratR.add ratR.one) ih
  have e3 : sm ratR (fun a => ratR.mul ratR.one (ratR.mul (x a) (x a))) l = sm ratR (fun a => ratR.mul (x a) (x a)) l := s_cg _ _ l (fun a _ => ratR.one_mul _)
  rw [e1, e2, e3] at r
  exact r

/-- the length of a sum of vectors -/
theorem cs3 {A : Type} (f : A → V3 Q) (l : List A) : ratO.le (nr ratR (vs f l)) (ratR.mul (cN ratR l.length) (sm ratR (fun a => nr ratR (f a)) l)) := by
  have h := ratO.add_le_add _ _ _ _ (ratO.add_le_add _ _ _ _ (cs1 (fun a => pk (f a) C3.a) l) (cs1 (fun a => pk (f a) C3.b) l)) (cs1 (fun a => pk (f a) C3.c) l)
  rw [nr_pk, pk_vs, pk_vs, pk_vs]
  refine ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ ?_)
  rw [s_cg (fun a => nr ratR (f a)) _ l (fun a _ => nr_pk (f a)), s_ad, s_ad]
  generalize cN ratR l.length = n
  lib_ring

/-! ## the lattice -/

section
variable {Lk P : Type} (dq : ∀ a b : Lk, Decidable (a = b)) (ks : P → List (Bool × H4 Q × Lk)) (R : List P) (LL : List Lk) (h : Q)
  (hq : ∀ p t, t ∈ ks p → qn ratR t.2.1 = ratR.one)
  (hc : ∀ p t, t ∈ ks p → ∀ f : Lk → Q, sm ratR (fun l => at1 dq t.2.2 l (f l)) LL = f t.2.2)

theorem av_dot (l' l : Lk) (v z : V3 Q) : dot ratR (av dq l' l v) z = at1 dq l' l (dot ratR v z) := by
  unfold av at1
  cases dq l' l with
  | isTrue _ => rfl
  | isFalse _ => exact dot_0 z

include hc in
/-- **the adjoint** -/
theorem adj (w : P → V3 Q) (y : Lk → V3 Q) : sm ratR (fun l => dot ratR (Av dq ks R w l) (y l)) LL = sm ratR (fun p => dot ratR (w p) (Bv ks y p)) R := by
  have e1 : ∀ l, dot ratR (Av dq ks R w l) (y l) = sm ratR (fun p => sm ratR (fun t : Bool × H4 Q × Lk => at1 dq t.2.2 l (dot ratR (sv t.1 (rv (qc ratR t.2.1) (w p))) (y l))) (ks p)) R := fun l => by
    unfold Av
    rw [dot_vs]
    refine s_cg _ _ R (fun p _ => ?_)
    rw [dot_vs]
    exact s_cg _ _ _ (fun t _ => av_dot dq _ _ _ _)
  rw [s_cg _ _ LL (fun l _ => e1 l), GramOp.sm_sw R _ LL]
  refine s_cg _ _ R (fun p _ => ?_)
  rw [GramOp.sm_sw (ks p) _ LL, dot_sy, Bv, dot_vs]
  refine s_cg _ _ _ (fun t ht => ?_)
  rw [hc p t ht (fun l => dot ratR (sv t.1 (rv (qc ratR t.2.1) (w p))) (y l)), dot_sv, rv_dl, TwoBg.qcc, dot_sy, SmoothCov.rv_sv]

include hq hc in
/-- **the largest value** -/
theorem top (r c : Q) (r0 : ratO.le ratR.zero r) (hr : ∀ p, ratO.le (cN ratR (ks p).length) r)
    (hn : ∀ l, ratO.le (sm ratR (fun p => sm ratR (fun t : Bool × H4 Q × Lk => at1 dq t.2.2 l ratR.one) (ks p)) R) c) (y : Lk → V3 Q) :
    ratO.le (sm ratR (fun p => nr ratR (Bv ks y p)) R) (ratR.mul (ratR.mul r c) (sm ratR (fun l => nr ratR (y l)) LL)) := by
  have a1 : ∀ p, ratO.le (nr ratR (Bv ks y p)) (ratR.mul r (sm ratR (fun t : Bool × H4 Q × Lk => nr ratR (y t.2.2)) (ks p))) := fun p => by
    refine ratO.le_trans _ _ _ (cs3 _ (ks p)) ?_
    rw [s_cg (fun t : Bool × H4 Q × Lk => nr ratR (sv t.1 (rv t.2.1 (y t.2.2)))) (fun t => nr ratR (y t.2.2)) (ks p) (fun t ht => by
      rw [nr_sv, CurlOp.rv_n, hq p t ht]
      generalize nr ratR (y t.2.2) = x
      lib_ring)]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (s_nn (fun t : Bool × H4 Q × Lk => nr ratR (y t.2.2)) (fun _ => nr_nn _) (ks p)) (UVRec.to_sub ratR ratO _ _ (hr p))) ?_
    generalize sm ratR (fun t : Bool × H4 Q × Lk => nr ratR (y t.2.2)) (ks p) = x
    generalize cN ratR (ks p).length = z
    lib_ring
  refine ratO.le_trans _ _ _ (s_le _ _ R (fun p _ => a1 p)) ?_
  rw [s_sc]
  have a2 : sm ratR (fun p => sm ratR (fun t : Bool × H4 Q × Lk => nr ratR (y t.2.2)) (ks p)) R =
      sm ratR (fun l => ratR.mul (nr ratR (y l)) (sm ratR (fun p => sm ratR (fun t : Bool × H4 Q × Lk => at1 dq t.2.2 l ratR.one) (ks p)) R)) LL := by
    have b1 : ∀ l, ratR.mul (nr ratR (y l)) (sm ratR (fun p => sm ratR (fun t : Bool × H4 Q × Lk => at1 dq t.2.2 l ratR.one) (ks p)) R) =
        sm ratR (fun p => sm ratR (fun t : Bool × H4 Q × Lk => at1 dq t.2.2 l (nr ratR (y l))) (ks p)) R := fun l => by
      rw [← s_sc]
      refine s_cg _ _ R (fun p _ => ?_)
      rw [← s_sc]
      refine s_cg _ _ _ (fun t _ => ?_)
      unfold at1
      cases dq t.2.2 l with
      | isTrue _ => exact (ratR.mul_comm _ _).trans (ratR.one_mul _)
      | isFalse _ =>
        show ratR.mul (nr ratR (y l)) ratR.zero = ratR.zero
        generalize nr ratR (y l) = x
        lib_ring
    rw [s_cg _ _ LL (fun l _ => b1 l), GramOp.sm_sw R _ LL]
    refine s_cg _ _ R (fun p _ => ?_)
    rw [GramOp.sm_sw (ks p) _ LL]
    exact s_cg _ _ _ (fun t ht => (hc p t ht (fun l => nr ratR (y l))).symm)
  rw [a2]
  have a3 := s_le (fun l => ratR.mul (nr ratR (y l)) (sm ratR (fun p => sm ratR (fun t : Bool × H4 Q × Lk => at1 dq t.2.2 l ratR.one) (ks p)) R)) (fun l => ratR.mul c (nr ratR (y l))) LL (fun l _ => by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (nr_nn (y l)) (UVRec.to_sub ratR ratO _ _ (hn l))) ?_
    generalize sm ratR (fun p => sm ratR (fun t : Bool × H4 Q × Lk => at1 dq t.2.2 l ratR.one) (ks p)) R = x
    generalize nr ratR (y l) = z
    lib_ring)
  rw [s_sc] at a3
  refine ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ r0 a3) (R2aAbs.leq ratR ratO _ _ ?_)
  exact (ratR.mul_assoc _ _ _).symm

/-! ## the components -/

/-- the list of the components -/
def lc : List Lk → List (Lk × C3)
  | [] => []
  | l :: LL => (l, C3.a) :: (l, C3.b) :: (l, C3.c) :: lc LL

theorem ip_lc (x y : Lk × C3 → Q) : ∀ LL : List Lk, ip (lc LL) x y = sm ratR (fun l => dot ratR (vc x l) (vc y l)) LL
  | [] => rfl
  | l :: LL => by
    have i := ip_lc x y LL
    show ratR.add (ratR.mul (x (l, C3.a)) (y (l, C3.a))) (ratR.add (ratR.mul (x (l, C3.b)) (y (l, C3.b))) (ratR.add (ratR.mul (x (l, C3.c)) (y (l, C3.c))) (ip (lc LL) x y))) =
      ratR.add (dot ratR (vc x l) (vc y l)) (sm ratR (fun l => dot ratR (vc x l) (vc y l)) LL)
    rw [i]
    dsimp only [dot, vc]
    lib_ring

/-- the operator B* B on the components -/
def TT (x : Lk × C3 → Q) (i : Lk × C3) : Q := pk (Av dq ks R (Bv ks (vc x)) i.1) i.2

theorem vc_pk (F : Lk → V3 Q) (l : Lk) : vc (fun i : Lk × C3 => pk (F i.1) i.2) l = F l := by
  show V3.mk (F l).x (F l).y (F l).z = F l
  cases F l with | mk a b c => rfl

theorem vs_cg {A : Type} (f g : A → V3 Q) (e : ∀ a, f a = g a) : ∀ l : List A, vs f l = vs g l
  | [] => rfl
  | a :: l => by
    show ad ratR (f a) (vs f l) = ad ratR (g a) (vs g l)
    rw [e a, vs_cg f g e l]

theorem ng_ad (s : Bool) (u v : V3 Q) : sv s (ad ratR u v) = ad ratR (sv s u) (sv s v) := by
  cases s with
  | true => rfl
  | false =>
    cases u with | mk a b c =>
    cases v with | mk a' b' c' =>
    show ng ratR (ad ratR _ _) = ad ratR (ng ratR _) (ng ratR _)
    apply v3_ext <;>
    · dsimp only [ng, ad]
      lib_ring
theorem ng_sc (s : Bool) (t : Q) (u : V3 Q) : sv s (sc ratR t u) = sc ratR t (sv s u) := by
  cases s with
  | true => rfl
  | false =>
    cases u with | mk a b c =>
    show ng ratR (sc ratR _ _) = sc ratR _ (ng ratR _)
    apply v3_ext <;>
    · dsimp only [ng, sc]
      lib_ring

theorem vs_ad {A : Type} (f g : A → V3 Q) : ∀ l : List A, vs (fun a => ad ratR (f a) (g a)) l = ad ratR (vs f l) (vs g l)
  | [] => by
    show v0 = ad ratR v0 v0
    apply v3_ext <;>
    · dsimp only [ad, v0]
      lib_ring
  | a :: l => by
    show ad ratR (ad ratR (f a) (g a)) (vs (fun a => ad ratR (f a) (g a)) l) = ad ratR (ad ratR (f a) (vs f l)) (ad ratR (g a) (vs g l))
    rw [vs_ad f g l]
    apply v3_ext <;>
    · dsimp only [ad]
      lib_ring
theorem vs_sc {A : Type} (t : Q) (f : A → V3 Q) : ∀ l : List A, vs (fun a => sc ratR t (f a)) l = sc ratR t (vs f l)
  | [] => by
    show v0 = sc ratR t v0
    apply v3_ext <;>
    · dsimp only [sc, v0]
      lib_ring
  | a :: l => by
    show ad ratR (sc ratR t (f a)) (vs (fun a => sc ratR t (f a)) l) = sc ratR t (ad ratR (f a) (vs f l))
    rw [vs_sc t f l]
    apply v3_ext <;>
    · dsimp only [ad, sc]
      lib_ring

theorem av_ad (l' l : Lk) (u v : V3 Q) : av dq l' l (ad ratR u v) = ad ratR (av dq l' l u) (av dq l' l v) := by
  unfold av
  cases dq l' l with
  | isTrue _ => rfl
  | isFalse _ =>
    show v0 = ad ratR v0 v0
    apply v3_ext <;>
    · dsimp only [ad, v0]
      lib_ring
theorem av_sc (l' l : Lk) (t : Q) (u : V3 Q) : av dq l' l (sc ratR t u) = sc ratR t (av dq l' l u) := by
  unfold av
  cases dq l' l with
  | isTrue _ => rfl
  | isFalse _ =>
    show v0 = sc ratR t v0
    apply v3_ext <;>
    · dsimp only [sc, v0]
      lib_ring

theorem b_cg (A A' : Lk → V3 Q) (e : ∀ l, A l = A' l) (p : P) : Bv ks A p = Bv ks A' p := vs_cg _ _ (fun t => by rw [e]) _
theorem b_ad (A A' : Lk → V3 Q) (p : P) : Bv ks (fun l => ad ratR (A l) (A' l)) p = ad ratR (Bv ks A p) (Bv ks A' p) :=
  (vs_cg _ _ (fun t => by rw [rv_ad, ng_ad]) _).trans (vs_ad _ _ _)
theorem b_sc (t : Q) (A : Lk → V3 Q) (p : P) : Bv ks (fun l => sc ratR t (A l)) p = sc ratR t (Bv ks A p) :=
  (vs_cg _ _ (fun a => by rw [CovShift.rv_sc, ng_sc]) _).trans (vs_sc _ _ _)
theorem a_cg (w w' : P → V3 Q) (e : ∀ p, w p = w' p) (l : Lk) : Av dq ks R w l = Av dq ks R w' l := vs_cg _ _ (fun p => vs_cg _ _ (fun t => by rw [e]) _) _
theorem a_ad (w w' : P → V3 Q) (l : Lk) : Av dq ks R (fun p => ad ratR (w p) (w' p)) l = ad ratR (Av dq ks R w l) (Av dq ks R w' l) :=
  (vs_cg _ _ (fun p => (vs_cg _ _ (fun t => by rw [rv_ad, ng_ad, av_ad]) _).trans (vs_ad _ _ _)) _).trans (vs_ad _ _ _)
theorem a_sc (t : Q) (w : P → V3 Q) (l : Lk) : Av dq ks R (fun p => sc ratR t (w p)) l = sc ratR t (Av dq ks R w l) :=
  (vs_cg _ _ (fun p => (vs_cg _ _ (fun a => by rw [CovShift.rv_sc, ng_sc, av_sc]) _).trans (vs_sc _ _ _)) _).trans (vs_sc _ _ _)

include hc in
/-- the quadratic form -/
theorem tt_ip (x y : Lk × C3 → Q) : ip (lc LL) (TT dq ks R x) y = sm ratR (fun p => dot ratR (Bv ks (vc x) p) (Bv ks (vc y) p)) R := by
  rw [ip_lc, ← adj dq ks R LL hc (Bv ks (vc x)) (vc y)]
  refine s_cg _ _ LL (fun l _ => ?_)
  rw [show vc (TT dq ks R x) l = Av dq ks R (Bv ks (vc x)) l from vc_pk (fun l => Av dq ks R (Bv ks (vc x)) l) l]

include hc in
theorem opT : Op (lc LL) (TT dq ks R) where
  cg := fun x y e i => congrArg (fun v => pk v i.2) (a_cg dq ks R _ _ (fun p => b_cg ks _ _ (fun l => CovShift.vc_ex x y e l) p) i.1)
  ad := fun x y i => by
    show pk (Av dq ks R (Bv ks (vc (fun j => ratR.add (x j) (y j)))) i.1) i.2 = ratR.add (pk (Av dq ks R (Bv ks (vc x)) i.1) i.2) (pk (Av dq ks R (Bv ks (vc y)) i.1) i.2)
    rw [← pk_ad, ← a_ad]
    exact congrArg (fun v => pk v i.2) (a_cg dq ks R _ _ (fun p => b_ad ks (vc x) (vc y) p) i.1)
  sc := fun c x i => by
    show pk (Av dq ks R (Bv ks (vc (fun j => ratR.mul c (x j)))) i.1) i.2 = ratR.mul c (pk (Av dq ks R (Bv ks (vc x)) i.1) i.2)
    rw [← pk_sc, ← a_sc]
    exact congrArg (fun v => pk v i.2) (a_cg dq ks R _ _ (fun p => b_sc ks c (vc x) p) i.1)
  sa := fun x y => by
    rw [tt_ip dq ks R LL hc, NeuField.ip_sy, tt_ip dq ks R LL hc]
    exact s_cg _ _ R (fun p _ => dot_sy _ _)

/-- the steps on the components -/
theorem pw_c (A : Lk → V3 Q) : ∀ n i, NeuField.pw (TT dq ks R) h (fun i : Lk × C3 => pk (A i.1) i.2) n i = pk (SmoothCov.pw dq ks R h A n i.1) i.2
  | 0, _ => rfl
  | n + 1, i => by
    show ratR.add (NeuField.pw (TT dq ks R) h _ n i) (ratR.mul (ratR.neg h) (TT dq ks R (NeuField.pw (TT dq ks R) h _ n) i)) = pk (ad ratR (SmoothCov.pw dq ks R h A n i.1) (sc ratR (ratR.neg h) (Av dq ks R (Bv ks (SmoothCov.pw dq ks R h A n)) i.1))) i.2
    rw [pk_ad, pk_sc, pw_c A n i]
    refine congrArg (fun v => ratR.add _ (ratR.mul (ratR.neg h) v)) ?_
    refine congrArg (fun v => pk v i.2) (a_cg dq ks R _ _ (fun p => b_cg ks _ _ (fun l => ?_) p) i.1)
    exact (CovShift.vc_ex _ _ (pw_c A n) l).trans (vc_pk (SmoothCov.pw dq ks R h A n) l)

include hq hc in
/-- **the decay of the curvature** -/
theorem decay (r c : Q) (h0 : ratO.le ratR.zero h) (r0 : ratO.le ratR.zero r) (hr : ∀ p, ratO.le (cN ratR (ks p).length) r)
    (hn : ∀ l, ratO.le (sm ratR (fun p => sm ratR (fun t : Bool × H4 Q × Lk => at1 dq t.2.2 l ratR.one) (ks p)) R) c) (H1 : ratO.le (ratR.mul h (ratR.mul r c)) ratR.one)
    (A : Lk → V3 Q) (n : Nat) :
    ratO.le (ratR.mul (cN ratR (n + n + 1)) (ratR.mul h (sm ratR (fun p => nr ratR (Bv ks (SmoothCov.pw dq ks R h A n) p)) R))) (sm ratR (fun l => nr ratR (A l)) LL) := by
  have H := opT dq ks R LL hc
  have PP : ∀ x, ratO.le ratR.zero (ip (lc LL) x (S1 (TT dq ks R) h x)) := fun x => by
    have t := top dq ks R LL hq hc r c r0 hr hn (vc x)
    have e : ip (lc LL) x (S1 (TT dq ks R) h x) = ratR.add (ip (lc LL) x x) (ratR.mul (ratR.neg h) (ip (lc LL) x (TT dq ks R x))) := by
      show ip (lc LL) x (fun i => ratR.add (x i) (ratR.mul (ratR.neg h) (TT dq ks R x i))) = _
      rw [NeuField.ip_ad, NeuField.ip_c]
    rw [e, NeuField.ip_sy (lc LL) x (TT dq ks R x), tt_ip dq ks R LL hc, ip_lc]
    have n0 := s_nn (fun l => nr ratR (vc x l)) (fun _ => nr_nn _) LL
    refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h0 (UVRec.to_sub ratR ratO _ _ t)) (ratO.mul_nonneg _ _ n0 (UVRec.to_sub ratR ratO _ _ H1))) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.add (sm ratR (fun l => nr ratR (vc x l)) LL) (ratR.mul (ratR.neg h) (sm ratR (fun p => nr ratR (Bv ks (vc x) p)) R))
    generalize sm ratR (fun l => nr ratR (vc x l)) LL = u
    generalize sm ratR (fun p => nr ratR (Bv ks (vc x) p)) R = v
    lib_ring
  have mv : ∀ (j : Nat) (x y : Lk × C3 → Q), ip (lc LL) (NeuField.pw (TT dq ks R) h x j) y = ip (lc LL) x (NeuField.pw (TT dq ks R) h y j) := fun j => by
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih =>
      intro x y
      show ip (lc LL) (S1 (TT dq ks R) h (NeuField.pw (TT dq ks R) h x j)) y = ip (lc LL) x (S1 (TT dq ks R) h (NeuField.pw (TT dq ks R) h y j))
      rw [NeuField.s1_sa (lc LL) _ H h, ih]
      exact NeuField.ip_cg (lc LL) _ _ _ _ (fun _ => rfl) (SmoothDec.comm (lc LL) _ H h y j)
  have ap : ∀ (x : Lk × C3 → Q) j i, NeuField.pw (TT dq ks R) h (NeuField.pw (TT dq ks R) h x n) j i = NeuField.pw (TT dq ks R) h x (n + j) i := fun x j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun i => SmoothDec.s1_cg (lc LL) _ H h _ _ ih i
  have k := SmoothDec.one (lc LL) (TT dq ks R) H h h0 PP (fun i : Lk × C3 => pk (A i.1) i.2) (n + n)
  have e1 : ip (lc LL) (fun i : Lk × C3 => pk (A i.1) i.2) (NeuField.pw (TT dq ks R) h (TT dq ks R (fun i : Lk × C3 => pk (A i.1) i.2)) (n + n)) =
      sm ratR (fun p => nr ratR (Bv ks (SmoothCov.pw dq ks R h A n) p)) R := by
    rw [← NeuField.ip_cg (lc LL) _ _ _ _ (fun _ => rfl) (ap (TT dq ks R (fun i : Lk × C3 => pk (A i.1) i.2)) n), ← mv,
      NeuField.ip_cg (lc LL) _ _ _ _ (fun _ => rfl) (NeuField.pw_T (lc LL) _ H h (fun i : Lk × C3 => pk (A i.1) i.2) n), ← H.sa, tt_ip dq ks R LL hc]
    refine s_cg _ _ R (fun p _ => ?_)
    rw [b_cg ks _ (SmoothCov.pw dq ks R h A n) (fun l => (CovShift.vc_ex _ _ (pw_c dq ks R h A n) l).trans (vc_pk (SmoothCov.pw dq ks R h A n) l)) p]
    rfl
  have e2 : ip (lc LL) (fun i : Lk × C3 => pk (A i.1) i.2) (fun i : Lk × C3 => pk (A i.1) i.2) = sm ratR (fun l => nr ratR (A l)) LL := by
    rw [ip_lc]
    refine s_cg _ _ LL (fun l _ => ?_)
    rw [vc_pk]
    rfl
  rw [e1, e2] at k
  exact k
end

end SmoothVec
#print axioms SmoothVec.s_ad
#print axioms SmoothVec.s_sc
#print axioms SmoothVec.s_cg
#print axioms SmoothVec.s_le
#print axioms SmoothVec.s_nn
#print axioms SmoothVec.dot_ad
#print axioms SmoothVec.dot_0
#print axioms SmoothVec.dot_sy
#print axioms SmoothVec.dot_sv
#print axioms SmoothVec.nr_nn
#print axioms SmoothVec.nr_sv
#print axioms SmoothVec.dot_vs
#print axioms SmoothVec.pk_vs
#print axioms SmoothVec.nr_pk
#print axioms SmoothVec.cs1
#print axioms SmoothVec.cs3
#print axioms SmoothVec.av_dot
#print axioms SmoothVec.adj
#print axioms SmoothVec.top
#print axioms SmoothVec.ip_lc
#print axioms SmoothVec.vc_pk
#print axioms SmoothVec.vs_cg
#print axioms SmoothVec.ng_ad
#print axioms SmoothVec.ng_sc
#print axioms SmoothVec.vs_ad
#print axioms SmoothVec.vs_sc
#print axioms SmoothVec.av_ad
#print axioms SmoothVec.av_sc
#print axioms SmoothVec.b_cg
#print axioms SmoothVec.b_ad
#print axioms SmoothVec.b_sc
#print axioms SmoothVec.a_cg
#print axioms SmoothVec.a_ad
#print axioms SmoothVec.a_sc
#print axioms SmoothVec.tt_ip
#print axioms SmoothVec.opT
#print axioms SmoothVec.pw_c
#print axioms SmoothVec.decay
