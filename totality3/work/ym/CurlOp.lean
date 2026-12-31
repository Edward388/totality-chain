/-
  ym/CurlOp — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l9b): the covariant curl of the displacements of the links as a matrix, and its operator B* B.
    schur    **if |m_pi| ≤ n_pi, the rows of n have sums ≤ r and the columns sums ≤ c, then 1 − h B* B ≥ 0 for h r c ≤ 1**
    rt       the matrix of the rotation v ↦ q v q*; rt_b: its entries are between − 1 and 1 for a unit quaternion q
    cm       a row belongs to a plaquette and a component a; the plaquette is a list of (sign, q, link), and the row is Σ ± rt q a on the links of the list
    cn       the number of times a link occurs in the list; cm_b: |cm| ≤ cn
    gap      **so 1 − h B* B ≥ 0 when h r c ≤ 1, r and c the sums of the rows and of the columns of cn**, which only count links and plaquettes
  With q_1 = 1, q_2 = U_1, q_3 = U_1 U_2 U_3*, q_4 = P and the signs + + − − this is the first variation of the plaquette P = U_1 U_2 U_3* U_4* under U_l ↦ (1 + x_l) U_l.  That this is the
  variation, and the counts for the box, are not shown here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GramOp

namespace CurlOp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono TwistGap SheetSum NeuField GramOp

/-! ## the test for the rows and the columns -/

theorem hf (x : Q) (h : ratO.le ratR.zero (ratR.add x x)) : ratO.le ratR.zero x := by
  cases ratO.le_total ratR.zero x with
  | inl a => exact a
  | inr a =>
    have b := UVRec.to_sub ratR ratO _ _ a
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h b) ?_
    lib_ring

/-- |a| ≤ b -/
def Ab (a b : Q) : Prop := ratO.le ratR.zero (ratR.add b (ratR.neg a)) ∧ ratO.le ratR.zero (ratR.add b a)

theorem ab_nn (a b : Q) (h : Ab a b) : ratO.le ratR.zero b := hf b (by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h.1 h.2) ?_
  lib_ring)

theorem ab_mul (a b a' b' : Q) (h : Ab a b) (h' : Ab a' b') : Ab (ratR.mul a a') (ratR.mul b b') := by
  constructor
  · apply hf
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h.1 h'.2) (ratO.mul_nonneg _ _ h.2 h'.1)) ?_
    lib_ring
  · apply hf
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h.1 h'.1) (ratO.mul_nonneg _ _ h.2 h'.2)) ?_
    lib_ring

theorem ab_add (a b a' b' : Q) (h : Ab a b) (h' : Ab a' b') : Ab (ratR.add a a') (ratR.add b b') := by
  constructor
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h.1 h'.1) ?_
    lib_ring
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h.2 h'.2) ?_
    lib_ring

/-- one term -/
theorem two (a b t x : Q) (h : Ab a b) : ratO.le (ratR.mul (ratR.add a a) (ratR.mul t x)) (ratR.mul b (ratR.add (ratR.mul t t) (ratR.mul x x))) := by
  apply UVRec.of_sub ratR ratO
  apply hf
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h.1 (SphPos.sq0 (ratR.add t x))) (ratO.mul_nonneg _ _ h.2 (SphPos.sq0 (ratR.add t (ratR.neg x))))) ?_
  lib_ring

section
variable {A : Type} (m n : A → Q) (h : ∀ i, Ab (m i) (n i))

include h in
theorem mix (a b t : Q) (hb : Ab a b) (x : A → Q) : ∀ L : List A, ratO.le (ratR.mul (ratR.add a a) (ratR.mul t (ip L m x)))
    (ratR.mul b (ratR.add (ratR.mul (ratR.mul t t) (sm ratR n L)) (sm ratR (fun i => ratR.mul (n i) (ratR.mul (x i) (x i))) L)))
  | [] => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul (ratR.add a a) (ratR.mul t ratR.zero) = ratR.mul b (ratR.add (ratR.mul (ratR.mul t t) ratR.zero) ratR.zero)
    lib_ring)
  | i :: L => by
    have k := mix a b t hb x L
    have k2 := two _ _ t (x i) (ab_mul _ _ _ _ hb (h i))
    have k3 := ratO.add_le_add _ _ _ _ k k2
    show ratO.le (ratR.mul (ratR.add a a) (ratR.mul t (ratR.add (ratR.mul (m i) (x i)) (ip L m x)))) (ratR.mul b (ratR.add (ratR.mul (ratR.mul t t) (ratR.add (n i) (sm ratR n L)))
      (ratR.add (ratR.mul (n i) (ratR.mul (x i) (x i))) (sm ratR (fun i => ratR.mul (n i) (ratR.mul (x i) (x i))) L))))
    revert k3
    generalize ip L m x = u
    generalize sm ratR n L = s
    generalize sm ratR (fun i => ratR.mul (n i) (ratR.mul (x i) (x i))) L = q
    generalize m i = mi
    generalize n i = ni
    generalize x i = xi
    intro k3
    refine of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ k3) ?_
    lib_ring

include h in
/-- (Σ m x)² ≤ (Σ n)(Σ n x²) -/
theorem row (x : A → Q) : ∀ L : List A, ratO.le (ratR.mul (ip L m x) (ip L m x)) (ratR.mul (sm ratR n L) (sm ratR (fun i => ratR.mul (n i) (ratR.mul (x i) (x i))) L))
  | [] => R2aAbs.leq ratR ratO _ _ rfl
  | i :: L => by
    have k := row x L
    have k2 := mix m n h (m i) (n i) (x i) (h i) x L
    have q := ab_mul _ _ _ _ (h i) (h i)
    have k3 := ratO.mul_nonneg _ _ q.1 (SphPos.sq0 (x i))
    show ratO.le (ratR.mul (ratR.add (ratR.mul (m i) (x i)) (ip L m x)) (ratR.add (ratR.mul (m i) (x i)) (ip L m x)))
      (ratR.mul (ratR.add (n i) (sm ratR n L)) (ratR.add (ratR.mul (n i) (ratR.mul (x i) (x i))) (sm ratR (fun i => ratR.mul (n i) (ratR.mul (x i) (x i))) L)))
    revert k k2 k3
    generalize ip L m x = u
    generalize sm ratR n L = s
    generalize sm ratR (fun i => ratR.mul (n i) (ratR.mul (x i) (x i))) L = q
    generalize m i = mi
    generalize n i = ni
    generalize x i = xi
    intro k k2 k3
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ k) (UVRec.to_sub ratR ratO _ _ k2)) k3) ?_
    lib_ring
end

section
variable {A B : Type} (L : List A) (R : List B) (m n : B → A → Q)

/-- **the test** -/
theorem schur (r c h : Q) (hb : ∀ p i, Ab (m p i) (n p i)) (h0 : ratO.le ratR.zero h) (r0 : ratO.le ratR.zero r) (hr : ∀ p, ratO.le (sm ratR (fun i => n p i) L) r)
    (hc : ∀ i, ratO.le (sm ratR (fun p => n p i) R) c) (H : ratO.le (ratR.mul h (ratR.mul r c)) ratR.one) (x : A → Q) : ratO.le ratR.zero (ip L x (S1 (T L R m) h x)) := by
  refine top L R m (fun p i => ratR.mul r (n p i)) (ratR.mul r c) h h0 H (fun p x => ?_) (fun i => ?_) x
  · refine ratO.le_trans _ _ _ (row (m p) (n p) (hb p) x L) ?_
    have e : sm ratR (fun i => ratR.mul (ratR.mul r (n p i)) (ratR.mul (x i) (x i))) L = ratR.mul r (sm ratR (fun i => ratR.mul (n p i) (ratR.mul (x i) (x i))) L) := by
      rw [← sm_sc]
      exact sm_cg ratR _ _ (fun i => by lib_ring) L
    have z : ∀ L : List A, ratO.le ratR.zero (sm ratR (fun i => ratR.mul (n p i) (ratR.mul (x i) (x i))) L) := fun L => by
      induction L with
      | nil => exact ratO.le_refl _
      | cons i L ih => exact nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ab_nn _ _ (hb p i)) (SphPos.sq0 (x i))) ih
    rw [e]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (hr p)) (z L)) ?_
    generalize sm ratR (fun i => ratR.mul (n p i) (ratR.mul (x i) (x i))) L = q
    generalize sm ratR (n p) L = s
    lib_ring
  · rw [sm_sc]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ r0 (UVRec.to_sub ratR ratO _ _ (hc i))) ?_
    generalize sm ratR (fun p => n p i) R = s
    lib_ring
end

/-! ## rotations -/

/-- the components of a vector -/
def cp (v : V3 Q) : Nat → Q
  | 0 => v.x
  | 1 => v.y
  | _ + 2 => v.z
/-- the unit vectors -/
def ev : Nat → V3 Q
  | 0 => ⟨ratR.one, ratR.zero, ratR.zero⟩
  | 1 => ⟨ratR.zero, ratR.one, ratR.zero⟩
  | _ + 2 => ⟨ratR.zero, ratR.zero, ratR.one⟩

theorem ev_n : ∀ b, nr ratR (ev b) = ratR.one
  | 0 => by
    dsimp only [nr, dot, ev]
    lib_ring
  | 1 => by
    dsimp only [nr, dot, ev]
    lib_ring
  | _ + 2 => by
    dsimp only [nr, dot, ev]
    lib_ring

theorem cp_sq (v : V3 Q) : ∀ a, ratO.le (ratR.mul (cp v a) (cp v a)) (nr ratR v)
  | 0 => of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (SphPos.sq0 v.y) (SphPos.sq0 v.z)) (by
    dsimp only [nr, dot, cp]
    lib_ring)
  | 1 => of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (SphPos.sq0 v.x) (SphPos.sq0 v.z)) (by
    dsimp only [nr, dot, cp]
    lib_ring)
  | _ + 2 => of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (SphPos.sq0 v.x) (SphPos.sq0 v.y)) (by
    dsimp only [nr, dot, cp]
    lib_ring)

/-- a square ≤ 1 -/
theorem sq_ab (x : Q) (h : ratO.le (ratR.mul x x) ratR.one) : Ab x ratR.one := by
  have k := UVRec.to_sub ratR ratO _ _ h
  constructor
  · apply hf
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ k (SphPos.sq0 (ratR.add ratR.one (ratR.neg x)))) ?_
    lib_ring
  · apply hf
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ k (SphPos.sq0 (ratR.add ratR.one x))) ?_
    lib_ring

/-- q v q* -/
def rv (q : H4 Q) (v : V3 Q) : V3 Q := (qm ratR (qm ratR q ⟨ratR.zero, v⟩) (qc ratR q)).v

theorem rv_n (q : H4 Q) (v : V3 Q) : nr ratR (rv q v) = ratR.mul (ratR.mul (qn ratR q) (qn ratR q)) (nr ratR v) := by
  cases q with | mk q0 qv =>
  cases qv with | mk q1 q2 q3 =>
  cases v with | mk x y z =>
  dsimp only [rv, qm, qc, qn, nr, dot, cr, ad, sc, ng]
  lib_ring

/-- **the entries of the rotation** -/
def rt (q : H4 Q) (a b : Nat) : Q := cp (rv q (ev b)) a

theorem rt_b (q : H4 Q) (h : qn ratR q = ratR.one) (a b : Nat) : Ab (rt q a b) ratR.one := by
  refine sq_ab _ (ratO.le_trans _ _ _ (cp_sq _ a) (R2aAbs.leq ratR ratO _ _ ?_))
  rw [rv_n, h, ev_n]
  lib_ring

/-! ## the covariant curl -/

section
variable {Lk : Type} (dq : ∀ a b : Lk, Decidable (a = b))

/-- a number at the links equal to l' -/
def at1 (l' l : Lk) (x : Q) : Q := match dq l' l with
  | isTrue _ => x
  | isFalse _ => ratR.zero
def sg (s : Bool) (x : Q) : Q := match s with
  | true => x
  | false => ratR.neg x

/-- **the row of the plaquette k and of the component a** -/
def cm (a : Nat) (l : Lk) (b : Nat) : List (Bool × H4 Q × Lk) → Q
  | [] => ratR.zero
  | t :: k => ratR.add (at1 dq t.2.2 l (sg t.1 (rt t.2.1 a b))) (cm a l b k)
/-- the number of times the link occurs -/
def cn (l : Lk) : List (Bool × H4 Q × Lk) → Q
  | [] => ratR.zero
  | t :: k => ratR.add (at1 dq t.2.2 l ratR.one) (cn l k)

theorem at_b (l' l : Lk) (x : Q) (h : Ab x ratR.one) : Ab (at1 dq l' l x) (at1 dq l' l ratR.one) := by
  unfold at1
  cases dq l' l with
  | isTrue _ => exact h
  | isFalse _ => exact ⟨R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero)
      lib_ring), R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.add ratR.zero ratR.zero
      lib_ring)⟩

theorem sg_b (s : Bool) (x y : Q) (h : Ab x y) : Ab (sg s x) y := by
  cases s with
  | true => exact h
  | false => exact ⟨of_cert ratR ratO _ _ _ h.2 (by
      show ratR.add (ratR.add y (ratR.neg (ratR.neg x))) (ratR.neg ratR.zero) = ratR.add y x
      lib_ring), of_cert ratR ratO _ _ _ h.1 (by
      show ratR.add (ratR.add y (ratR.neg x)) (ratR.neg ratR.zero) = ratR.add y (ratR.neg x)
      lib_ring)⟩

theorem cm_b (a : Nat) (l : Lk) (b : Nat) : ∀ k : List (Bool × H4 Q × Lk), (∀ t, t ∈ k → qn ratR t.2.1 = ratR.one) → Ab (cm dq a l b k) (cn dq l k)
  | [], _ => ⟨R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero)
      lib_ring), R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.add ratR.zero ratR.zero
      lib_ring)⟩
  | t :: k, h => ab_add _ _ _ _ (at_b dq _ _ _ (sg_b _ _ _ (rt_b _ (h t (List.Mem.head _)) a b))) (cm_b a l b k (fun s hs => h s (List.Mem.tail _ hs)))

/-- **the operator of the covariant curl** -/
def TC {P : Type} (ks : P → List (Bool × H4 Q × Lk)) (L : List (Lk × Nat)) (R : List (P × Nat)) : (Lk × Nat → Q) → Lk × Nat → Q :=
  T L R (fun p i => cm dq p.2 i.1 i.2 (ks p.1))

theorem opC {P : Type} (ks : P → List (Bool × H4 Q × Lk)) (L : List (Lk × Nat)) (R : List (P × Nat)) : Op L (TC dq ks L R) := op L R _

/-- **1 − h B* B ≥ 0** -/
theorem gap {P : Type} (ks : P → List (Bool × H4 Q × Lk)) (hq : ∀ p t, t ∈ ks p → qn ratR t.2.1 = ratR.one) (L : List (Lk × Nat)) (R : List (P × Nat)) (r c h : Q)
    (h0 : ratO.le ratR.zero h) (r0 : ratO.le ratR.zero r) (hr : ∀ p, ratO.le (sm ratR (fun i : Lk × Nat => cn dq i.1 (ks p)) L) r)
    (hc : ∀ l, ratO.le (sm ratR (fun p : P × Nat => cn dq l (ks p.1)) R) c) (H : ratO.le (ratR.mul h (ratR.mul r c)) ratR.one) (x : Lk × Nat → Q) :
    ratO.le ratR.zero (ip L x (S1 (TC dq ks L R) h x)) :=
  schur L R _ (fun p i => cn dq i.1 (ks p.1)) r c h (fun p i => cm_b dq p.2 i.1 i.2 (ks p.1) (hq p.1)) h0 r0 (fun p => hr p.1) (fun i => hc i.1) H x
end

end CurlOp
#print axioms CurlOp.hf
#print axioms CurlOp.ab_nn
#print axioms CurlOp.ab_mul
#print axioms CurlOp.ab_add
#print axioms CurlOp.two
#print axioms CurlOp.mix
#print axioms CurlOp.row
#print axioms CurlOp.schur
#print axioms CurlOp.ev_n
#print axioms CurlOp.cp_sq
#print axioms CurlOp.sq_ab
#print axioms CurlOp.rv_n
#print axioms CurlOp.rt_b
#print axioms CurlOp.at_b
#print axioms CurlOp.sg_b
#print axioms CurlOp.cm_b
#print axioms CurlOp.opC
#print axioms CurlOp.gap
