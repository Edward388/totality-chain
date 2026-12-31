/-
  ym/RingForm — T45, CL1-b3 (Band0, region of BandP, step 47m-15v): the form of a twisted ring of length 2^j is diagonal up to any error, over the rational numbers.
  The places of the ring are those of ym/HalfOb, with the first place p0 and the last place p1; op is the form of the open chain, and
  En w f = op f + |w f(p0) − f(p1)|² is the form of the ring with the twist w.
    halfE    **2 En z² f = En z g⁺ + En (− z) g⁻** for the two halves of ym/HalfOb, without error
    nudgE    the twist replaced by a near one: at most 32 δ |f|² more
    diag     for a tree whose twists fit up to δ: 2^j En f and Σ_k m_k (T f)_k² differ, on both sides, by at most **32 j δ 2^j |f|²**, m = |w − 1|² at the ends
  Trees with every δ > 0 (square roots of points of the circle up to δ) and the masses against 2 − 2 cos are not treated here.  Rational numbers.
  Lean 4 core only, no axioms.
-/
import ym.HalfOb

namespace RingForm

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open OrthSys HalfOb TwCirc
open TwNudge (two six eit lk par)

def p0 : (j : Nat) → Pt j
  | 0 => ()
  | j + 1 => Sum.inl (p0 j)

def p1 : (j : Nat) → Pt j
  | 0 => ()
  | j + 1 => Sum.inr (p1 j)

/-- the open chain -/
def op : (j : Nat) → (Pt j → Q) → (Pt j → Q) → Q
  | 0, _, _ => ratR.zero
  | j + 1, a, b => ratR.add (ratR.add (op j (fun x => a (Sum.inl x)) (fun x => b (Sum.inl x))) (op j (fun x => a (Sum.inr x)) (fun x => b (Sum.inr x))))
      (n2 (ratR.add (a (Sum.inr (p0 j))) (ratR.neg (a (Sum.inl (p1 j))))) (ratR.add (b (Sum.inr (p0 j))) (ratR.neg (b (Sum.inl (p1 j))))))

/-- the link which closes the ring -/
def cl (c s x y u v : Q) : Q := n2 (ratR.add (ratR.add (ratR.mul c x) (ratR.neg (ratR.mul s y))) (ratR.neg u)) (ratR.add (ratR.add (ratR.mul c y) (ratR.mul s x)) (ratR.neg v))

def En (j : Nat) (c s : Q) (f : Sum (Pt j) (Pt j) → Q) : Q :=
  ratR.add (op j (fun x => f (Sum.inl x)) (fun x => f (Sum.inr x))) (cl c s (f (Sum.inl (p0 j))) (f (Sum.inr (p0 j))) (f (Sum.inl (p1 j))) (f (Sum.inr (p1 j))))

/-- the parallelogram of the open chain -/
theorem op_par (c s : Q) (h : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one) : ∀ (j : Nat) (a b a' b' : Pt j → Q),
    ratR.add (op j (fun x => ratR.add (a x) (ratR.mul ratR.one (ratR.add (ratR.mul c (a' x)) (ratR.mul s (b' x))))) (fun x => ratR.add (b x) (ratR.mul ratR.one (ratR.add (ratR.mul c (b' x)) (ratR.neg (ratR.mul s (a' x)))))))
      (op j (fun x => ratR.add (a x) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (a' x)) (ratR.mul s (b' x))))) (fun x => ratR.add (b x) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (b' x)) (ratR.neg (ratR.mul s (a' x))))))) =
    ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (op j a b) (op j a' b'))
  | 0, _, _, _, _ => by
    show ratR.add ratR.zero ratR.zero = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.zero ratR.zero)
    lib_ring
  | j + 1, a, b, a', b' => by
    have i1 := op_par c s h j (fun x => a (Sum.inl x)) (fun x => b (Sum.inl x)) (fun x => a' (Sum.inl x)) (fun x => b' (Sum.inl x))
    have i2 := op_par c s h j (fun x => a (Sum.inr x)) (fun x => b (Sum.inr x)) (fun x => a' (Sum.inr x)) (fun x => b' (Sum.inr x))
    unfold op
    dsimp only
    generalize op j (fun x => ratR.add (a (Sum.inl x)) (ratR.mul ratR.one (ratR.add (ratR.mul c (a' (Sum.inl x))) (ratR.mul s (b' (Sum.inl x)))))) (fun x => ratR.add (b (Sum.inl x)) (ratR.mul ratR.one (ratR.add (ratR.mul c (b' (Sum.inl x))) (ratR.neg (ratR.mul s (a' (Sum.inl x))))))) = A1 at i1 ⊢
    generalize op j (fun x => ratR.add (a (Sum.inl x)) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (a' (Sum.inl x))) (ratR.mul s (b' (Sum.inl x)))))) (fun x => ratR.add (b (Sum.inl x)) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (b' (Sum.inl x))) (ratR.neg (ratR.mul s (a' (Sum.inl x))))))) = A2 at i1 ⊢
    generalize op j (fun x => ratR.add (a (Sum.inr x)) (ratR.mul ratR.one (ratR.add (ratR.mul c (a' (Sum.inr x))) (ratR.mul s (b' (Sum.inr x)))))) (fun x => ratR.add (b (Sum.inr x)) (ratR.mul ratR.one (ratR.add (ratR.mul c (b' (Sum.inr x))) (ratR.neg (ratR.mul s (a' (Sum.inr x))))))) = A3 at i2 ⊢
    generalize op j (fun x => ratR.add (a (Sum.inr x)) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (a' (Sum.inr x))) (ratR.mul s (b' (Sum.inr x)))))) (fun x => ratR.add (b (Sum.inr x)) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (b' (Sum.inr x))) (ratR.neg (ratR.mul s (a' (Sum.inr x))))))) = A4 at i2 ⊢
    generalize op j (fun x => a (Sum.inl x)) (fun x => b (Sum.inl x)) = B1 at i1 ⊢
    generalize op j (fun x => a' (Sum.inl x)) (fun x => b' (Sum.inl x)) = B2 at i1 ⊢
    generalize op j (fun x => a (Sum.inr x)) (fun x => b (Sum.inr x)) = B3 at i2 ⊢
    generalize op j (fun x => a' (Sum.inr x)) (fun x => b' (Sum.inr x)) = B4 at i2 ⊢
    generalize a (Sum.inr (p0 j)) = x1
    generalize a (Sum.inl (p1 j)) = x2
    generalize b (Sum.inr (p0 j)) = y1
    generalize b (Sum.inl (p1 j)) = y2
    generalize a' (Sum.inr (p0 j)) = x3
    generalize a' (Sum.inl (p1 j)) = x4
    generalize b' (Sum.inr (p0 j)) = y3
    generalize b' (Sum.inl (p1 j)) = y4
    unfold n2
    refine Eq.trans (b := ratR.add (ratR.add (ratR.add A1 A2) (ratR.add A3 A4)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add
      (ratR.mul (ratR.add (ratR.mul c c) (ratR.mul s s)) (ratR.add (ratR.mul (ratR.add x3 (ratR.neg x4)) (ratR.add x3 (ratR.neg x4))) (ratR.mul (ratR.add y3 (ratR.neg y4)) (ratR.add y3 (ratR.neg y4)))))
      (ratR.add (ratR.mul (ratR.add x1 (ratR.neg x2)) (ratR.add x1 (ratR.neg x2))) (ratR.mul (ratR.add y1 (ratR.neg y2)) (ratR.add y1 (ratR.neg y2))))))) (by lib_ring) ?_
    rw [i1, i2, h]
    lib_ring

/-- **the form of the ring in the two halves** -/
theorem halfE (j : Nat) (c s : Q) (h : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one) (f : Sum (Sum (Pt j) (Pt j)) (Sum (Pt j) (Pt j)) → Q) :
    ratR.mul (ratR.add ratR.one ratR.one) (En (j + 1) (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s)) f) =
    ratR.add (En j c s (fun x => fT c s f (Sum.inl x))) (En j (ratR.neg c) (ratR.neg s) (fun x => fT c s f (Sum.inr x))) := by
  have i := op_par c s h j (fun x => f (Sum.inl (Sum.inl x))) (fun x => f (Sum.inr (Sum.inl x))) (fun x => f (Sum.inl (Sum.inr x))) (fun x => f (Sum.inr (Sum.inr x)))
  show ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.add (ratR.add (op j (fun x => f (Sum.inl (Sum.inl x))) (fun x => f (Sum.inr (Sum.inl x)))) (op j (fun x => f (Sum.inl (Sum.inr x))) (fun x => f (Sum.inr (Sum.inr x)))))
      (n2 (ratR.add (f (Sum.inl (Sum.inr (p0 j)))) (ratR.neg (f (Sum.inl (Sum.inl (p1 j)))))) (ratR.add (f (Sum.inr (Sum.inr (p0 j)))) (ratR.neg (f (Sum.inr (Sum.inl (p1 j)))))))) 
      (cl (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s)) (f (Sum.inl (Sum.inl (p0 j)))) (f (Sum.inr (Sum.inl (p0 j)))) (f (Sum.inl (Sum.inr (p1 j)))) (f (Sum.inr (Sum.inr (p1 j)))))) =
    ratR.add (ratR.add (op j (fun x => ratR.add (f (Sum.inl (Sum.inl x))) (ratR.mul ratR.one (ratR.add (ratR.mul c (f (Sum.inl (Sum.inr x)))) (ratR.mul s (f (Sum.inr (Sum.inr x))))))) (fun x => ratR.add (f (Sum.inr (Sum.inl x))) (ratR.mul ratR.one (ratR.add (ratR.mul c (f (Sum.inr (Sum.inr x)))) (ratR.neg (ratR.mul s (f (Sum.inl (Sum.inr x)))))))))
        (cl c s (fT c s f (Sum.inl (Sum.inl (p0 j)))) (fT c s f (Sum.inl (Sum.inr (p0 j)))) (fT c s f (Sum.inl (Sum.inl (p1 j)))) (fT c s f (Sum.inl (Sum.inr (p1 j))))))
      (ratR.add (op j (fun x => ratR.add (f (Sum.inl (Sum.inl x))) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (f (Sum.inl (Sum.inr x)))) (ratR.mul s (f (Sum.inr (Sum.inr x))))))) (fun x => ratR.add (f (Sum.inr (Sum.inl x))) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (f (Sum.inr (Sum.inr x)))) (ratR.neg (ratR.mul s (f (Sum.inl (Sum.inr x)))))))))
        (cl (ratR.neg c) (ratR.neg s) (fT c s f (Sum.inr (Sum.inl (p0 j)))) (fT c s f (Sum.inr (Sum.inr (p0 j)))) (fT c s f (Sum.inr (Sum.inl (p1 j)))) (fT c s f (Sum.inr (Sum.inr (p1 j))))))
  generalize op j (fun x => ratR.add (f (Sum.inl (Sum.inl x))) (ratR.mul ratR.one (ratR.add (ratR.mul c (f (Sum.inl (Sum.inr x)))) (ratR.mul s (f (Sum.inr (Sum.inr x))))))) (fun x => ratR.add (f (Sum.inr (Sum.inl x))) (ratR.mul ratR.one (ratR.add (ratR.mul c (f (Sum.inr (Sum.inr x)))) (ratR.neg (ratR.mul s (f (Sum.inl (Sum.inr x)))))))) = A1 at i ⊢
  generalize op j (fun x => ratR.add (f (Sum.inl (Sum.inl x))) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (f (Sum.inl (Sum.inr x)))) (ratR.mul s (f (Sum.inr (Sum.inr x))))))) (fun x => ratR.add (f (Sum.inr (Sum.inl x))) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (f (Sum.inr (Sum.inr x)))) (ratR.neg (ratR.mul s (f (Sum.inl (Sum.inr x)))))))) = A2 at i ⊢
  generalize op j (fun x => f (Sum.inl (Sum.inl x))) (fun x => f (Sum.inr (Sum.inl x))) = B1 at i ⊢
  generalize op j (fun x => f (Sum.inl (Sum.inr x))) (fun x => f (Sum.inr (Sum.inr x))) = B2 at i ⊢
  unfold cl fT
  dsimp only
  generalize f (Sum.inl (Sum.inl (p0 j))) = a0
  generalize f (Sum.inr (Sum.inl (p0 j))) = b0
  generalize f (Sum.inl (Sum.inr (p0 j))) = a1
  generalize f (Sum.inr (Sum.inr (p0 j))) = b1
  generalize f (Sum.inl (Sum.inl (p1 j))) = u0
  generalize f (Sum.inr (Sum.inl (p1 j))) = v0
  generalize f (Sum.inl (Sum.inr (p1 j))) = u1
  generalize f (Sum.inr (Sum.inr (p1 j))) = v1
  -- the two closing links differ from their values by a multiple of c² + s² − 1
  have q : ratR.add (ratR.add (n2 (ratR.add (ratR.add (ratR.mul c (ratR.add a0 (ratR.mul ratR.one (ratR.add (ratR.mul c a1) (ratR.mul s b1))))) (ratR.neg (ratR.mul s (ratR.add b0 (ratR.mul ratR.one (ratR.add (ratR.mul c b1) (ratR.neg (ratR.mul s a1)))))))) (ratR.neg (ratR.add u0 (ratR.mul ratR.one (ratR.add (ratR.mul c u1) (ratR.mul s v1)))))) (ratR.add (ratR.add (ratR.mul c (ratR.add b0 (ratR.mul ratR.one (ratR.add (ratR.mul c b1) (ratR.neg (ratR.mul s a1)))))) (ratR.mul s (ratR.add a0 (ratR.mul ratR.one (ratR.add (ratR.mul c a1) (ratR.mul s b1)))))) (ratR.neg (ratR.add v0 (ratR.mul ratR.one (ratR.add (ratR.mul c v1) (ratR.neg (ratR.mul s u1)))))))) (n2 (ratR.add (ratR.add (ratR.mul (ratR.neg c) (ratR.add a0 (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c a1) (ratR.mul s b1))))) (ratR.neg (ratR.mul (ratR.neg s) (ratR.add b0 (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c b1) (ratR.neg (ratR.mul s a1)))))))) (ratR.neg (ratR.add u0 (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c u1) (ratR.mul s v1)))))) (ratR.add (ratR.add (ratR.mul (ratR.neg c) (ratR.add b0 (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c b1) (ratR.neg (ratR.mul s a1)))))) (ratR.mul (ratR.neg s) (ratR.add a0 (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c a1) (ratR.mul s b1)))))) (ratR.neg (ratR.add v0 (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c v1) (ratR.neg (ratR.mul s u1))))))))) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (n2 (ratR.add a1 (ratR.neg u0)) (ratR.add b1 (ratR.neg v0))) (n2 (ratR.add (ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) a0) (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s)) b0))) (ratR.neg u1)) (ratR.add (ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) b0) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s)) a0)) (ratR.neg v1)))))) = ratR.mul (ratR.add (ratR.add (ratR.mul c c) (ratR.mul s s)) (ratR.neg ratR.one)) (ratR.mul (ratR.add ratR.one ratR.one)
      (ratR.add (ratR.add (ratR.mul (ratR.add (ratR.add (ratR.mul c c) (ratR.mul s s)) ratR.one) (n2 a1 b1)) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul a1 u0) (ratR.mul b1 v0)))))
        (ratR.add (n2 u1 v1) (ratR.neg (ratR.mul (ratR.add (ratR.mul c c) (ratR.mul s s)) (n2 a0 b0)))))) := by
    unfold n2
    lib_ring
  rw [h] at q
  have q' := TwCirc.eq_of_sub _ _ (q.trans (by lib_ring))
  have m := congrArg (fun z => ratR.add (ratR.add A1 A2) z) q'
  refine Eq.trans ?_ (m.symm.trans ?_)
  · rw [i]
    lib_ring
  · lib_ring

/-! ## a near twist -/

theorem pt_le : ∀ (j : Nat) (f : Pt j → Q), (∀ x, ratO.le ratR.zero (f x)) → ratO.le ratR.zero (ps j f) ∧ ∀ x, ratO.le (f x) (ps j f)
  | 0, f, h => ⟨h (), fun _ => ratO.le_refl _⟩
  | j + 1, f, h => by
    obtain ⟨a, a'⟩ := pt_le j (fun x => f (Sum.inl x)) (fun x => h _)
    obtain ⟨b, b'⟩ := pt_le j (fun x => f (Sum.inr x)) (fun x => h _)
    refine ⟨nn_add ratR ratO _ _ a b, fun x => ?_⟩
    show ratO.le (f x) (ratR.add (ps j (fun x => f (Sum.inl x))) (ps j (fun x => f (Sum.inr x))))
    generalize ps j (fun x => f (Sum.inl x)) = u at a a' ⊢
    generalize ps j (fun x => f (Sum.inr x)) = v at b b' ⊢
    cases x with
    | inl x => exact ratO.le_trans _ _ _ (a' x) (of_cert ratR ratO _ _ _ b (by lib_ring))
    | inr x => exact ratO.le_trans _ _ _ (b' x) (of_cert ratR ratO _ _ _ a (by lib_ring))

/-- |f|² -/
def Nm (j : Nat) (f : Sum (Pt j) (Pt j) → Q) : Q := sd (ps j) (ps j) (fun x => ratR.mul (f x) (f x))

theorem nm_le (j : Nat) (f : Sum (Pt j) (Pt j) → Q) (x : Pt j) : ratO.le (n2 (f (Sum.inl x)) (f (Sum.inr x))) (Nm j f) := by
  have a := (pt_le j (fun x => ratR.mul (f (Sum.inl x)) (f (Sum.inl x))) (fun x => TwistGap.sq0 ratR ratO _)).2 x
  have b := (pt_le j (fun x => ratR.mul (f (Sum.inr x)) (f (Sum.inr x))) (fun x => TwistGap.sq0 ratR ratO _)).2 x
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) ?_
  unfold Nm sd n2
  dsimp only
  generalize ps j (fun x => ratR.mul (f (Sum.inl x)) (f (Sum.inl x))) = u
  generalize ps j (fun x => ratR.mul (f (Sum.inr x)) (f (Sum.inr x))) = v
  lib_ring

/-- (c', s') is near (c, s) -/
def Nr (δ c s c' s' : Q) : Prop := (ratO.le (ratR.add c' (ratR.neg c)) δ ∧ ratO.le (ratR.neg δ) (ratR.add c' (ratR.neg c))) ∧ (ratO.le (ratR.add s' (ratR.neg s)) δ ∧ ratO.le (ratR.neg δ) (ratR.add s' (ratR.neg s)))

theorem nr_s (δ c s c' s' : Q) (h : Nr δ c s c' s') : Nr δ c' s' c s := by
  have k : ∀ x y : Q, ratO.le (ratR.add x (ratR.neg y)) δ → ratO.le (ratR.neg δ) (ratR.add y (ratR.neg x)) := fun x y e => of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ e) (by lib_ring)
  have k' : ∀ x y : Q, ratO.le (ratR.neg δ) (ratR.add x (ratR.neg y)) → ratO.le (ratR.add y (ratR.neg x)) δ := fun x y e => of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ e) (by lib_ring)
  exact ⟨⟨k' _ _ h.1.2, k _ _ h.1.1⟩, ⟨k' _ _ h.2.2, k _ _ h.2.1⟩⟩

def kp (δ : Q) : Q := ratR.mul (ratR.mul two (ratR.mul two eit)) δ

/-- **the form with the near twist** -/
theorem nudgE (j : Nat) (δ c s c' s' : Q) (δ0 : ratO.le ratR.zero δ) (δ1 : ratO.le δ ratR.one) (h : (ratR.add (ratR.mul c c) (ratR.mul s s)) = ratR.one) (hn : Nr δ c s c' s') (f : Sum (Pt j) (Pt j) → Q) :
    ratO.le (En j c' s' f) (ratR.add (En j c s f) (ratR.mul (kp δ) (Nm j f))) := by
  have o0 := nm_le j f (p0 j)
  have om := nm_le j f (p1 j)
  unfold En cl
  generalize op j (fun x => f (Sum.inl x)) (fun x => f (Sum.inr x)) = R
  generalize Nm j f = T at o0 om ⊢
  generalize f (Sum.inl (p0 j)) = x at o0 ⊢
  generalize f (Sum.inr (p0 j)) = y at o0 ⊢
  generalize f (Sum.inl (p1 j)) = u at om ⊢
  generalize f (Sum.inr (p1 j)) = v at om ⊢
  have l := lk δ (ratR.add c' (ratR.neg c)) (ratR.add s' (ratR.neg s)) (ratR.add (ratR.add (ratR.mul c x) (ratR.neg (ratR.mul s y))) (ratR.neg u)) (ratR.add (ratR.add (ratR.mul c y) (ratR.mul s x)) (ratR.neg v)) x y δ0 δ1 hn.1.1 hn.1.2 hn.2.1 hn.2.2
  have w := par (ratR.add (ratR.mul c x) (ratR.neg (ratR.mul s y))) (ratR.add (ratR.mul c y) (ratR.mul s x)) u v
  have k : n2 (ratR.add (ratR.mul c x) (ratR.neg (ratR.mul s y))) (ratR.add (ratR.mul c y) (ratR.mul s x)) = n2 x y := by
    have e : n2 (ratR.add (ratR.mul c x) (ratR.neg (ratR.mul s y))) (ratR.add (ratR.mul c y) (ratR.mul s x)) = ratR.mul (ratR.add (ratR.mul c c) (ratR.mul s s)) (n2 x y) := by
      unfold n2
      lib_ring
    rw [e, h, ratR.one_mul]
  have e1 : ratR.add (ratR.add (ratR.add (ratR.mul c x) (ratR.neg (ratR.mul s y))) (ratR.neg u)) (ratR.add (ratR.mul (ratR.add c' (ratR.neg c)) x) (ratR.neg (ratR.mul (ratR.add s' (ratR.neg s)) y))) = ratR.add (ratR.add (ratR.mul c' x) (ratR.neg (ratR.mul s' y))) (ratR.neg u) := by lib_ring
  have e2 : ratR.add (ratR.add (ratR.add (ratR.mul c y) (ratR.mul s x)) (ratR.neg v)) (ratR.add (ratR.mul (ratR.add c' (ratR.neg c)) y) (ratR.mul (ratR.add s' (ratR.neg s)) x)) = ratR.add (ratR.add (ratR.mul c' y) (ratR.mul s' x)) (ratR.neg v) := by lib_ring
  rw [k] at w
  rw [e1, e2] at l
  generalize n2 (ratR.add (ratR.add (ratR.mul c' x) (ratR.neg (ratR.mul s' y))) (ratR.neg u)) (ratR.add (ratR.add (ratR.mul c' y) (ratR.mul s' x)) (ratR.neg v)) = L at l ⊢
  generalize n2 (ratR.add (ratR.add (ratR.mul c x) (ratR.neg (ratR.mul s y))) (ratR.neg u)) (ratR.add (ratR.add (ratR.mul c y) (ratR.mul s x)) (ratR.neg v)) = D at l w ⊢
  generalize n2 x y = N0 at l w o0
  generalize n2 u v = N1 at w om
  have o1 := GaussPos.one_nn ratR ratO
  have t0 : ratO.le ratR.zero two := nn_add ratR ratO _ _ o1 o1
  have s0 : ratO.le ratR.zero six := nn_add ratR ratO _ _ t0 (nn_add ratR ratO _ _ t0 t0)
  have e0 : ratO.le ratR.zero eit := nn_add ratR ratO _ _ s0 t0
  have z1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ δ0 s0) (to_sub ratR ratO _ _ w)
  have z2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ δ0 (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ s0 t0) e0)) (to_sub ratR ratO _ _ o0)
  have z3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ δ0 (ratO.mul_nonneg _ _ s0 t0)) (to_sub ratR ratO _ _ om)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ l) (nn_add ratR ratO _ _ z1 (nn_add ratR ratO _ _ z2 z3))) ?_
  unfold kp eit six two
  lib_ring

/-! ## all scales -/

/-- the twist of a tree -/
def rt : {j : Nat} → Tr j → Q × Q
  | _, Tr.en c s => (c, s)
  | _, Tr.br c s _ _ => (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s)), ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s))

theorem rt_on : ∀ {j : Nat} (t : Tr j), On t → ratR.add (ratR.mul (rt t).1 (rt t).1) (ratR.mul (rt t).2 (rt t).2) = ratR.one
  | _, Tr.en _ _, h => h
  | _, Tr.br c s _ _, h => by
    have k : (ratR.add (ratR.mul c c) (ratR.mul s s)) = ratR.one := h.1
    show ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s)))) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s))) = ratR.one
    have e : ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s)))) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s))) = ratR.mul (ratR.add (ratR.mul c c) (ratR.mul s s)) (ratR.add (ratR.mul c c) (ratR.mul s s)) := by lib_ring
    rw [e, k, ratR.one_mul]

/-- the twists of the halves are near z and − z -/
def Fit (δ : Q) : {j : Nat} → Tr j → Prop
  | _, Tr.en _ _ => True
  | _, Tr.br c s l r => (Nr δ (rt l).1 (rt l).2 c s ∧ Nr δ (rt r).1 (rt r).2 (ratR.neg c) (ratR.neg s)) ∧ Fit δ l ∧ Fit δ r

/-- the masses -/
def ms : {j : Nat} → Tr j → Md j → Q
  | _, Tr.en c s => fun _ => n2 (ratR.add c (ratR.neg ratR.one)) s
  | _, Tr.br _ _ l r => fun k => Sum.casesOn k (fun k => ms l k) (fun k => ms r k)

def er (δ : Q) : Nat → Q
  | 0 => ratR.zero
  | j + 1 => ratR.add (er δ j) (kp δ)

/-- the diagonal form -/
def Dg {j : Nat} (t : Tr j) (f : Sum (Pt j) (Pt j) → Q) : Q := ks j (fun k => ratR.mul (ms t k) (ratR.mul (pT t f k) (pT t f k)))

theorem l2_nn : ∀ j, ratO.le ratR.zero (l2 j)
  | 0 => GaussPos.one_nn ratR ratO
  | j + 1 => ratO.mul_nonneg _ _ (l2_nn j) (nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (GaussPos.one_nn ratR ratO))

/-- **the form is diagonal up to the error** -/
theorem diag (δ : Q) (δ0 : ratO.le ratR.zero δ) (δ1 : ratO.le δ ratR.one) : ∀ {j : Nat} (t : Tr j), On t → Fit δ t → ∀ f : Sum (Pt j) (Pt j) → Q,
    ratO.le (ratR.mul (l2 j) (En j (rt t).1 (rt t).2 f)) (ratR.add (Dg t f) (ratR.mul (l2 j) (ratR.mul (er δ j) (Nm j f)))) ∧
    ratO.le (Dg t f) (ratR.add (ratR.mul (l2 j) (En j (rt t).1 (rt t).2 f)) (ratR.mul (l2 j) (ratR.mul (er δ j) (Nm j f))))
  | _, Tr.en c s, _, _, f => by
    have e : ratR.mul (l2 0) (En 0 (rt (Tr.en c s)).1 (rt (Tr.en c s)).2 f) = Dg (Tr.en c s) f := by
      show ratR.mul ratR.one (ratR.add ratR.zero (cl c s (f (Sum.inl ())) (f (Sum.inr ())) (f (Sum.inl ())) (f (Sum.inr ())))) =
        ratR.add (ratR.mul (n2 (ratR.add c (ratR.neg ratR.one)) s) (ratR.mul (f (Sum.inl ())) (f (Sum.inl ())))) (ratR.mul (n2 (ratR.add c (ratR.neg ratR.one)) s) (ratR.mul (f (Sum.inr ())) (f (Sum.inr ()))))
      unfold cl n2
      generalize f (Sum.inl ()) = a
      generalize f (Sum.inr ()) = b
      lib_ring
    have z : ∀ u v : Q, u = v → ratO.le u (ratR.add v (ratR.mul (l2 0) (ratR.mul (er δ 0) (Nm 0 f)))) := fun u v h => by
      rw [h]
      refine of_cert ratR ratO _ _ ratR.zero (ratO.le_refl _) ?_
      show ratR.add (ratR.add v (ratR.mul (l2 0) (ratR.mul ratR.zero (Nm 0 f)))) (ratR.neg v) = ratR.zero
      generalize l2 0 = p
      generalize Nm 0 f = q
      lib_ring
    exact ⟨z _ _ e, z _ _ e.symm⟩
  | _, Tr.br (j := j) c s l r, ho, hf, f => by
    obtain ⟨h, hl, hr⟩ := ho
    obtain ⟨⟨nl, nr⟩, fl, fr⟩ := hf
    have h : (ratR.add (ratR.mul c c) (ratR.mul s s)) = ratR.one := h
    have h' : ratR.add (ratR.mul (ratR.neg c) (ratR.neg c)) (ratR.mul (ratR.neg s) (ratR.neg s)) = ratR.one := Eq.trans (by lib_ring) h
    obtain ⟨a1, a2⟩ := diag δ δ0 δ1 l hl fl (fun x => fT c s f (Sum.inl x))
    obtain ⟨b1, b2⟩ := diag δ δ0 δ1 r hr fr (fun x => fT c s f (Sum.inr x))
    have c1 := nudgE j δ _ _ c s δ0 δ1 (rt_on l hl) nl (fun x => fT c s f (Sum.inl x))
    have c2 := nudgE j δ _ _ _ _ δ0 δ1 (rt_on r hr) nr (fun x => fT c s f (Sum.inr x))
    have c3 := nudgE j δ c s _ _ δ0 δ1 h (nr_s _ _ _ _ _ nl) (fun x => fT c s f (Sum.inl x))
    have c4 := nudgE j δ _ _ _ _ δ0 δ1 h' (nr_s _ _ _ _ _ nr) (fun x => fT c s f (Sum.inr x))
    have hX := halfE j c s h f
    have hN : ratR.add (Nm j (fun x => fT c s f (Sum.inl x))) (Nm j (fun x => fT c s f (Sum.inr x))) = ratR.mul (ratR.add ratR.one ratR.one) (Nm (j + 1) f) :=
      pars (sm_d (sm_d (ps_sm j) (ps_sm j)) (sm_d (ps_sm j) (ps_sm j))) (half c s h (ps_sm j)) f
    have hD : Dg (Tr.br c s l r) f = ratR.add (Dg l (fun x => fT c s f (Sum.inl x))) (Dg r (fun x => fT c s f (Sum.inr x))) := rfl
    have L0 := l2_nn j
    show ratO.le (ratR.mul (ratR.mul (l2 j) (ratR.add ratR.one ratR.one)) (En (j + 1) (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s)) f))
        (ratR.add (Dg (Tr.br c s l r) f) (ratR.mul (ratR.mul (l2 j) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.add (er δ j) (kp δ)) (Nm (j + 1) f)))) ∧
      ratO.le (Dg (Tr.br c s l r) f) (ratR.add (ratR.mul (ratR.mul (l2 j) (ratR.add ratR.one ratR.one)) (En (j + 1) (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s)) f))
        (ratR.mul (ratR.mul (l2 j) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.add (er δ j) (kp δ)) (Nm (j + 1) f))))
    rw [hD]
    generalize En (j + 1) (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c s)) f = X at hX ⊢
    generalize Nm (j + 1) f = N at hN ⊢
    generalize Nm j (fun x => fT c s f (Sum.inl x)) = N1 at a1 a2 c1 c3 hN
    generalize Nm j (fun x => fT c s f (Sum.inr x)) = N2 at b1 b2 c2 c4 hN
    generalize Dg l (fun x => fT c s f (Sum.inl x)) = S1 at a1 a2 ⊢
    generalize Dg r (fun x => fT c s f (Sum.inr x)) = S2 at b1 b2 ⊢
    generalize En j c s (fun x => fT c s f (Sum.inl x)) = E1 at c1 c3 hX
    generalize En j (ratR.neg c) (ratR.neg s) (fun x => fT c s f (Sum.inr x)) = E2 at c2 c4 hX
    generalize En j (rt l).1 (rt l).2 (fun x => fT c s f (Sum.inl x)) = F1 at a1 a2 c1 c3
    generalize En j (rt r).1 (rt r).2 (fun x => fT c s f (Sum.inr x)) = F2 at b1 b2 c2 c4
    generalize l2 j = L at a1 a2 b1 b2 L0 ⊢
    generalize er δ j = e at a1 a2 b1 b2 ⊢
    generalize kp δ = κ at c1 c2 c3 c4 ⊢
    constructor
    · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a1) (to_sub ratR ratO _ _ b1)) (ratO.mul_nonneg _ _ L0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c1) (to_sub ratR ratO _ _ c2)))) ?_
      refine Eq.trans (b := ratR.add (ratR.add (ratR.add S1 S2) (ratR.mul L (ratR.mul (ratR.add e κ) (ratR.mul (ratR.add ratR.one ratR.one) N)))) (ratR.neg (ratR.mul L (ratR.mul (ratR.add ratR.one ratR.one) X)))) (by lib_ring) ?_
      rw [hX, ← hN]
      lib_ring
    · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a2) (to_sub ratR ratO _ _ b2)) (ratO.mul_nonneg _ _ L0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c3) (to_sub ratR ratO _ _ c4)))) ?_
      refine Eq.trans (b := ratR.add (ratR.add (ratR.mul L (ratR.mul (ratR.add ratR.one ratR.one) X)) (ratR.mul L (ratR.mul (ratR.add e κ) (ratR.mul (ratR.add ratR.one ratR.one) N)))) (ratR.neg (ratR.add S1 S2))) (by lib_ring) ?_
      rw [hX, ← hN]
      lib_ring

end RingForm
#print axioms RingForm.op_par
#print axioms RingForm.halfE
#print axioms RingForm.pt_le
#print axioms RingForm.nm_le
#print axioms RingForm.nr_s
#print axioms RingForm.nudgE
#print axioms RingForm.rt_on
#print axioms RingForm.l2_nn
#print axioms RingForm.diag
