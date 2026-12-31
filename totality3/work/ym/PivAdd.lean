/-
  ym/PivAdd — T45, CL1-b3 (Band0, region of BandP, step 47m-15e): the pivots of a quadratic form when squares of linear forms are added, without determinants.
  A form in n variables is given by its completed squares: S D x = Σ p_i (x_i + c_i(later variables))², pd D = ∏ p_i.
    add     S D + w ℓ² is again of this form, and **∏ p'_i = (1 + w σ) ∏ p_i exactly**, where σ = ℓ(x) = S D x for one x
    one     so if ℓ² ≤ d S D then ∏ p'_i ≤ (1 + w d) ∏ p_i
    mono    if S D ≤ S E then ∏ p_i(D) ≤ ∏ p_i(E); in particular the product of the pivots depends only on the form
    many    **S E ≤ S D + Σ_k w_k ℓ_k² and ℓ_k² ≤ d_k S D give ∏ p_i(E) ≤ ∏_k (1 + w_k d_k) ∏ p_i(D)**
  With D the form of the periodic box and E the antiperiodic one, ℓ_k the modes of one time slice, this is the hypothesis on the pivots of ym/PivGau.ratio, and the
  factors 1 + w_k d_k are those of ym/TwBox.ratio and ym/MassUp.  No determinant, no change of variables in a sum.  That the forms of the box satisfy the hypotheses is
  not proved here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivGau
import ym.HaarGenS

namespace PivAdd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)

/-- n numbers -/
def Vc : Nat → Type
  | 0 => Unit
  | n + 1 => Q × Vc n

/-- a linear form -/
def ev : (n : Nat) → Vc n → Vc n → Q
  | 0, _, _ => ratR.zero
  | n + 1, b, x => ratR.add (ratR.mul b.1 x.1) (ev n b.2 x.2)

/-- t a + b -/
def ln : (n : Nat) → Q → Vc n → Vc n → Vc n
  | 0, _, _, _ => ()
  | n + 1, t, a, b => (ratR.add (ratR.mul t a.1) b.1, ln n t a.2 b.2)

def zc : (n : Nat) → Vc n
  | 0 => ()
  | n + 1 => (ratR.zero, zc n)

theorem ev_ln (t : Q) : ∀ (n : Nat) (a b x : Vc n), ev n (ln n t a b) x = ratR.add (ratR.mul t (ev n a x)) (ev n b x)
  | 0, _, _, _ => by
    show ratR.zero = ratR.add (ratR.mul t ratR.zero) ratR.zero
    lib_ring
  | n + 1, a, b, x => by
    show ratR.add (ratR.mul (ratR.add (ratR.mul t a.1) b.1) x.1) (ev n (ln n t a.2 b.2) x.2) = ratR.add (ratR.mul t (ratR.add (ratR.mul a.1 x.1) (ev n a.2 x.2))) (ratR.add (ratR.mul b.1 x.1) (ev n b.2 x.2))
    rw [ev_ln t n a.2 b.2 x.2]
    generalize ev n a.2 x.2 = u
    generalize ev n b.2 x.2 = v
    lib_ring

theorem ev_zc : ∀ (n : Nat) (a : Vc n), ev n a (zc n) = ratR.zero
  | 0, _ => rfl
  | n + 1, a => by
    show ratR.add (ratR.mul a.1 ratR.zero) (ev n a.2 (zc n)) = ratR.zero
    rw [ev_zc n a.2]
    lib_ring

/-- the pivots with the shifts -/
def PD : Nat → Type
  | 0 => Unit
  | n + 1 => (Q × Vc n) × PD n

/-- the form -/
def S : (n : Nat) → PD n → Vc n → Q
  | 0, _, _ => ratR.zero
  | n + 1, D, x => ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add x.1 (ev n D.1.2 x.2)) (ratR.add x.1 (ev n D.1.2 x.2)))) (S n D.2 x.2)

/-- the product of the pivots -/
def pd : (n : Nat) → PD n → Q
  | 0, _ => ratR.one
  | n + 1, D => ratR.mul D.1.1 (pd n D.2)

/-- all pivots are positive -/
def ok : (n : Nat) → PD n → Prop
  | 0, _ => True
  | n + 1, D => Pos ratR ratO D.1.1 ∧ ok n D.2

theorem s_zc : ∀ (n : Nat) (D : PD n), S n D (zc n) = ratR.zero
  | 0, _ => rfl
  | n + 1, D => by
    show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add ratR.zero (ev n D.1.2 (zc n))) (ratR.add ratR.zero (ev n D.1.2 (zc n))))) (S n D.2 (zc n)) = ratR.zero
    rw [ev_zc, s_zc n D.2]
    lib_ring

theorem s_nn : ∀ (n : Nat) (D : PD n), ok n D → ∀ x, ratO.le ratR.zero (S n D x)
  | 0, _, _, _ => ratO.le_refl _
  | n + 1, D, h, x => nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h.1.1 (TwistGap.sq0 ratR ratO _)) (s_nn n D.2 h.2 x.2)

theorem pd_nn : ∀ (n : Nat) (D : PD n), ok n D → ratO.le ratR.zero (pd n D)
  | 0, _, _ => GaussPos.one_nn ratR ratO
  | n + 1, D, h => ratO.mul_nonneg _ _ h.1.1 (pd_nn n D.2 h.2)

theorem pos_up (p q : Q) (hp : Pos ratR ratO p) (h : ratO.le p q) : Pos ratR ratO q :=
  ⟨ratO.le_trans _ _ _ hp.1 h, fun e => hp.2 (ratO.le_antisymm _ _ (by rw [e] at h; exact h) hp.1)⟩

/-- **one more square** -/
theorem add : ∀ (n : Nat) (D : PD n), ok n D → ∀ (b : Vc n) (w : Q), ratO.le ratR.zero w → ∃ (E : PD n) (σ : Q), ok n E ∧ ratO.le ratR.zero σ ∧
    (∀ x, S n E x = ratR.add (S n D x) (ratR.mul w (ratR.mul (ev n b x) (ev n b x)))) ∧ pd n E = ratR.mul (pd n D) (ratR.add ratR.one (ratR.mul w σ)) ∧
    ∃ x, ev n b x = σ ∧ S n D x = σ
  | 0, _, _, _, w, _ => ⟨(), ratR.zero, trivial, ratO.le_refl _, fun _ => by
      show ratR.zero = ratR.add ratR.zero (ratR.mul w (ratR.mul ratR.zero ratR.zero))
      lib_ring, by
      show ratR.one = ratR.mul ratR.one (ratR.add ratR.one (ratR.mul w ratR.zero))
      lib_ring, (), rfl, rfl⟩
  | n + 1, D, h, b, w, w0 => by
    obtain ⟨⟨p, c⟩, D2⟩ := D
    obtain ⟨b0, bt⟩ := b
    obtain ⟨hp, h2⟩ := h
    have hp : Pos ratR ratO p := hp
    have h2 : ok n D2 := h2
    have hP : Pos ratR ratO (ratR.add p (ratR.mul w (ratR.mul b0 b0))) := pos_up p _ hp (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ w0 (TwistGap.sq0 ratR ratO b0)) (by lib_ring))
    have r1 : ratR.mul p (invQ p) = ratR.one := mul_invQ p hp.2
    have r0 := (SphPos.inv_pos _ hp).1
    have v1 : ratR.mul (ratR.add p (ratR.mul w (ratR.mul b0 b0))) (invQ (ratR.add p (ratR.mul w (ratR.mul b0 b0)))) = ratR.one := mul_invQ _ hP.2
    have v0 := (SphPos.inv_pos _ hP).1
    generalize invQ p = r at r1 r0
    generalize invQ (ratR.add p (ratR.mul w (ratR.mul b0 b0))) = v at v1 v0
    obtain ⟨E2, s, k1, k2, k3, k4, x2, k5, k6⟩ := add n D2 h2 (ln n (ratR.neg b0) c bt) (ratR.mul w (ratR.mul p v)) (ratO.mul_nonneg _ _ w0 (ratO.mul_nonneg _ _ hp.1 v0))
    refine ⟨((ratR.add p (ratR.mul w (ratR.mul b0 b0)), ln n (ratR.mul w (ratR.mul b0 v)) (ln n (ratR.neg b0) c bt) c), E2), ratR.add (ratR.mul (ratR.mul b0 b0) r) s, ⟨hP, k1⟩,
      nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO b0) r0) k2, fun x => ?_, ?_, (ratR.add (ratR.mul b0 r) (ratR.neg (ev n c x2)), x2), ?_, ?_⟩
    · obtain ⟨X, x'⟩ := x
      show ratR.add (ratR.mul (ratR.add p (ratR.mul w (ratR.mul b0 b0))) (ratR.mul (ratR.add X (ev n (ln n (ratR.mul w (ratR.mul b0 v)) (ln n (ratR.neg b0) c bt) c) x')) (ratR.add X (ev n (ln n (ratR.mul w (ratR.mul b0 v)) (ln n (ratR.neg b0) c bt) c) x')))) (S n E2 x') =
        ratR.add (ratR.add (ratR.mul p (ratR.mul (ratR.add X (ev n c x')) (ratR.add X (ev n c x')))) (S n D2 x')) (ratR.mul w (ratR.mul (ratR.add (ratR.mul b0 X) (ev n bt x')) (ratR.add (ratR.mul b0 X) (ev n bt x'))))
      rw [k3 x', ev_ln, ev_ln]
      generalize ev n c x' = L
      generalize ev n bt x' = M
      generalize S n D2 x' = T
      have e : ratR.add (ratR.add (ratR.mul (ratR.add p (ratR.mul w (ratR.mul b0 b0))) (ratR.mul (ratR.add X (ratR.add (ratR.mul (ratR.mul w (ratR.mul b0 v)) (ratR.add (ratR.mul (ratR.neg b0) L) M)) L)) (ratR.add X (ratR.add (ratR.mul (ratR.mul w (ratR.mul b0 v)) (ratR.add (ratR.mul (ratR.neg b0) L) M)) L))))
            (ratR.add T (ratR.mul (ratR.mul w (ratR.mul p v)) (ratR.mul (ratR.add (ratR.mul (ratR.neg b0) L) M) (ratR.add (ratR.mul (ratR.neg b0) L) M)))))
          (ratR.neg (ratR.add (ratR.add (ratR.mul p (ratR.mul (ratR.add X L) (ratR.add X L))) T) (ratR.mul w (ratR.mul (ratR.add (ratR.mul b0 X) M) (ratR.add (ratR.mul b0 X) M))))) =
          ratR.mul (ratR.add (ratR.mul (ratR.add p (ratR.mul w (ratR.mul b0 b0))) v) (ratR.neg ratR.one))
            (ratR.add (ratR.mul (ratR.mul w (ratR.mul b0 (ratR.add X L))) (ratR.add (ratR.add (ratR.mul (ratR.neg b0) L) M) (ratR.add (ratR.mul (ratR.neg b0) L) M)))
              (ratR.mul (ratR.mul w (ratR.add (ratR.mul w (ratR.mul b0 (ratR.mul b0 v))) ratR.one)) (ratR.mul (ratR.add (ratR.mul (ratR.neg b0) L) M) (ratR.add (ratR.mul (ratR.neg b0) L) M)))) := by lib_ring
      rw [v1] at e
      refine ratO.le_antisymm _ _ (of_cert ratR ratO _ _ ratR.zero (ratO.le_refl _) ?_) (of_cert ratR ratO _ _ ratR.zero (ratO.le_refl _) ?_)
      · refine Eq.trans ?_ ((congrArg ratR.neg e).trans (by lib_ring))
        lib_ring
      · exact e.trans (by lib_ring)
    · show ratR.mul (ratR.add p (ratR.mul w (ratR.mul b0 b0))) (pd n E2) = ratR.mul (ratR.mul p (pd n D2)) (ratR.add ratR.one (ratR.mul w (ratR.add (ratR.mul (ratR.mul b0 b0) r) s)))
      rw [k4]
      generalize pd n D2 = T
      have e1 : ratR.mul (ratR.add p (ratR.mul w (ratR.mul b0 b0))) (ratR.mul T (ratR.add ratR.one (ratR.mul (ratR.mul w (ratR.mul p v)) s))) =
          ratR.mul T (ratR.add (ratR.add p (ratR.mul w (ratR.mul b0 b0))) (ratR.mul (ratR.mul (ratR.add p (ratR.mul w (ratR.mul b0 b0))) v) (ratR.mul w (ratR.mul p s)))) := by lib_ring
      have e2 : ratR.mul (ratR.mul p T) (ratR.add ratR.one (ratR.mul w (ratR.add (ratR.mul (ratR.mul b0 b0) r) s))) =
          ratR.mul T (ratR.add (ratR.add p (ratR.mul (ratR.mul p r) (ratR.mul w (ratR.mul b0 b0)))) (ratR.mul w (ratR.mul p s))) := by lib_ring
      rw [e1, e2, v1, r1]
      lib_ring
    · show ratR.add (ratR.mul b0 (ratR.add (ratR.mul b0 r) (ratR.neg (ev n c x2)))) (ev n bt x2) = _
      rw [ev_ln] at k5
      rw [← k5]
      generalize ev n c x2 = L
      generalize ev n bt x2 = M
      lib_ring
    · show ratR.add (ratR.mul p (ratR.mul (ratR.add (ratR.add (ratR.mul b0 r) (ratR.neg (ev n c x2))) (ev n c x2)) (ratR.add (ratR.add (ratR.mul b0 r) (ratR.neg (ev n c x2))) (ev n c x2)))) (S n D2 x2) = _
      rw [k6]
      generalize ev n c x2 = L
      have e : ratR.add (ratR.mul p (ratR.mul (ratR.add (ratR.add (ratR.mul b0 r) (ratR.neg L)) L) (ratR.add (ratR.add (ratR.mul b0 r) (ratR.neg L)) L))) s =
          ratR.add (ratR.mul (ratR.mul p r) (ratR.mul (ratR.mul b0 b0) r)) s := by lib_ring
      rw [e, r1]
      lib_ring

theorem can (s d : Q) (s0 : ratO.le ratR.zero s) (d0 : ratO.le ratR.zero d) (h : ratO.le (ratR.mul s s) (ratR.mul d s)) : ratO.le s d := by
  cases HaarGenS.q_dec s with
  | inl e => rw [e]; exact d0
  | inr e =>
    have i : ratR.mul s (invQ s) = ratR.one := mul_invQ s e
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) (SphPos.inv_pos s ⟨s0, e⟩).1) ?_
    generalize invQ s = v at i ⊢
    have q : ratR.mul (ratR.add (ratR.mul d s) (ratR.neg (ratR.mul s s))) v = ratR.mul (ratR.mul s v) (ratR.add d (ratR.neg s)) := by lib_ring
    rw [q, i]
    lib_ring

/-- **one more square, with a bound** -/
theorem one (n : Nat) (D : PD n) (h : ok n D) (b : Vc n) (w d : Q) (w0 : ratO.le ratR.zero w) (d0 : ratO.le ratR.zero d) (hb : ∀ x, ratO.le (ratR.mul (ev n b x) (ev n b x)) (ratR.mul d (S n D x))) :
    ∃ E : PD n, ok n E ∧ (∀ x, S n E x = ratR.add (S n D x) (ratR.mul w (ratR.mul (ev n b x) (ev n b x)))) ∧ ratO.le (pd n E) (ratR.mul (ratR.add ratR.one (ratR.mul w d)) (pd n D)) := by
  obtain ⟨E, s, k1, k2, k3, k4, x, k5, k6⟩ := add n D h b w w0
  have q := hb x
  rw [k5, k6] at q
  refine ⟨E, k1, k3, ?_⟩
  rw [k4]
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (pd_nn n D h) (ratO.mul_nonneg _ _ w0 (to_sub ratR ratO _ _ (can s d k2 d0 q)))) ?_
  generalize pd n D = T
  lib_ring

/-- **a larger form has larger pivots, in the product** -/
theorem mono : ∀ (n : Nat) (D E : PD n), ok n D → ok n E → (∀ x, ratO.le (S n D x) (S n E x)) → ratO.le (pd n D) (pd n E)
  | 0, _, _, _, _, _ => ratO.le_refl _
  | n + 1, D, E, hD, hE, h => by
    have a : ratO.le D.1.1 E.1.1 := by
      have q := h (ratR.one, zc n)
      have e : ∀ F : PD (n + 1), S (n + 1) F (ratR.one, zc n) = F.1.1 := fun F => by
        show ratR.add (ratR.mul F.1.1 (ratR.mul (ratR.add ratR.one (ev n F.1.2 (zc n))) (ratR.add ratR.one (ev n F.1.2 (zc n))))) (S n F.2 (zc n)) = F.1.1
        rw [ev_zc, s_zc]
        lib_ring
      rw [e D, e E] at q
      exact q
    have b := mono n D.2 E.2 hD.2 hE.2 (fun x => by
      have q := h (ratR.neg (ev n E.1.2 x), x)
      have q' : ratO.le (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.neg (ev n E.1.2 x)) (ev n D.1.2 x)) (ratR.add (ratR.neg (ev n E.1.2 x)) (ev n D.1.2 x)))) (S n D.2 x))
        (ratR.add (ratR.mul E.1.1 (ratR.mul (ratR.add (ratR.neg (ev n E.1.2 x)) (ev n E.1.2 x)) (ratR.add (ratR.neg (ev n E.1.2 x)) (ev n E.1.2 x)))) (S n E.2 x)) := q
      have m := ratO.mul_nonneg _ _ hD.1.1 (TwistGap.sq0 ratR ratO (ratR.add (ratR.neg (ev n E.1.2 x)) (ev n D.1.2 x)))
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ m (to_sub ratR ratO _ _ q')) ?_
      generalize ev n E.1.2 x = u
      generalize ev n D.1.2 x = v
      generalize S n D.2 x = y
      generalize S n E.2 x = z
      lib_ring)
    exact TwGroup.mul2 ratR ratO _ _ _ _ hD.1.1 (pd_nn n D.2 hD.2) a b

/-! ## many squares -/

/-- the sum of the squares; an entry is the linear form, its weight w and its bound d -/
def sq (n : Nat) (x : Vc n) : List (Vc n × Q × Q) → Q
  | [] => ratR.zero
  | a :: l => ratR.add (ratR.mul a.2.1 (ratR.mul (ev n a.1 x) (ev n a.1 x))) (sq n x l)

/-- ∏ (1 + w d) -/
def fc (n : Nat) : List (Vc n × Q × Q) → Q
  | [] => ratR.one
  | a :: l => ratR.mul (ratR.add ratR.one (ratR.mul a.2.1 a.2.2)) (fc n l)

theorem fc_nn (n : Nat) : ∀ l : List (Vc n × Q × Q), (∀ a, a ∈ l → ratO.le ratR.zero a.2.1 ∧ ratO.le ratR.zero a.2.2) → ratO.le ratR.zero (fc n l)
  | [], _ => GaussPos.one_nn ratR ratO
  | a :: l, h => ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (ratO.mul_nonneg _ _ (h a (List.Mem.head _)).1 (h a (List.Mem.head _)).2)) (fc_nn n l (fun b hb => h b (List.Mem.tail _ hb)))

theorem all (n : Nat) : ∀ (l : List (Vc n × Q × Q)) (D : PD n), ok n D →
    (∀ a, a ∈ l → ratO.le ratR.zero a.2.1 ∧ ratO.le ratR.zero a.2.2 ∧ ∀ x, ratO.le (ratR.mul (ev n a.1 x) (ev n a.1 x)) (ratR.mul a.2.2 (S n D x))) →
    ∃ E : PD n, ok n E ∧ (∀ x, S n E x = ratR.add (S n D x) (sq n x l)) ∧ ratO.le (pd n E) (ratR.mul (fc n l) (pd n D))
  | [], D, h, _ => ⟨D, h, fun x => by
      show S n D x = ratR.add (S n D x) ratR.zero
      generalize S n D x = u
      lib_ring, R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm⟩
  | a :: l, D, h, k => by
    obtain ⟨w0, d0, hb⟩ := k a (List.Mem.head _)
    obtain ⟨F, f1, f2, f3⟩ := one n D h a.1 a.2.1 a.2.2 w0 d0 hb
    obtain ⟨E, e1, e2, e3⟩ := all n l F f1 (fun b hm => by
      obtain ⟨u0, t0, hs⟩ := k b (List.Mem.tail _ hm)
      refine ⟨u0, t0, fun x => ratO.le_trans _ _ _ (hs x) ?_⟩
      rw [f2 x]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ t0 (ratO.mul_nonneg _ _ w0 (TwistGap.sq0 ratR ratO (ev n a.1 x)))) ?_
      generalize S n D x = u
      generalize ev n a.1 x = v
      lib_ring)
    refine ⟨E, e1, fun x => ?_, ?_⟩
    · rw [e2 x, f2 x]
      show _ = ratR.add (S n D x) (ratR.add (ratR.mul a.2.1 (ratR.mul (ev n a.1 x) (ev n a.1 x))) (sq n x l))
      generalize S n D x = u
      generalize ev n a.1 x = v
      generalize sq n x l = z
      lib_ring
    · have q := ratO.mul_nonneg _ _ (fc_nn n l (fun b hm => ⟨(k b (List.Mem.tail _ hm)).1, (k b (List.Mem.tail _ hm)).2.1⟩)) (to_sub ratR ratO _ _ f3)
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ e3) q) ?_
      show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul a.2.1 a.2.2)) (fc n l)) (pd n D)) (ratR.neg (pd n E)) = _
      generalize fc n l = u
      generalize pd n D = v
      generalize pd n E = z
      generalize pd n F = y
      lib_ring

/-- **the products of the pivots of two forms** -/
theorem many (n : Nat) (D E : PD n) (hD : ok n D) (hE : ok n E) (l : List (Vc n × Q × Q))
    (hl : ∀ a, a ∈ l → ratO.le ratR.zero a.2.1 ∧ ratO.le ratR.zero a.2.2 ∧ ∀ x, ratO.le (ratR.mul (ev n a.1 x) (ev n a.1 x)) (ratR.mul a.2.2 (S n D x)))
    (h : ∀ x, ratO.le (S n E x) (ratR.add (S n D x) (sq n x l))) : ratO.le (pd n E) (ratR.mul (fc n l) (pd n D)) := by
  obtain ⟨F, f1, f2, f3⟩ := all n l D hD hl
  exact ratO.le_trans _ _ _ (mono n E F hE f1 (fun x => by rw [f2 x]; exact h x)) f3

end PivAdd
#print axioms PivAdd.ev_ln
#print axioms PivAdd.ev_zc
#print axioms PivAdd.s_zc
#print axioms PivAdd.s_nn
#print axioms PivAdd.pd_nn
#print axioms PivAdd.pos_up
#print axioms PivAdd.add
#print axioms PivAdd.can
#print axioms PivAdd.one
#print axioms PivAdd.mono
#print axioms PivAdd.fc_nn
#print axioms PivAdd.all
#print axioms PivAdd.many
