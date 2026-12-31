/-
  ym/PivSqr — T45, CL1-b3 (Band0, region of BandP, step 47m-15n): the pivots of |L x|².
  For the form Q(x) = Σ_i p_i (x_i + c_i·x)² with the matrix L, Q(x) = ⟨x, L x⟩, the form |L x|² has the product of the pivots (∏ p_i)².
    front    q z² + Q(x + z h) has the product q ∏ p_i
    gr       L x, by recursion; it is linear and onto
    sqr      **∏ p(|L x|²) = (∏ p(Q))²**
    lap      the same for functions: F(f) = Σ f_i (L f)_i with L additive and symmetric
  In the gauge of the box L is the Laplacian of the sites (with the mass or the fixed value which makes it positive); the box is not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivPer

namespace PivSqr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open PivAdd PivMove
open PivFun (tv Is su ev_tv nr_tv sur)
open PivRev (pos_mul)

theorem ev_cm : ∀ (n : Nat) (a b : Vc n), ev n a b = ev n b a
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show ratR.add (ratR.mul a.1 b.1) (ev n a.2 b.2) = ratR.add (ratR.mul b.1 a.1) (ev n b.2 a.2)
    rw [ev_cm n a.2 b.2, ratR.mul_comm]

theorem ev_l2 (t : Q) (n : Nat) (c a b : Vc n) : ev n c (ln n t a b) = ratR.add (ratR.mul t (ev n c a)) (ev n c b) := by
  rw [ev_cm, ev_ln, ev_cm n a c, ev_cm n b c]

/-- **one variable put in front** -/
theorem front : ∀ (n : Nat) (D : PD n), ok n D → ∀ (h : Vc n) (q : Q), Pos ratR ratO q → ∃ E : PD (n + 1), ok (n + 1) E ∧ pd (n + 1) E = ratR.mul q (pd n D) ∧
    ∀ (z : Q) (x : Vc n), S (n + 1) E (z, x) = ratR.add (ratR.mul q (ratR.mul z z)) (S n D (ln n z h x))
  | 0, _, _, _, q, hq => ⟨((q, ()), ()), ⟨hq, trivial⟩, rfl, fun z x => by
      show ratR.add (ratR.mul q (ratR.mul (ratR.add z ratR.zero) (ratR.add z ratR.zero))) ratR.zero = ratR.add (ratR.mul q (ratR.mul z z)) ratR.zero
      lib_ring⟩
  | n + 1, D, hD, h, q, hq => by
    obtain ⟨⟨r, d⟩, D2⟩ := D
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hr, hD2⟩ := hD
    have hr : Pos ratR ratO r := hr
    obtain ⟨⟨⟨q', e⟩, F⟩, f1, f2, f3⟩ := front n D2 hD2 h2 q hq
    obtain ⟨hq', hF⟩ := f1
    have hq' : Pos ratR ratO q' := hq'
    have f2 : ratR.mul q' (pd n F) = ratR.mul q (pd n D2) := f2
    have f3 : ∀ (z : Q) (x : Vc n), ratR.add (ratR.mul q' (ratR.mul (ratR.add z (ev n e x)) (ratR.add z (ev n e x)))) (S n F x) = ratR.add (ratR.mul q (ratR.mul z z)) (S n D2 (ln n z h2 x)) := f3
    obtain ⟨k, hk⟩ : ∃ k, k = ratR.add h1 (ev n d h2) := ⟨_, rfl⟩
    have hP : Pos ratR ratO (ratR.add (ratR.mul r (ratR.mul k k)) q') := pos_up q' _ hq' (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hr.1 (TwistGap.sq0 ratR ratO k)) (by lib_ring))
    have hv : ratR.mul (ratR.add (ratR.mul r (ratR.mul k k)) q') (invQ (ratR.add (ratR.mul r (ratR.mul k k)) q')) = ratR.one := mul_invQ _ hP.2
    have v0 := SphPos.inv_pos _ hP
    generalize invQ (ratR.add (ratR.mul r (ratR.mul k k)) q') = v at hv v0
    refine ⟨((ratR.add (ratR.mul r (ratR.mul k k)) q', (ratR.mul v (ratR.mul r k), ln n (ratR.mul v (ratR.mul r k)) d (ln n (ratR.mul v q') e (zc n)))), ((ratR.mul (ratR.mul r q') v, ln n (ratR.neg k) e d), F)),
      ⟨hP, pos_mul _ _ (pos_mul _ _ hr hq') v0, hF⟩, ?_, fun z x => ?_⟩
    · show ratR.mul (ratR.add (ratR.mul r (ratR.mul k k)) q') (ratR.mul (ratR.mul (ratR.mul r q') v) (pd n F)) = ratR.mul q (ratR.mul r (pd n D2))
      generalize pd n F = T at f2 ⊢
      generalize pd n D2 = T' at f2 ⊢
      have a : ratR.mul (ratR.add (ratR.mul r (ratR.mul k k)) q') (ratR.mul (ratR.mul (ratR.mul r q') v) T) = ratR.mul (ratR.mul (ratR.add (ratR.mul r (ratR.mul k k)) q') v) (ratR.mul r (ratR.mul q' T)) := by lib_ring
      rw [a, hv, f2]
      lib_ring
    · obtain ⟨X, x'⟩ := x
      show ratR.add (ratR.mul (ratR.add (ratR.mul r (ratR.mul k k)) q') (ratR.mul
          (ratR.add z (ratR.add (ratR.mul (ratR.mul v (ratR.mul r k)) X) (ev n (ln n (ratR.mul v (ratR.mul r k)) d (ln n (ratR.mul v q') e (zc n))) x')))
          (ratR.add z (ratR.add (ratR.mul (ratR.mul v (ratR.mul r k)) X) (ev n (ln n (ratR.mul v (ratR.mul r k)) d (ln n (ratR.mul v q') e (zc n))) x')))))
        (ratR.add (ratR.mul (ratR.mul (ratR.mul r q') v) (ratR.mul (ratR.add X (ev n (ln n (ratR.neg k) e d) x')) (ratR.add X (ev n (ln n (ratR.neg k) e d) x')))) (S n F x')) =
        ratR.add (ratR.mul q (ratR.mul z z)) (ratR.add (ratR.mul r (ratR.mul (ratR.add (ratR.add (ratR.mul z h1) X) (ev n d (ln n z h2 x'))) (ratR.add (ratR.add (ratR.mul z h1) X) (ev n d (ln n z h2 x'))))) (S n D2 (ln n z h2 x')))
      have a := f3 z x'
      have b := PivRev.swap r q' k v X z (ev n d x') (ev n e x') hv
      rw [ev_ln, ev_ln, ev_ln, zc_ev, ev_l2]
      generalize S n D2 (ln n z h2 x') = T at a ⊢
      generalize S n F x' = T' at a ⊢
      generalize ev n d x' = C at b ⊢
      generalize ev n e x' = G at a b ⊢
      have c : ratR.add (ratR.mul q (ratR.mul z z)) (ratR.add (ratR.mul r (ratR.mul (ratR.add (ratR.add (ratR.mul z h1) X) (ratR.add (ratR.mul z (ev n d h2)) C)) (ratR.add (ratR.add (ratR.mul z h1) X) (ratR.add (ratR.mul z (ev n d h2)) C)))) T) =
          ratR.add (ratR.mul r (ratR.mul (ratR.add X (ratR.add (ratR.mul k z) C)) (ratR.add X (ratR.add (ratR.mul k z) C)))) (ratR.add (ratR.mul q (ratR.mul z z)) T) := by
        rw [hk]
        generalize ev n d h2 = u
        lib_ring
      have g : ratR.add (ratR.mul r (ratR.mul (ratR.add X (ratR.add (ratR.mul k z) C)) (ratR.add X (ratR.add (ratR.mul k z) C)))) (ratR.add (ratR.mul q' (ratR.mul (ratR.add z G) (ratR.add z G))) T') =
          ratR.add (ratR.add (ratR.mul r (ratR.mul (ratR.add X (ratR.add (ratR.mul k z) C)) (ratR.add X (ratR.add (ratR.mul k z) C)))) (ratR.mul q' (ratR.mul (ratR.add z G) (ratR.add z G)))) T' := (ratR.add_assoc _ _ _).symm
      rw [c, ← a, g, b]
      lib_ring

/-! ## the matrix -/

/-- L x -/
def gr : (n : Nat) → PD n → Vc n → Vc n
  | 0, _, _ => ()
  | n + 1, D, x => (ratR.mul D.1.1 (ratR.add x.1 (ev n D.1.2 x.2)), ln n (ratR.mul D.1.1 (ratR.add x.1 (ev n D.1.2 x.2))) D.1.2 (gr n D.2 x.2))

theorem ln_cm (s s' t : Q) : ∀ (n : Nat) (c a b : Vc n), ln n (ratR.add (ratR.mul t s) s') c (ln n t a b) = ln n t (ln n s c a) (ln n s' c b)
  | 0, _, _, _ => rfl
  | n + 1, c, a, b => by
    show (ratR.add (ratR.mul (ratR.add (ratR.mul t s) s') c.1) (ratR.add (ratR.mul t a.1) b.1), ln n (ratR.add (ratR.mul t s) s') c.2 (ln n t a.2 b.2)) =
      (ratR.add (ratR.mul t (ratR.add (ratR.mul s c.1) a.1)) (ratR.add (ratR.mul s' c.1) b.1), ln n t (ln n s c.2 a.2) (ln n s' c.2 b.2))
    rw [ln_cm s s' t n c.2 a.2 b.2]
    refine congrArg (fun z => (z, ln n t (ln n s c.2 a.2) (ln n s' c.2 b.2))) ?_
    lib_ring

/-- t c + (− t c + b) = b -/
theorem ln_un (t : Q) : ∀ (n : Nat) (c b : Vc n), ln n t c (ln n (ratR.neg t) c b) = b
  | 0, _, _ => rfl
  | n + 1, c, b => by
    show (ratR.add (ratR.mul t c.1) (ratR.add (ratR.mul (ratR.neg t) c.1) b.1), ln n t c.2 (ln n (ratR.neg t) c.2 b.2)) = b
    rw [ln_un t n c.2 b.2]
    have e : ratR.add (ratR.mul t c.1) (ratR.add (ratR.mul (ratR.neg t) c.1) b.1) = b.1 := by lib_ring
    rw [e]
    rfl

/-- z (p c) + b = (p z) c + b -/
theorem ln_sc (p z : Q) : ∀ (n : Nat) (c b : Vc n), ln n z (ln n p c (zc n)) b = ln n (ratR.mul p z) c b
  | 0, _, _ => rfl
  | n + 1, c, b => by
    show (ratR.add (ratR.mul z (ratR.add (ratR.mul p c.1) ratR.zero)) b.1, ln n z (ln n p c.2 (zc n)) b.2) = (ratR.add (ratR.mul (ratR.mul p z) c.1) b.1, ln n (ratR.mul p z) c.2 b.2)
    rw [ln_sc p z n c.2 b.2]
    refine congrArg (fun y => (y, ln n (ratR.mul p z) c.2 b.2)) ?_
    lib_ring

theorem gr_ln (t : Q) : ∀ (n : Nat) (D : PD n) (a b : Vc n), gr n D (ln n t a b) = ln n t (gr n D a) (gr n D b)
  | 0, _, _, _ => rfl
  | n + 1, D, a, b => by
    have e : ratR.mul D.1.1 (ratR.add (ratR.add (ratR.mul t a.1) b.1) (ev n D.1.2 (ln n t a.2 b.2))) =
        ratR.add (ratR.mul t (ratR.mul D.1.1 (ratR.add a.1 (ev n D.1.2 a.2)))) (ratR.mul D.1.1 (ratR.add b.1 (ev n D.1.2 b.2))) := by
      rw [ev_l2]
      generalize ev n D.1.2 a.2 = u
      generalize ev n D.1.2 b.2 = v
      lib_ring
    show (ratR.mul D.1.1 (ratR.add (ratR.add (ratR.mul t a.1) b.1) (ev n D.1.2 (ln n t a.2 b.2))), ln n (ratR.mul D.1.1 (ratR.add (ratR.add (ratR.mul t a.1) b.1) (ev n D.1.2 (ln n t a.2 b.2)))) D.1.2 (gr n D.2 (ln n t a.2 b.2))) =
      (ratR.add (ratR.mul t (ratR.mul D.1.1 (ratR.add a.1 (ev n D.1.2 a.2)))) (ratR.mul D.1.1 (ratR.add b.1 (ev n D.1.2 b.2))),
        ln n t (ln n (ratR.mul D.1.1 (ratR.add a.1 (ev n D.1.2 a.2))) D.1.2 (gr n D.2 a.2)) (ln n (ratR.mul D.1.1 (ratR.add b.1 (ev n D.1.2 b.2))) D.1.2 (gr n D.2 b.2)))
    rw [e, gr_ln t n D.2 a.2 b.2, ln_cm]

/-- **L is onto** -/
theorem onto : ∀ (n : Nat) (D : PD n), ok n D → ∀ y, ∃ x, gr n D x = y
  | 0, _, _, _ => ⟨(), rfl⟩
  | n + 1, D, h, y => by
    obtain ⟨x2, hx⟩ := onto n D.2 h.2 (ln n (ratR.neg y.1) D.1.2 y.2)
    have i : ratR.mul D.1.1 (invQ D.1.1) = ratR.one := mul_invQ _ h.1.2
    refine ⟨(ratR.add (ratR.mul (invQ D.1.1) y.1) (ratR.neg (ev n D.1.2 x2)), x2), ?_⟩
    show (ratR.mul D.1.1 (ratR.add (ratR.add (ratR.mul (invQ D.1.1) y.1) (ratR.neg (ev n D.1.2 x2))) (ev n D.1.2 x2)), ln n (ratR.mul D.1.1 (ratR.add (ratR.add (ratR.mul (invQ D.1.1) y.1) (ratR.neg (ev n D.1.2 x2))) (ev n D.1.2 x2))) D.1.2 (gr n D.2 x2)) = y
    have e : ratR.mul D.1.1 (ratR.add (ratR.add (ratR.mul (invQ D.1.1) y.1) (ratR.neg (ev n D.1.2 x2))) (ev n D.1.2 x2)) = y.1 := by
      generalize ev n D.1.2 x2 = u
      generalize invQ D.1.1 = v at i ⊢
      have a : ratR.mul D.1.1 (ratR.add (ratR.add (ratR.mul v y.1) (ratR.neg u)) u) = ratR.mul (ratR.mul D.1.1 v) y.1 := by lib_ring
      rw [a, i, ratR.one_mul]
    rw [e, hx, ln_un]
    rfl

/-- no shift -/
def zs : (n : Nat) → Sh n
  | 0 => ()
  | n + 1 => (zc n, zs n)

theorem ap_zs : ∀ (n : Nat) (x : Vc n), ap n (zs n) x = x
  | 0, _ => rfl
  | n + 1, x => by
    show (ratR.add x.1 (ev n (zc n) x.2), ap n (zs n) x.2) = x
    rw [zc_ev, ap_zs n x.2]
    have e : ratR.add x.1 ratR.zero = x.1 := by lib_ring
    rw [e]
    rfl

/-- **the pivots of |L x|²** -/
theorem sqr : ∀ (n : Nat) (D : PD n), ok n D → ∃ E : PD n, ok n E ∧ pd n E = ratR.mul (pd n D) (pd n D) ∧ ∀ x, S n E x = nr n (gr n D x)
  | 0, _, _ => ⟨(), trivial, by
      show ratR.one = ratR.mul ratR.one ratR.one
      lib_ring, fun _ => rfl⟩
  | n + 1, D, h => by
    obtain ⟨E2, a1, a2, a3⟩ := sqr n D.2 h.2
    obtain ⟨w, hw⟩ := onto n D.2 h.2 (ln n D.1.1 D.1.2 (zc n))
    obtain ⟨E, b1, b2, b3⟩ := front n E2 a1 w (ratR.mul D.1.1 D.1.1) (pos_mul _ _ h.1 h.1)
    obtain ⟨U, hU⟩ : ∃ U : Sh (n + 1), U = (D.1.2, zs n) := ⟨_, rfl⟩
    refine ⟨mv (n + 1) U E, mv_ok (n + 1) U E b1, ?_, fun x => ?_⟩
    · rw [mv_p, b2, a2]
      show ratR.mul (ratR.mul D.1.1 D.1.1) (ratR.mul (pd n D.2) (pd n D.2)) = ratR.mul (ratR.mul D.1.1 (pd n D.2)) (ratR.mul D.1.1 (pd n D.2))
      generalize pd n D.2 = T
      lib_ring
    · rw [mv_s, hU]
      show S (n + 1) E (ratR.add x.1 (ev n D.1.2 x.2), ap n (zs n) x.2) = ratR.add (ratR.mul (ratR.mul D.1.1 (ratR.add x.1 (ev n D.1.2 x.2))) (ratR.mul D.1.1 (ratR.add x.1 (ev n D.1.2 x.2)))) (nr n (ln n (ratR.mul D.1.1 (ratR.add x.1 (ev n D.1.2 x.2))) D.1.2 (gr n D.2 x.2)))
      rw [ap_zs, b3, a3, gr_ln, hw, ln_sc]
      generalize ratR.add x.1 (ev n D.1.2 x.2) = z
      generalize nr n (ln n (ratR.mul D.1.1 z) D.1.2 (gr n D.2 x.2)) = T
      lib_ring

/-! ## functions -/

/-- **the polar form** -/
theorem pol : ∀ (n : Nat) (D : PD n) (x y : Vc n), S n D (ln n ratR.one x y) = ratR.add (ratR.add (S n D x) (S n D y)) (ratR.mul (ratR.add ratR.one ratR.one) (ev n (gr n D x) y))
  | 0, _, _, _ => by
    show ratR.zero = ratR.add (ratR.add ratR.zero ratR.zero) (ratR.mul (ratR.add ratR.one ratR.one) ratR.zero)
    lib_ring
  | n + 1, D, x, y => by
    show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.add (ratR.mul ratR.one x.1) y.1) (ev n D.1.2 (ln n ratR.one x.2 y.2))) (ratR.add (ratR.add (ratR.mul ratR.one x.1) y.1) (ev n D.1.2 (ln n ratR.one x.2 y.2))))) (S n D.2 (ln n ratR.one x.2 y.2)) =
      ratR.add (ratR.add (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add x.1 (ev n D.1.2 x.2)) (ratR.add x.1 (ev n D.1.2 x.2)))) (S n D.2 x.2)) (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add y.1 (ev n D.1.2 y.2)) (ratR.add y.1 (ev n D.1.2 y.2)))) (S n D.2 y.2)))
        (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (ratR.mul D.1.1 (ratR.add x.1 (ev n D.1.2 x.2))) y.1) (ev n (ln n (ratR.mul D.1.1 (ratR.add x.1 (ev n D.1.2 x.2))) D.1.2 (gr n D.2 x.2)) y.2)))
    rw [pol n D.2 x.2 y.2, ev_l2, ev_ln]
    generalize ev n D.1.2 x.2 = a
    generalize ev n D.1.2 y.2 = b
    generalize S n D.2 x.2 = c
    generalize S n D.2 y.2 = d
    generalize ev n (gr n D.2 x.2) y.2 = e
    lib_ring

theorem ev_nr : ∀ (n : Nat) (x : Vc n), ev n x x = nr n x
  | 0, _ => rfl
  | n + 1, x => congrArg (ratR.add (ratR.mul x.1 x.1)) (ev_nr n x.2)

theorem tv_add : ∀ (n : Nat) (f g : Nat → Q), tv n (fun i => ratR.add (f i) (g i)) = ln n ratR.one (tv n f) (tv n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show (ratR.add (f n) (g n), tv n (fun i => ratR.add (f i) (g i))) = (ratR.add (ratR.mul ratR.one (f n)) (g n), ln n ratR.one (tv n f) (tv n g))
    rw [tv_add n f g, ratR.one_mul]

theorem hlf (a b : Q) (h : ratR.mul (ratR.add ratR.one ratR.one) a = ratR.mul (ratR.add ratR.one ratR.one) b) : a = b := by
  have p : Pos ratR ratO (ratR.add ratR.one ratR.one) := pos_up ratR.one _ ⟨GaussPos.one_nn ratR ratO, HaarGenS.one_ne⟩ (of_cert ratR ratO _ _ _ (GaussPos.one_nn ratR ratO) (by lib_ring))
  have i : ratR.mul (ratR.add ratR.one ratR.one) (invQ (ratR.add ratR.one ratR.one)) = ratR.one := mul_invQ _ p.2
  generalize invQ (ratR.add ratR.one ratR.one) = v at i
  have e : ∀ x, ratR.mul v (ratR.mul (ratR.add ratR.one ratR.one) x) = x := fun x => by
    have q : ratR.mul v (ratR.mul (ratR.add ratR.one ratR.one) x) = ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) v) x := by lib_ring
    rw [q, i, ratR.one_mul]
  exact (e a).symm.trans ((congrArg (ratR.mul v) h).trans (e b))

/-- **the pivots of |L f|²** -/
theorem lap (n : Nat) (D E : PD n) (F : (Nat → Q) → Q) (L : (Nat → Q) → Nat → Q) (hF : ∀ f, F f = su n (fun i => ratR.mul (L f i) (f i)))
    (ha : ∀ f g : Nat → Q, ∀ i, i < n → L (fun j => ratR.add (f j) (g j)) i = ratR.add (L f i) (L g i)) (hs : ∀ f g : Nat → Q, su n (fun i => ratR.mul (L f i) (g i)) = su n (fun i => ratR.mul (L g i) (f i)))
    (hD : Is n D F) (hE : Is n E (fun f => su n (fun i => ratR.mul (L f i) (L f i)))) : pd n E = ratR.mul (pd n D) (pd n D) := by
  have k : ∀ f g : Nat → Q, ev n (gr n D (tv n f)) (tv n g) = ev n (tv n (L f)) (tv n g) := fun f g => by
    refine hlf _ _ ?_
    have a := pol n D (tv n f) (tv n g)
    rw [← tv_add, hD.2, hD.2, hD.2, hF, hF, hF, ModeSum.su_ext n (fun i => ratR.mul (L (fun j => ratR.add (f j) (g j)) i) (ratR.add (f i) (g i)))
      (fun i => ratR.add (ratR.add (ratR.mul (L f i) (f i)) (ratR.mul (L g i) (g i))) (ratR.add (ratR.mul (L f i) (g i)) (ratR.mul (L g i) (f i)))) (fun i hi => by
        rw [ha f g i hi]
        lib_ring), ModeSum.su_add, ModeSum.su_add, ModeSum.su_add, ← hs f g] at a
    rw [ev_tv]
    generalize su n (fun i => ratR.mul (L f i) (f i)) = x at a
    generalize su n (fun i => ratR.mul (L g i) (g i)) = y at a
    generalize su n (fun i => ratR.mul (L f i) (g i)) = z at a ⊢
    generalize ratR.mul (ratR.add ratR.one ratR.one) (ev n (gr n D (tv n f)) (tv n g)) = t at a ⊢
    have b := congrArg (fun s => ratR.add s (ratR.neg (ratR.add x y))) a
    have c1 : ratR.add (ratR.add (ratR.add x y) t) (ratR.neg (ratR.add x y)) = t := by lib_ring
    have c2 : ratR.add (ratR.add (ratR.add x y) (ratR.add z z)) (ratR.neg (ratR.add x y)) = ratR.mul (ratR.add ratR.one ratR.one) z := by lib_ring
    exact c1.symm.trans (b.symm.trans c2)
  have k' : ∀ (f : Nat → Q) (y : Vc n), ev n (gr n D (tv n f)) y = ev n (tv n (L f)) y := fun f y => by
    rw [← sur n y]
    exact k f _
  obtain ⟨E', e1, e2, e3⟩ := sqr n D hD.1
  refine (PivCat.uniq n E E' _ (fun f => su n (fun i => ratR.mul (L f i) (L f i))) hE ⟨e1, fun f => ?_⟩ (fun _ => rfl)).trans e2
  rw [e3, ← ev_nr, k' f, ev_cm, k' f, ev_nr, nr_tv]

end PivSqr
#print axioms PivSqr.ev_cm
#print axioms PivSqr.ev_l2
#print axioms PivSqr.front
#print axioms PivSqr.ln_cm
#print axioms PivSqr.ln_un
#print axioms PivSqr.ln_sc
#print axioms PivSqr.gr_ln
#print axioms PivSqr.onto
#print axioms PivSqr.ap_zs
#print axioms PivSqr.sqr
#print axioms PivSqr.pol
#print axioms PivSqr.ev_nr
#print axioms PivSqr.tv_add
#print axioms PivSqr.hlf
#print axioms PivSqr.lap
