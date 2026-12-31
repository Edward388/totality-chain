/-
  ym/GaugePiv — T45, CL1-b3 (Band0, region of BandP, step 47m-15o): the pivots of a gauge-fixed form.
  The links are numbered so that 0, …, a − 1 are the links of a tree (each with its outer site) and a, …, a + b − 1 the others; φ are the values at the sites
  except the root, B the values on the links off the tree, and A = B + dφ is a triangular change of variables M.
    sol      a positive form ⟨φ, L φ⟩ makes L φ = w solvable
    sqx      a form with the values |L φ|² exists and has the product (∏ p(L))²
    tri      a triangular change of variables leaves the product unchanged
    gauge    if F(M (φ, B)) = G(B) + |L φ + K B|², then **∏ p(F) = (∏ p(L))² · ∏ p(G)**
  HYPOTHESIS of gauge: the identity itself; on the box it should be |curl A|² + |d*A|² = |curl B|² + |Δφ + d*B|², with the value at the root and the constant
  fields treated apart.  That is not proved here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivSqr

namespace GaugePiv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open PivAdd PivMove
open PivFun (tv tv_ext Is su ev_tv nr_tv sur fe ms mf ap_tv)
open ModeSum (su_ext su_add su_mul su_swap)
open BoxPiv (pick pick_t pick_f fin)
open PivCat (mx sb_ad)
open PivSqr

/-- the matrix l on n variables -/
def Lm (n : Nat) (l : Nat → Nat → Q) (f : Nat → Q) (i : Nat) : Q := su n (fun j => ratR.mul (l i j) (f j))

section
variable (n : Nat) (l : Nat → Nat → Q) (ls : ∀ i j, i < n → j < n → l i j = l j i) (D : PD n) (hD : Is n D (fun f => su n (fun i => ratR.mul (Lm n l f i) (f i))))

include ls in
theorem lm_s (f g : Nat → Q) : su n (fun i => ratR.mul (Lm n l f i) (g i)) = su n (fun i => ratR.mul (Lm n l g i) (f i)) := by
  have e : ∀ f g : Nat → Q, su n (fun i => ratR.mul (Lm n l f i) (g i)) = su n (fun i => su n (fun j => ratR.mul (l i j) (ratR.mul (f j) (g i)))) := fun f g =>
    su_ext n _ _ (fun i _ => by
      rw [ratR.mul_comm]
      unfold Lm
      rw [← su_mul]
      exact su_ext n _ _ (fun j _ => by lib_ring))
  rw [e, e, su_swap]
  refine su_ext n _ _ (fun i hi => su_ext n _ _ (fun j hj => ?_))
  show ratR.mul (l j i) (ratR.mul (f i) (g j)) = ratR.mul (l i j) (ratR.mul (g j) (f i))
  rw [ls j i hj hi, ratR.mul_comm (f i)]

theorem lm_a (f g : Nat → Q) (i : Nat) : Lm n l (fun j => ratR.add (f j) (g j)) i = ratR.add (Lm n l f i) (Lm n l g i) := by
  unfold Lm
  rw [← su_add]
  exact su_ext n _ _ (fun j _ => by
    dsimp only
    lib_ring)

include ls hD in
/-- the recursion of ym/PivSqr is the matrix -/
theorem gr_l (f : Nat → Q) (y : Vc n) : ev n (gr n D (tv n f)) y = ev n (tv n (Lm n l f)) y := by
  rw [← sur n y]
  generalize fe n y = g
  refine hlf _ _ ?_
  have a := pol n D (tv n f) (tv n g)
  rw [← tv_add, hD.2, hD.2, hD.2] at a
  dsimp only at a
  rw [su_ext n (fun i => ratR.mul (Lm n l (fun j => ratR.add (f j) (g j)) i) (ratR.add (f i) (g i)))
    (fun i => ratR.add (ratR.add (ratR.mul (Lm n l f i) (f i)) (ratR.mul (Lm n l g i) (g i))) (ratR.add (ratR.mul (Lm n l f i) (g i)) (ratR.mul (Lm n l g i) (f i)))) (fun i _ => by
      rw [lm_a]
      lib_ring), su_add, su_add, su_add, ← lm_s n l ls f g] at a
  rw [ev_tv]
  generalize su n (fun i => ratR.mul (Lm n l f i) (f i)) = x at a
  generalize su n (fun i => ratR.mul (Lm n l g i) (g i)) = z at a
  generalize su n (fun i => ratR.mul (Lm n l f i) (g i)) = w at a ⊢
  generalize ratR.mul (ratR.add ratR.one ratR.one) (ev n (gr n D (tv n f)) (tv n g)) = t at a ⊢
  have b := congrArg (fun s => ratR.add s (ratR.neg (ratR.add x z))) a
  have c1 : ratR.add (ratR.add (ratR.add x z) t) (ratR.neg (ratR.add x z)) = t := by lib_ring
  have c2 : ratR.add (ratR.add (ratR.add x z) (ratR.add w w)) (ratR.neg (ratR.add x z)) = ratR.mul (ratR.add ratR.one ratR.one) w := by lib_ring
  exact c1.symm.trans (b.symm.trans c2)

include ls hD in
/-- **the pivots of |L f|²** -/
theorem sqx : ∃ E : PD n, Is n E (fun f => su n (fun i => ratR.mul (Lm n l f i) (Lm n l f i))) ∧ pd n E = ratR.mul (pd n D) (pd n D) := by
  obtain ⟨E, e1, e2, e3⟩ := sqr n D hD.1
  refine ⟨E, ⟨e1, fun f => ?_⟩, e2⟩
  rw [e3, ← ev_nr, gr_l n l ls D hD f, ev_cm, gr_l n l ls D hD f, ev_nr, nr_tv]

include ls hD in
/-- **L f = w has a solution** -/
theorem sol (w : Nat → Q) : ∃ f : Nat → Q, ∀ i, i < n → Lm n l f i = w i := by
  obtain ⟨x, hx⟩ := onto n D hD.1 (tv n w)
  refine ⟨fe n x, fun i hi => ?_⟩
  obtain ⟨c, hc⟩ := PivPer.unit n i hi
  have a := gr_l n l ls D hD (fe n x) c
  rw [sur, hx, ev_cm, hc, ev_cm, hc] at a
  exact a.symm
end

/-- **a triangular change of variables** -/
theorem tri (n : Nat) (D : PD n) (F : (Nat → Q) → Q) (hD : Is n D F) (M : Nat → Nat → Q) : ∃ E : PD n, Is n E (fun f => F (mf M f)) ∧ pd n E = pd n D :=
  ⟨mv n (ms M n) D, ⟨mv_ok n (ms M n) D hD.1, fun f => by rw [mv_s, ap_tv, hD.2]⟩, mv_p n (ms M n) D⟩

section
variable (a b : Nat)

/-- the sites behind the links -/
def rt (i : Nat) : Nat := pick (b + i) (i - a) (Nat.decLt i a)

theorem rt_1 (i : Nat) (h : i < a) : rt a b i = b + i := pick_t _ _ h _
theorem rt_2 (j : Nat) : rt a b (a + j) = j := (pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right a j)) _).trans (sb_ad a j)

theorem cas (i : Nat) (h : i < b + a) : i < a ∨ ∃ j, i = a + j ∧ j < b := by
  cases Nat.lt_or_ge i a with
  | inl l => exact Or.inl l
  | inr l =>
    have e : a + (i - a) = i := LibNatSub.add_sub_of_le l
    refine Or.inr ⟨i - a, e.symm, ?_⟩
    rw [← e, Nat.add_comm b a] at h
    exact Nat.lt_of_add_lt_add_left h

theorem rt_m (i : Nat) (h : i < b + a) : rt a b i < b + a := by
  cases cas a b i h with
  | inl l =>
    rw [rt_1 a b i l]
    exact Nat.add_lt_add_left l b
  | inr l =>
    obtain ⟨j, e, hj⟩ := l
    rw [e, rt_2]
    exact Nat.lt_of_lt_of_le hj (Nat.le_add_right b a)

theorem rt_i (i j : Nat) (hi : i < b + a) (hj : j < b + a) (h : rt a b i = rt a b j) : i = j := by
  have no : ∀ x y, y < b → b + x = y → False := fun x y hy e => by
    rw [← e] at hy
    exact Nat.not_lt_of_ge (Nat.le_add_right b x) hy
  cases cas a b i hi with
  | inl l =>
    cases cas a b j hj with
    | inl l' =>
      rw [rt_1 a b i l, rt_1 a b j l'] at h
      exact (sb_ad b i).symm.trans ((congrArg (fun z => z - b) h).trans (sb_ad b j))
    | inr l' =>
      obtain ⟨j', e, hj'⟩ := l'
      rw [e, rt_1 a b i l, rt_2] at h
      exact absurd h (no i j' hj')
  | inr l =>
    obtain ⟨i', e, hi'⟩ := l
    cases cas a b j hj with
    | inl l' =>
      rw [e, rt_1 a b j l', rt_2] at h
      exact absurd h.symm (no j i' hi')
    | inr l' =>
      obtain ⟨j', e', _⟩ := l'
      rw [e, e', rt_2, rt_2] at h
      rw [e, e', h]

/-- **the gauge-fixed form** -/
theorem gauge (l : Nat → Nat → Q) (ls : ∀ i j, i < a → j < a → l i j = l j i) (DL : PD a) (hL : Is a DL (fun f => su a (fun i => ratR.mul (Lm a l f i) (f i)))) (D2 : PD b) (G : (Nat → Q) → Q)
    (hG : Is b D2 G) (D : PD (b + a)) (F : (Nat → Q) → Q) (hD : Is (b + a) D F) (M K : Nat → Nat → Q)
    (h : ∀ f : Nat → Q, F (mf M f) = ratR.add (G (fun j => f (a + j))) (su a (fun i => ratR.mul (ratR.add (Lm a l f i) (su b (fun j => ratR.mul (K i j) (f (a + j))))) (ratR.add (Lm a l f i) (su b (fun j => ratR.mul (K i j) (f (a + j)))))))) :
    pd (b + a) D = ratR.mul (ratR.mul (pd a DL) (pd a DL)) (pd b D2) := by
  obtain ⟨E1, a1, a2⟩ := tri (b + a) D F hD M
  obtain ⟨E2, b1, b2, b3⟩ := PivPer.all (b + a) (rt a b) (rt_m a b) (rt_i a b) E1 a1.1
  obtain ⟨D1, c1, c2⟩ := sqx a l ls DL hL
  obtain ⟨k, hk⟩ := fin (fun _ => ratR.zero) (fun j g => ∀ i, i < a → Lm a l g i = K i j) b (fun j _ => sol a l ls DL hL (fun i => K i j))
  rw [← a2, ← b3, ← c2]
  refine PivCat.cat_eq a b (fun i j => k j i) D1 D2 E2 _ G (fun f => F (mf M (fun i => f (rt a b i)))) c1 hG ⟨b1, fun f => (b2 f).trans (a1.2 _)⟩ (fun f => ?_)
  rw [h]
  have g : G (fun j => f (rt a b (a + j))) = G f := by
    rw [← hG.2, ← hG.2]
    exact congrArg (S b D2) (tv_ext b _ _ (fun j _ => congrArg f (rt_2 a b j)))
  have q : ∀ i, i < a → ratR.add (Lm a l (fun i => f (rt a b i)) i) (su b (fun j => ratR.mul (K i j) (f (rt a b (a + j))))) = Lm a l (mx b (fun i j => k j i) f) i := fun i hi => by
    have s1 : Lm a l (fun i => f (rt a b i)) i = Lm a l (fun i => f (b + i)) i := su_ext a _ _ (fun j hj => congrArg (fun z => ratR.mul (l i j) (f z)) (rt_1 a b j hj))
    have s2 : su b (fun j => ratR.mul (K i j) (f (rt a b (a + j)))) = Lm a l (fun i => su b (fun j => ratR.mul (k j i) (f j))) i := by
      unfold Lm
      rw [su_ext a (fun j => ratR.mul (l i j) (su b (fun j' => ratR.mul (k j' j) (f j')))) (fun j => su b (fun j' => ratR.mul (l i j) (ratR.mul (k j' j) (f j')))) (fun j _ => (su_mul _ _ _).symm), su_swap]
      refine su_ext b _ _ (fun j hj => ?_)
      rw [rt_2, ← hk j hj i hi, ratR.mul_comm]
      unfold Lm
      rw [← su_mul]
      exact su_ext a _ _ (fun j' _ => by lib_ring)
    rw [s1, s2, ← lm_a]
    rfl
  rw [g, su_ext a _ (fun i => ratR.mul (Lm a l (mx b (fun i j => k j i) f) i) (Lm a l (mx b (fun i j => k j i) f) i)) (fun i hi => by rw [q i hi])]
  exact ratR.add_comm _ _
end

end GaugePiv
#print axioms GaugePiv.lm_s
#print axioms GaugePiv.lm_a
#print axioms GaugePiv.gr_l
#print axioms GaugePiv.sqx
#print axioms GaugePiv.sol
#print axioms GaugePiv.tri
#print axioms GaugePiv.rt_1
#print axioms GaugePiv.rt_2
#print axioms GaugePiv.cas
#print axioms GaugePiv.rt_m
#print axioms GaugePiv.rt_i
#print axioms GaugePiv.gauge
