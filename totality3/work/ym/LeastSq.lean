/-
  ym/LeastSq — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route b, part 1): the terms of first order of a sum of
  squares are removed by moving the centre.
  For finitely many vectors g_1, …, g_n of numbers over a list S, with ip f g = Σ_{a ∈ S} f(a) g(a) and cb l y = Σ y_i g_i:
    proj     for every u there are numbers c with u − cb l c orthogonal to all g_i (no independence of the g_i is assumed)
    centre   **there is c with |cb l y + u|² = |cb l (y + c)|² + |u − cb l c|² for all y, and |cb l c|² + |u − cb l c|² = |u|²**, so the
             moved part and the rest are both at most |u|²
  The numbers c themselves are not bounded: that needs a lower bound of the form, that is a gap.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FarkasQ
import ym.CellLoss
import lib.SqrtLip
import ym.GaugeAct

namespace LeastSq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open GaussSum (sm)
open CellLoss (sm_sc sm_ad sm_cg)

/-- the numbers t, c 0, c 1, … -/
def cn (t : Q) (c : Nat → Q) : Nat → Q
  | 0 => t
  | n + 1 => c n

section
variable {A : Type} (S : List A)

/-- the product of two vectors -/
def ip (f g : A → Q) : Q := sm ratR (fun a => ratR.mul (f a) (g a)) S

/-- the sum of the vectors with the numbers c -/
def cb : List (A → Q) → (Nat → Q) → A → Q
  | [], _, _ => ratR.zero
  | g :: l, c, a => ratR.add (ratR.mul (c 0) (g a)) (cb l (fun n => c (n + 1)) a)

theorem cb_li (k : Q) : ∀ (l : List (A → Q)) (c d : Nat → Q) (a : A), cb l (fun n => ratR.add (c n) (ratR.mul k (d n))) a = ratR.add (cb l c a) (ratR.mul k (cb l d a))
  | [], _, _, _ => by
    show ratR.zero = ratR.add ratR.zero (ratR.mul k ratR.zero)
    lib_ring
  | g :: l, c, d, a => by
    show ratR.add (ratR.mul (ratR.add (c 0) (ratR.mul k (d 0))) (g a)) (cb l (fun n => ratR.add (c (n + 1)) (ratR.mul k (d (n + 1)))) a) =
      ratR.add (ratR.add (ratR.mul (c 0) (g a)) (cb l (fun n => c (n + 1)) a)) (ratR.mul k (ratR.add (ratR.mul (d 0) (g a)) (cb l (fun n => d (n + 1)) a)))
    rw [cb_li k l (fun n => c (n + 1)) (fun n => d (n + 1)) a]
    generalize cb l (fun n => c (n + 1)) a = x
    generalize cb l (fun n => d (n + 1)) a = y
    lib_ring

/-- the product is linear in the second vector -/
theorem ip_li (w f g : A → Q) (k : Q) (h : A → Q) (e : ∀ a, h a = ratR.add (f a) (ratR.mul k (g a))) : ip S w h = ratR.add (ip S w f) (ratR.mul k (ip S w g)) := by
  unfold ip
  rw [← sm_sc, ← sm_ad]
  exact sm_cg ratR _ _ (fun a => by rw [e a]; lib_ring) S

theorem ip_sy (f g : A → Q) : ip S f g = ip S g f := sm_cg ratR _ _ (fun a => ratR.mul_comm _ _) S

/-- orthogonal to the vectors, orthogonal to their sums -/
theorem ip_cb (w : A → Q) : ∀ (l : List (A → Q)) (c : Nat → Q), (∀ g, g ∈ l → ip S w g = ratR.zero) → ip S w (cb l c) = ratR.zero
  | [], c, _ => by
    have h := ip_li S w (cb [] c) (cb [] c) (ratR.neg ratR.one) (cb [] c) (fun a => by
      show ratR.zero = ratR.add ratR.zero (ratR.mul (ratR.neg ratR.one) ratR.zero)
      lib_ring)
    rw [h]
    generalize ip S w (cb [] c) = x
    lib_ring
  | g :: l, c, h => by
    have h1 := ip_cb w l (fun n => c (n + 1)) (fun f hf => h f (List.Mem.tail _ hf))
    have h2 := ip_li S w (cb l (fun n => c (n + 1))) g (c 0) (cb (g :: l) c) (fun a => ratR.add_comm _ _)
    rw [h2, h1, h g (List.Mem.head _)]
    lib_ring

/-- the rest -/
def rs (u : A → Q) (l : List (A → Q)) (c : Nat → Q) (a : A) : Q := ratR.add (u a) (ratR.mul (ratR.neg ratR.one) (cb l c a))

/-- **the projection** -/
theorem proj : ∀ (l : List (A → Q)) (u : A → Q), ∃ c, ∀ g, g ∈ l → ip S (rs u l c) g = ratR.zero
  | [], _ => ⟨fun _ => ratR.zero, fun _ h => nomatch h⟩
  | g :: l, u => by
    obtain ⟨p, hp⟩ := proj l g
    obtain ⟨q, hq⟩ := proj l u
    -- g = g' + (a sum of the vectors of l)
    have dec : ∀ w : A → Q, (∀ f, f ∈ l → ip S w f = ratR.zero) → ip S w g = ip S w (rs g l p) := fun w hw => by
      have e := ip_li S w (rs g l p) (cb l p) ratR.one g (fun a => by
        unfold rs
        generalize cb l p a = x
        lib_ring)
      rw [e, ip_cb S w l p hw]
      lib_ring
    cases LibSqrtLip.decQ (ip S (rs g l p) (rs g l p)) ratR.zero with
    | isTrue z =>
      refine ⟨cn ratR.zero q, fun f hf => ?_⟩
      have e : ∀ a, rs u (g :: l) (cn ratR.zero q) a = rs u l q a := fun a => by
        show ratR.add (u a) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul ratR.zero (g a)) (cb l q a))) = ratR.add (u a) (ratR.mul (ratR.neg ratR.one) (cb l q a))
        generalize cb l q a = x
        lib_ring
      have e' : ip S (rs u (g :: l) (cn ratR.zero q)) f = ip S (rs u l q) f := sm_cg ratR _ _ (fun a => by rw [e a]) S
      rw [e']
      cases hf with
      | tail _ hf => exact hq f hf
      | head =>
        rw [dec _ hq]
        have n := FarkasQ.zero_sq (rs g l p) S z
        refine (GaugeAct.sm_cgm _ (fun a => ratR.mul ratR.zero (rs u l q a)) S (fun a ha => ?_)).trans ?_
        · rw [n a ha]
          exact ratR.mul_comm _ _
        · rw [sm_sc]
          generalize sm ratR (rs u l q) S = x
          lib_ring
    | isFalse z =>
      have i : ratR.mul (ip S (rs g l p) (rs g l p)) (invQ (ip S (rs g l p) (rs g l p))) = ratR.one := mul_invQ _ z
      generalize hj : invQ (ip S (rs g l p) (rs g l p)) = j at i
      generalize ht : ratR.mul (ip S (rs u l q) (rs g l p)) j = t
      refine ⟨cn t (fun n => ratR.add (q n) (ratR.mul (ratR.neg t) (p n))), fun f hf => ?_⟩
      have e : ∀ a, rs u (g :: l) (cn t (fun n => ratR.add (q n) (ratR.mul (ratR.neg t) (p n)))) a = ratR.add (rs u l q a) (ratR.mul (ratR.neg t) (rs g l p a)) := fun a => by
        show ratR.add (u a) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul t (g a)) (cb l (fun n => ratR.add (q n) (ratR.mul (ratR.neg t) (p n))) a))) =
          ratR.add (ratR.add (u a) (ratR.mul (ratR.neg ratR.one) (cb l q a))) (ratR.mul (ratR.neg t) (ratR.add (g a) (ratR.mul (ratR.neg ratR.one) (cb l p a))))
        rw [cb_li]
        generalize cb l q a = x
        generalize cb l p a = y
        lib_ring
      have o : ∀ f, ip S (rs u (g :: l) (cn t (fun n => ratR.add (q n) (ratR.mul (ratR.neg t) (p n))))) f = ratR.add (ip S (rs u l q) f) (ratR.mul (ratR.neg t) (ip S (rs g l p) f)) := fun f => by
        rw [ip_sy S _ f, ip_sy S (rs u l q) f, ip_sy S (rs g l p) f]
        exact ip_li S f _ _ _ _ e
      have ol : ∀ f, f ∈ l → ip S (rs u (g :: l) (cn t (fun n => ratR.add (q n) (ratR.mul (ratR.neg t) (p n))))) f = ratR.zero := fun f hf => by
        rw [o f, hq f hf, hp f hf]
        lib_ring
      cases hf with
      | tail _ hf => exact ol f hf
      | head =>
        rw [dec _ ol, o, ← ht]
        generalize ip S (rs g l p) (rs g l p) = x at i
        generalize ip S (rs u l q) (rs g l p) = y
        have k : ratR.add y (ratR.mul (ratR.neg (ratR.mul y j)) x) = ratR.add y (ratR.mul (ratR.neg y) (ratR.mul x j)) := by lib_ring
        rw [k, i]
        lib_ring

/-- the square of a sum with an orthogonal vector -/
theorem pyth (f w h : A → Q) (k : Q) (hk : ratR.mul k k = ratR.one) (e : ∀ a, h a = ratR.add (f a) (ratR.mul k (w a))) (o : ip S w f = ratR.zero) :
    ip S h h = ratR.add (ip S f f) (ip S w w) := by
  have o' : ip S f w = ratR.zero := (ip_sy S f w).trans o
  rw [ip_li S h f w k h e, ip_sy S h f, ip_sy S h w, ip_li S f f w k h e, ip_li S w f w k h e, o, o']
  have r : ratR.add (ratR.add (ip S f f) (ratR.mul k ratR.zero)) (ratR.mul k (ratR.add ratR.zero (ratR.mul k (ip S w w)))) = ratR.add (ip S f f) (ratR.mul (ratR.mul k k) (ip S w w)) := by
    generalize ip S f f = x
    generalize ip S w w = y
    lib_ring
  rw [r, hk, ratR.one_mul]

/-- **the centre of a sum of squares with terms of first order, and the size of the two parts** -/
theorem centre (l : List (A → Q)) (u : A → Q) : ∃ c,
    (∀ y, ip S (fun a => ratR.add (cb l y a) (u a)) (fun a => ratR.add (cb l y a) (u a)) =
      ratR.add (ip S (cb l (fun n => ratR.add (y n) (ratR.mul ratR.one (c n)))) (cb l (fun n => ratR.add (y n) (ratR.mul ratR.one (c n))))) (ip S (rs u l c) (rs u l c))) ∧
    ratR.add (ip S (cb l c) (cb l c)) (ip S (rs u l c) (rs u l c)) = ip S u u := by
  obtain ⟨c, hc⟩ := proj S l u
  refine ⟨c, fun y => ?_, ?_⟩
  · refine pyth S _ (rs u l c) _ ratR.one (ratR.one_mul _) (fun a => ?_) (ip_cb S _ l _ hc)
    rw [cb_li]
    unfold rs
    generalize cb l y a = x
    generalize cb l c a = z
    lib_ring
  · refine (pyth S _ (rs u l c) u ratR.one (ratR.one_mul _) (fun a => ?_) (ip_cb S _ l c hc)).symm
    unfold rs
    generalize cb l c a = z
    lib_ring
end

end LeastSq
#print axioms LeastSq.cb_li
#print axioms LeastSq.ip_li
#print axioms LeastSq.ip_sy
#print axioms LeastSq.ip_cb
#print axioms LeastSq.proj
#print axioms LeastSq.pyth
#print axioms LeastSq.centre
