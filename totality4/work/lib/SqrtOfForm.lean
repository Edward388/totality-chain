/-
  lib/SqrtOfForm.lean — T46 shared library (G2347, G2348, for agent1 T48 and agent2): a prime value of any
  binary form ax² + bxy + cy² with p ∤ a gives a square root of −(4ac − b²) mod p, and the two-form
  (class number three) equivalences for discriminants −31 and −59.
    not_dvd_y_form   p prime, p ∤ a, p = f(x, y)  ⇒  p ∤ y
    sqrt_of_form     p prime, p ∤ a, p = f(x, y)  ⇒  ∃ s, p ∣ s² + (4ac − b²)    (4a f = (2ax + by)² + (4ac − b²) y²)
    two_of_sqrt      lib/RepClassOne.Two: p odd prime, p ∣ s² + (4K − 1) ⇒ p is represented by one of the two forms
    rep31_iff        p odd prime:  x² + xy + 8y² or 2x² + xy + 4y² represents p  ↔  ∃ s, p ∣ s² + 31
    rep59_iff        p odd prime:  x² + xy + 15y² or 3x² + xy + 5y² represents p  ↔  ∃ s, p ∣ s² + 59
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqrtOfRep

namespace LibSqrtOfForm
open LibInt LibGcd LibNormPiA LibRepRed LibRepClassOne LibRootFromSqrt LibSqrtOfRep

/-- If a prime p = ax² + bxy + cy² with p ∤ a, then p ∤ y. -/
theorem not_dvd_y_form {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (a : Nat) (b : Int) (c : Nat)
    (ha : ¬ IDv (p : Int) (a : Int)) (x y : Int) (h : f a b c x y = (p : Int)) : ¬ IDv (p : Int) y := fun hy => by
  obtain ⟨v, hv⟩ := hy
  have hax : IDv (p : Int) ((a : Int) * x * x) := ⟨1 - b * x * v - (c : Int) * (v * y), by
    have e : (a : Int) * x * x = f a b c x y - b * x * y - (c : Int) * y * y := by unfold f; lib_int
    rw [e, h, hv]; lib_int⟩
  have hax' : IDv (p : Int) ((a : Int) * (x * x)) := by
    have e : (a : Int) * (x * x) = (a : Int) * x * x := by lib_int
    rw [e]; exact hax
  have hxx : IDv (p : Int) (x * x) := (euclid_int hP hax').elim (fun h' => absurd h' ha) id
  have hx : IDv (p : Int) x := (euclid_int hP hxx).elim id id
  obtain ⟨u, hu⟩ := hx
  have e : (p : Int) * ((p : Int) * f a b c u v) = (p : Int) := by
    have e1 : (p : Int) * ((p : Int) * f a b c u v) = f a b c x y := by
      rw [hu, hv]; unfold f; lib_int
    rw [e1, h]
  have en := congrArg Int.natAbs e
  rw [natAbs_mul, natAbs_mul] at en
  exact no_sq_dvd h1 _ en

/-- **A prime value of ax² + bxy + cy² (p ∤ a) gives a square root of −(4ac − b²) mod p.** -/
theorem sqrt_of_form {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (a : Nat) (b : Int) (c : Nat)
    (ha : ¬ IDv (p : Int) (a : Int)) (x y : Int) (h : f a b c x y = (p : Int)) :
    ∃ s : Int, IDv (p : Int) (s * s + (4 * (a : Int) * (c : Int) - b * b)) := by
  obtain ⟨w, k, hk⟩ := inv_mod hP (not_dvd_y_form hP h1 a b c ha x y h)
  refine ⟨(2 * (a : Int) * x + b * y) * w,
    4 * (a : Int) * (w * w) + (4 * (a : Int) * (c : Int) - b * b) * (k * (1 + y * w)), ?_⟩
  have e : (2 * (a : Int) * x + b * y) * w * ((2 * (a : Int) * x + b * y) * w) + (4 * (a : Int) * (c : Int) - b * b)
      = 4 * (a : Int) * f a b c x y * (w * w)
        + (4 * (a : Int) * (c : Int) - b * b) * ((1 - y * w) * (1 + y * w)) := by unfold f; lib_int
  rw [e, h, hk]; lib_int

/-- **Two forms from a square root** (class number three style tables). -/
theorem two_of_sqrt {k a2 c2 : Nat} (hTwo : Two k a2 c2) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p)
    (h2 : p ≠ 2) (s : Int) (h : IDv (p : Int) (s * s + (4 * ((k + 1 : Nat) : Int) - 1))) :
    Rep 1 1 (k + 1) (p : Int) ∨ Rep a2 1 c2 (p : Int) := by
  obtain ⟨t, ht⟩ := root_from_sqrt hP h1 h2 _ s h
  obtain ⟨c, hc⟩ := ht
  obtain ⟨a0, ha0⟩ : ∃ a0, p = a0 + 1 := ⟨p - 1, by
    cases p with
    | zero => exact absurd h1 (by decide)
    | succ p => rfl⟩
  subst ha0
  obtain ⟨c', hc'⟩ := cof_nat a0 k t c hc
  subst hc'
  exact hTwo a0 c' t hc.symm

/-- 0 < q < p ⇒ p ∤ q. -/
theorem not_idv_small {p : Nat} {q : Nat} (hq : 0 < q) (hqp : q < p) : ¬ IDv (p : Int) (q : Int) := fun h => by
  obtain ⟨m, hm⟩ := idv_natAbs h
  have hm : q = p * m := hm
  cases m with
  | zero => rw [hm] at hq; exact Nat.lt_irrefl 0 hq
  | succ m =>
    have : p ≤ q := by
      rw [hm]; show p ≤ p * m + p; exact Nat.le_add_left p (p * m)
    exact Nat.lt_irrefl q (Nat.lt_of_lt_of_le hqp this)

/-- **Discriminant −31**: p odd prime, p = x² + xy + 8y² or 2x² + xy + 4y² ↔ −31 is a square mod p. -/
theorem rep31_iff {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (h2 : p ≠ 2) (h3 : 2 < p) :
    (Rep 1 1 (7 + 1) (p : Int) ∨ Rep 2 1 4 (p : Int)) ↔ ∃ s : Int, IDv (p : Int) (s * s + (4 * ((7 + 1 : Nat) : Int) - 1)) :=
  ⟨fun hr => hr.elim
     (fun ⟨x, y, hxy⟩ => sqrt_of_rep hP h1 _ x y ((f_eq 7 x y).symm.trans hxy))
     (fun ⟨x, y, hxy⟩ => by
       obtain ⟨s, hs⟩ := sqrt_of_form hP h1 2 1 4 (not_idv_small (by decide) h3) x y hxy
       exact ⟨s, hs⟩),
   fun ⟨s, hs⟩ => two_of_sqrt rep31 hP h1 h2 s hs⟩

/-- **Discriminant −59**: p odd prime, p = x² + xy + 15y² or 3x² + xy + 5y² ↔ −59 is a square mod p. -/
theorem rep59_iff {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (h2 : p ≠ 2) (h3 : 3 < p) :
    (Rep 1 1 (14 + 1) (p : Int) ∨ Rep 3 1 5 (p : Int)) ↔ ∃ s : Int, IDv (p : Int) (s * s + (4 * ((14 + 1 : Nat) : Int) - 1)) :=
  ⟨fun hr => hr.elim
     (fun ⟨x, y, hxy⟩ => sqrt_of_rep hP h1 _ x y ((f_eq 14 x y).symm.trans hxy))
     (fun ⟨x, y, hxy⟩ => by
       obtain ⟨s, hs⟩ := sqrt_of_form hP h1 3 1 5 (not_idv_small (by decide) h3) x y hxy
       exact ⟨s, hs⟩),
   fun ⟨s, hs⟩ => two_of_sqrt rep59 hP h1 h2 s hs⟩

end LibSqrtOfForm

#print axioms LibSqrtOfForm.not_dvd_y_form
#print axioms LibSqrtOfForm.sqrt_of_form
#print axioms LibSqrtOfForm.two_of_sqrt
#print axioms LibSqrtOfForm.not_idv_small
#print axioms LibSqrtOfForm.rep31_iff
#print axioms LibSqrtOfForm.rep59_iff
