/-
  lib/acc/AccMultiDeg.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 137: degrees of multilinear
  polynomials modulo q. Deg k d p: every monomial of p with more than d variables has coefficient 0 (Z: all
  coefficients 0). Sum and product (with x^2 = x) of MP polynomials (add, mul, ev_add, ev_mul); degree of a sum
  and of a product (deg_add, deg_mul: Deg d · Deg e ⊆ Deg (d+e)); a polynomial of degree d < k has top coefficient 0
  (top_deg); hence a polynomial congruent to AND_k modulo q, with q not dividing 1, has degree at least k (and_deg).
    Z, Deg, add, mul, zm, iv, ev_add, ev_mul, top_Z, z_deg, deg_mono, z_add, z_mul_l, z_mul_r, deg_add, deg_mul, top_deg,
    and_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMultiUniq

namespace LibAccMultiDeg
open LibAccModFlip LibAccModOr LibAccModOrQ LibAccMultiUniq

def Z : (k : Nat) → MP k → Prop
  | 0, c => @Eq Int c 0
  | k + 1, p => Z k p.1 ∧ Z k p.2

def Deg : (k : Nat) → Nat → MP k → Prop
  | 0, _, _ => True
  | k + 1, 0, p => Deg k 0 p.1 ∧ Z k p.2
  | k + 1, d + 1, p => Deg k (d + 1) p.1 ∧ Deg k d p.2

def add : (k : Nat) → MP k → MP k → MP k
  | 0, a, b => Int.add a b
  | k + 1, a, b => (add k a.1 b.1, add k a.2 b.2)

def mul : (k : Nat) → MP k → MP k → MP k
  | 0, a, b => Int.mul a b
  | k + 1, a, b => (mul k a.1 b.1, add k (add k (mul k a.1 b.2) (mul k a.2 b.1)) (mul k a.2 b.2))

theorem zm (c : Int) : (0 : Int) * c = 0 := by lib_int

theorem iv (b : Bool) : ind b * ind b = ind b := by
  cases b <;> rfl

theorem ev_add (x : Nat → Bool) : ∀ k (a b : MP k), ev k (add k a b) x = ev k a x + ev k b x
  | 0, _, _ => rfl
  | k + 1, a, b => by
    show ev k (add k a.1 b.1) x + ind (x k) * ev k (add k a.2 b.2) x =
      (ev k a.1 x + ind (x k) * ev k a.2 x) + (ev k b.1 x + ind (x k) * ev k b.2 x)
    rw [ev_add x k a.1 b.1, ev_add x k a.2 b.2]
    generalize ev k a.1 x = p
    generalize ev k a.2 x = r
    generalize ev k b.1 x = s
    generalize ev k b.2 x = u
    generalize ind (x k) = v
    lib_int

theorem ev_mul (x : Nat → Bool) : ∀ k (a b : MP k), ev k (mul k a b) x = ev k a x * ev k b x
  | 0, _, _ => rfl
  | k + 1, a, b => by
    show ev k (mul k a.1 b.1) x + ind (x k) * ev k (add k (add k (mul k a.1 b.2) (mul k a.2 b.1)) (mul k a.2 b.2)) x =
      (ev k a.1 x + ind (x k) * ev k a.2 x) * (ev k b.1 x + ind (x k) * ev k b.2 x)
    rw [ev_add, ev_add, ev_mul x k a.1 b.1, ev_mul x k a.1 b.2, ev_mul x k a.2 b.1, ev_mul x k a.2 b.2]
    have hv := iv (x k)
    generalize ev k a.1 x = p
    generalize ev k a.2 x = r
    generalize ev k b.1 x = s
    generalize ev k b.2 x = u
    generalize ind (x k) = v at hv
    have e : (p + v * r) * (s + v * u) = p * s + v * (p * u + r * s + r * u) + (v * v - v) * (r * u) := by lib_int
    rw [e, hv]
    lib_int

theorem top_Z : ∀ k (p : MP k), Z k p → top k p = 0
  | 0, _, h => h
  | k + 1, p, h => top_Z k p.2 h.2

theorem z_deg : ∀ k d (p : MP k), Z k p → Deg k d p
  | 0, _, _, _ => trivial
  | k + 1, 0, p, h => ⟨z_deg k 0 p.1 h.1, h.2⟩
  | k + 1, d + 1, p, h => ⟨z_deg k (d + 1) p.1 h.1, z_deg k d p.2 h.2⟩

theorem deg_mono : ∀ k d d' (p : MP k), Deg k d p → d ≤ d' → Deg k d' p
  | 0, _, _, _, _, _ => trivial
  | _ + 1, 0, 0, _, h, _ => h
  | k + 1, 0, d' + 1, p, h, _ => ⟨deg_mono k 0 (d' + 1) p.1 h.1 (Nat.zero_le _), z_deg k d' p.2 h.2⟩
  | _ + 1, d + 1, 0, _, _, hd => absurd hd (Nat.not_succ_le_zero d)
  | k + 1, d + 1, d' + 1, p, h, hd =>
    ⟨deg_mono k (d + 1) (d' + 1) p.1 h.1 hd, deg_mono k d d' p.2 h.2 (Nat.le_of_succ_le_succ hd)⟩

theorem z_add : ∀ k (a b : MP k), Z k a → Z k b → Z k (add k a b)
  | 0, a, b, ha, hb => by
    show @Eq Int (Int.add a b) 0
    have ea : @Eq Int a 0 := ha
    have eb : @Eq Int b 0 := hb
    rw [ea, eb]
    rfl
  | k + 1, a, b, ha, hb => ⟨z_add k a.1 b.1 ha.1 hb.1, z_add k a.2 b.2 ha.2 hb.2⟩

theorem z_mul_l : ∀ k (a b : MP k), Z k a → Z k (mul k a b)
  | 0, a, b, ha => by
    show @Eq Int (Int.mul a b) 0
    have ea : @Eq Int a 0 := ha
    rw [ea]
    exact zm b
  | k + 1, a, b, ha => ⟨z_mul_l k a.1 b.1 ha.1,
      z_add k _ _ (z_add k _ _ (z_mul_l k a.1 b.2 ha.1) (z_mul_l k a.2 b.1 ha.2)) (z_mul_l k a.2 b.2 ha.2)⟩

theorem z_mul_r : ∀ k (a b : MP k), Z k b → Z k (mul k a b)
  | 0, a, b, hb => by
    show @Eq Int (Int.mul a b) 0
    have eb : @Eq Int b 0 := hb
    rw [eb]
    exact Int.mul_zero (a : Int)
  | k + 1, a, b, hb => ⟨z_mul_r k a.1 b.1 hb.1,
      z_add k _ _ (z_add k _ _ (z_mul_r k a.1 b.2 hb.2) (z_mul_r k a.2 b.1 hb.1)) (z_mul_r k a.2 b.2 hb.2)⟩

theorem deg_add : ∀ k d (a b : MP k), Deg k d a → Deg k d b → Deg k d (add k a b)
  | 0, _, _, _, _, _ => trivial
  | k + 1, 0, a, b, ha, hb => ⟨deg_add k 0 a.1 b.1 ha.1 hb.1, z_add k a.2 b.2 ha.2 hb.2⟩
  | k + 1, d + 1, a, b, ha, hb => ⟨deg_add k (d + 1) a.1 b.1 ha.1 hb.1, deg_add k d a.2 b.2 ha.2 hb.2⟩

theorem deg_mul : ∀ k d e (a b : MP k), Deg k d a → Deg k e b → Deg k (d + e) (mul k a b)
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, 0, 0, a, b, ha, hb => ⟨deg_mul k 0 0 a.1 b.1 ha.1 hb.1,
      z_add k _ _ (z_add k _ _ (z_mul_r k a.1 b.2 hb.2) (z_mul_l k a.2 b.1 ha.2)) (z_mul_l k a.2 b.2 ha.2)⟩
  | k + 1, d + 1, 0, a, b, ha, hb => ⟨deg_mul k (d + 1) 0 a.1 b.1 ha.1 hb.1,
      deg_add k d _ _ (deg_add k d _ _ (z_deg k d _ (z_mul_r k a.1 b.2 hb.2)) (deg_mul k d 0 a.2 b.1 ha.2 hb.1))
        (z_deg k d _ (z_mul_r k a.2 b.2 hb.2))⟩
  | k + 1, 0, e + 1, a, b, ha, hb => ⟨deg_mul k 0 (e + 1) a.1 b.1 ha.1 hb.1,
      deg_add k (0 + e) _ _ (deg_add k (0 + e) _ _ (deg_mul k 0 e a.1 b.2 ha.1 hb.2)
        (z_deg k (0 + e) _ (z_mul_l k a.2 b.1 ha.2))) (z_deg k (0 + e) _ (z_mul_l k a.2 b.2 ha.2))⟩
  | k + 1, d + 1, e + 1, a, b, ha, hb => ⟨deg_mul k (d + 1) (e + 1) a.1 b.1 ha.1 hb.1,
      deg_add k (d + 1 + e) _ _ (deg_add k (d + 1 + e) _ _ (deg_mul k (d + 1) e a.1 b.2 ha.1 hb.2)
        (deg_mono k (d + (e + 1)) (d + 1 + e) _ (deg_mul k d (e + 1) a.2 b.1 ha.2 hb.1)
          (Nat.le_of_eq (Nat.succ_add d e).symm)))
        (deg_mono k (d + e) (d + 1 + e) _ (deg_mul k d e a.2 b.2 ha.2 hb.2) (Nat.add_le_add_right (Nat.le_succ d) e))⟩

theorem top_deg : ∀ k d (p : MP k), Deg k d p → d < k → top k p = 0
  | 0, d, _, _, h => absurd h (Nat.not_lt_zero d)
  | k + 1, 0, p, h, _ => top_Z k p.2 h.2
  | k + 1, d + 1, p, h, hl => top_deg k d p.2 h.2 (Nat.lt_of_succ_lt_succ hl)

/-- **AND_k needs degree k modulo q.** -/
theorem and_deg (q : Int) (hq : ¬ Dv q (0 - 1)) (k d : Nat) (p : MP k)
    (h : ∀ x, Dv q (ev k p x - ind (andN x k))) (hd : Deg k d p) : k ≤ d :=
  match Nat.lt_or_ge d k with
  | Or.inl hl => absurd (by
      have t := top_and q k p h
      rw [top_deg k d p hd hl] at t
      exact t) hq
  | Or.inr hg => hg

end LibAccMultiDeg

#print axioms LibAccMultiDeg.zm
#print axioms LibAccMultiDeg.iv
#print axioms LibAccMultiDeg.ev_add
#print axioms LibAccMultiDeg.ev_mul
#print axioms LibAccMultiDeg.top_Z
#print axioms LibAccMultiDeg.z_deg
#print axioms LibAccMultiDeg.deg_mono
#print axioms LibAccMultiDeg.z_add
#print axioms LibAccMultiDeg.z_mul_l
#print axioms LibAccMultiDeg.z_mul_r
#print axioms LibAccMultiDeg.deg_add
#print axioms LibAccMultiDeg.deg_mul
#print axioms LibAccMultiDeg.top_deg
#print axioms LibAccMultiDeg.and_deg
