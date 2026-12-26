/-
  lib/acc/AccYDeg.lean — T46 shared library, P vs NP cell 5' (round 224, route (ii): Smolensky over F_3): degrees and
  products of ±1-multilinear polynomials (lib/acc/AccYBasis). Deg k d p: every monomial of p with more than d
  variables has coefficient 0 (Zr: all coefficients 0). The product uses y^2 = 1:
  (p_1 + y p_2)(q_1 + y q_2) = (p_1 q_1 + p_2 q_2) + y (p_1 q_2 + p_2 q_1) (mulP, ev_mul), and degrees add
  (deg_mul). Every polynomial in k variables has degree k (deg_full).
    Zr, Deg, zeroP, ev_zero, zr_zero, zr_deg, deg_mono, deg_add, zr_add, zr_mulL, zr_mulR, mulP, yy, ev_mul,
    deg_mul, deg_full
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYBasis

namespace LibAccYDeg
open LibAccModOrQ LibAccYBasis

def Zr : (k : Nat) → YP k → Prop
  | 0, c => c = (0 : Int)
  | k + 1, p => Zr k p.1 ∧ Zr k p.2

def Deg : (k : Nat) → Nat → YP k → Prop
  | 0, _, _ => True
  | k + 1, 0, p => Deg k 0 p.1 ∧ Zr k p.2
  | k + 1, e + 1, p => Deg k (e + 1) p.1 ∧ Deg k e p.2

def zeroP : (k : Nat) → YP k
  | 0 => (0 : Int)
  | k + 1 => (zeroP k, zeroP k)

theorem ev_zero : ∀ (k : Nat) (x : List Bool), evL k (zeroP k) x = 0
  | 0, _ => rfl
  | k + 1, [] => by
    show evL k (zeroP k) [] + evL k (zeroP k) [] = 0
    rw [ev_zero k []]; rfl
  | k + 1, b :: x => by
    show evL k (zeroP k) x + yv b * evL k (zeroP k) x = 0
    rw [ev_zero k x]; generalize yv b = v; lib_int

theorem zr_zero : ∀ k, Zr k (zeroP k)
  | 0 => rfl
  | k + 1 => ⟨zr_zero k, zr_zero k⟩

theorem zr_deg : ∀ (k d : Nat) (p : YP k), Zr k p → Deg k d p
  | 0, _, _, _ => trivial
  | k + 1, 0, _, h => ⟨zr_deg k 0 _ h.1, h.2⟩
  | k + 1, e + 1, _, h => ⟨zr_deg k (e + 1) _ h.1, zr_deg k e _ h.2⟩

theorem deg_mono : ∀ (k d : Nat) (p : YP k), Deg k d p → Deg k (d + 1) p
  | 0, _, _, _ => trivial
  | k + 1, 0, _, h => ⟨deg_mono k 0 _ h.1, zr_deg k 0 _ h.2⟩
  | k + 1, e + 1, _, h => ⟨deg_mono k (e + 1) _ h.1, deg_mono k e _ h.2⟩

theorem zr_add : ∀ (k : Nat) (a b : YP k), Zr k a → Zr k b → Zr k (addP k a b)
  | 0, a, b, ha, hb => by
    show Int.add a b = 0
    have ha' : @Eq Int a 0 := ha
    have hb' : @Eq Int b 0 := hb
    rw [ha', hb']; rfl
  | k + 1, _, _, ha, hb => ⟨zr_add k _ _ ha.1 hb.1, zr_add k _ _ ha.2 hb.2⟩

theorem deg_add : ∀ (k d : Nat) (a b : YP k), Deg k d a → Deg k d b → Deg k d (addP k a b)
  | 0, _, _, _, _, _ => trivial
  | k + 1, 0, _, _, ha, hb => ⟨deg_add k 0 _ _ ha.1 hb.1, zr_add k _ _ ha.2 hb.2⟩
  | k + 1, e + 1, _, _, ha, hb => ⟨deg_add k (e + 1) _ _ ha.1 hb.1, deg_add k e _ _ ha.2 hb.2⟩

def mulP : (k : Nat) → YP k → YP k → YP k
  | 0, a, b => Int.mul a b
  | k + 1, p, q => (addP k (mulP k p.1 q.1) (mulP k p.2 q.2), addP k (mulP k p.1 q.2) (mulP k p.2 q.1))

theorem zr_mulL : ∀ (k : Nat) (a b : YP k), Zr k a → Zr k (mulP k a b)
  | 0, a, b, ha => by
    exact (fun (u v : Int) (h : u = 0) => show Int.mul u v = 0 by rw [h]; show (0 : Int) * v = 0; lib_int) a b ha
  | k + 1, _, _, ha => ⟨zr_add k _ _ (zr_mulL k _ _ ha.1) (zr_mulL k _ _ ha.2),
      zr_add k _ _ (zr_mulL k _ _ ha.1) (zr_mulL k _ _ ha.2)⟩

theorem zr_mulR : ∀ (k : Nat) (a b : YP k), Zr k b → Zr k (mulP k a b)
  | 0, a, b, hb => by
    exact (fun (u v : Int) (h : v = 0) => show Int.mul u v = 0 by rw [h]; show u * (0 : Int) = 0; lib_int) a b hb
  | k + 1, _, _, hb => ⟨zr_add k _ _ (zr_mulR k _ _ hb.1) (zr_mulR k _ _ hb.2),
      zr_add k _ _ (zr_mulR k _ _ hb.2) (zr_mulR k _ _ hb.1)⟩

theorem yy (b : Bool) : yv b * yv b = 1 := by
  cases b
  · rfl
  · rfl

theorem ev_mul : ∀ (k : Nat) (p q : YP k) (x : List Bool), evL k (mulP k p q) x = evL k p x * evL k q x
  | 0, _, _, _ => rfl
  | k + 1, p, q, [] => by
    show evL k (addP k (mulP k p.1 q.1) (mulP k p.2 q.2)) [] + evL k (addP k (mulP k p.1 q.2) (mulP k p.2 q.1)) [] =
      (evL k p.1 [] + evL k p.2 []) * (evL k q.1 [] + evL k q.2 [])
    rw [ev_add, ev_add, ev_mul k p.1 q.1, ev_mul k p.2 q.2, ev_mul k p.1 q.2, ev_mul k p.2 q.1]
    generalize evL k p.1 [] = a; generalize evL k p.2 [] = b; generalize evL k q.1 [] = c; generalize evL k q.2 [] = d
    lib_int
  | k + 1, p, q, b :: x => by
    show evL k (addP k (mulP k p.1 q.1) (mulP k p.2 q.2)) x + yv b * evL k (addP k (mulP k p.1 q.2) (mulP k p.2 q.1)) x =
      (evL k p.1 x + yv b * evL k p.2 x) * (evL k q.1 x + yv b * evL k q.2 x)
    rw [ev_add, ev_add, ev_mul k p.1 q.1, ev_mul k p.2 q.2, ev_mul k p.1 q.2, ev_mul k p.2 q.1]
    have hy := yy b
    generalize yv b = v at hy ⊢
    generalize evL k p.1 x = a; generalize evL k p.2 x = c; generalize evL k q.1 x = e; generalize evL k q.2 x = f
    have t : (a + v * c) * (e + v * f) = a * e + (v * v) * (c * f) + v * (a * f + c * e) := by lib_int
    rw [t, hy]; lib_int

/-- **Degrees add under the product.** -/
theorem deg_mul : ∀ (k d e : Nat) (p q : YP k), Deg k d p → Deg k e q → Deg k (d + e) (mulP k p q)
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, 0, 0, _, _, hp, hq =>
    ⟨deg_add k 0 _ _ (deg_mul k 0 0 _ _ hp.1 hq.1) (zr_deg k 0 _ (zr_mulL k _ _ hp.2)),
     zr_add k _ _ (zr_mulR k _ _ hq.2) (zr_mulL k _ _ hp.2)⟩
  | k + 1, 0, e + 1, _, _, hp, hq => by
    have h1 := deg_mul k 0 (e + 1) _ _ hp.1 hq.1
    have h2 := deg_mul k 0 e _ _ hp.1 hq.2
    rw [Nat.zero_add] at h1 h2 ⊢
    exact ⟨deg_add k (e + 1) _ _ h1 (zr_deg k _ _ (zr_mulL k _ _ hp.2)),
      deg_add k e _ _ h2 (zr_deg k _ _ (zr_mulL k _ _ hp.2))⟩
  | k + 1, d + 1, 0, _, _, hp, hq =>
    ⟨deg_add k (d + 1) _ _ (deg_mul k (d + 1) 0 _ _ hp.1 hq.1) (zr_deg k _ _ (zr_mulR k _ _ hq.2)),
     deg_add k d _ _ (zr_deg k _ _ (zr_mulR k _ _ hq.2)) (deg_mul k d 0 _ _ hp.2 hq.1)⟩
  | k + 1, d + 1, e + 1, _, _, hp, hq => by
    have h11 := deg_mul k (d + 1) (e + 1) _ _ hp.1 hq.1
    have h22 := deg_mono k _ _ (deg_mono k _ _ (deg_mul k d e _ _ hp.2 hq.2))
    have h12 := deg_mul k (d + 1) e _ _ hp.1 hq.2
    have h21 := deg_mul k d (e + 1) _ _ hp.2 hq.1
    have ea : d + 1 + (e + 1) = d + e + 1 + 1 := by lib_nat
    have eb : d + 1 + e = d + e + 1 := by lib_nat
    have ec : d + (e + 1) = d + e + 1 := rfl
    rw [ec] at h21
    rw [ea]
    rw [ea] at h11
    rw [eb] at h12
    exact ⟨deg_add k _ _ _ h11 h22, deg_add k _ _ _ h12 h21⟩

theorem deg_full : ∀ (k : Nat) (p : YP k), Deg k k p
  | 0, _ => trivial
  | k + 1, p => ⟨deg_mono k k _ (deg_full k p.1), deg_full k p.2⟩

end LibAccYDeg

#print axioms LibAccYDeg.ev_zero
#print axioms LibAccYDeg.zr_zero
#print axioms LibAccYDeg.zr_deg
#print axioms LibAccYDeg.deg_mono
#print axioms LibAccYDeg.zr_add
#print axioms LibAccYDeg.deg_add
#print axioms LibAccYDeg.zr_mulL
#print axioms LibAccYDeg.zr_mulR
#print axioms LibAccYDeg.yy
#print axioms LibAccYDeg.ev_mul
#print axioms LibAccYDeg.deg_mul
#print axioms LibAccYDeg.deg_full
