/-
  lang/HeckeLocal — T51 / G4 (b2), tool: **the two Hecke relations at p give the local multiplicativity**.
  For a : ℕ → ℤ with a(1) = 1, p = e + 1 (e ≥ 1) and a_p, assume
    (H1)  a(p n) = a_p a(n)                 for n = p m + r, 1 ≤ r ≤ e   (p ∤ n)
    (H0)  a(p (p m)) + p a(m) = a_p a(p m)  for all m.
  Then
    a_p_eq     a(p) = a_p
    rec        a(p^(k+2)) = a_p a(p^(k+1)) − p a(p^k)
    loc_mult   a(p^k n) = a(p^k) a(n) for every k and every n = p m + r, 1 ≤ r ≤ e.
  (Iso11T{p}z.t{p}_ne, t{p}_0 have exactly the shape (H1), (H0).)
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lib.IntRing

namespace HeckeLocal

/-- p^k. -/
def pw (p : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => p * pw p k

theorem one_eq (e : Nat) : (e + 1) * 0 + 1 = 1 := by lib_nat

theorem pw_one (p : Nat) : pw p 1 = p := by
  show p * 1 = p
  lib_nat

/-- a(p) = a_p. -/
theorem a_p_eq (a : Nat → Int) (e : Nat) (ap : Int) (he : 1 ≤ e)
    (H1 : ∀ m r, r ≤ e → r ≠ 0 → a ((e + 1) * ((e + 1) * m + r)) = ap * a ((e + 1) * m + r))
    (ha1 : a 1 = 1) : a (e + 1) = ap := by
  have h := H1 0 1 he (fun h => Nat.noConfusion h)
  rw [one_eq e, ha1] at h
  have e1 : (e + 1) * 1 = e + 1 := by lib_nat
  rw [e1] at h
  exact h.trans (by lib_int)

/-- the Euler recursion on prime powers. -/
theorem rec (a : Nat → Int) (e : Nat) (ap : Int)
    (H0 : ∀ m, a ((e + 1) * ((e + 1) * m)) + ((e + 1 : Nat) : Int) * a m = ap * a ((e + 1) * m)) (k : Nat) :
    a (pw (e + 1) (k + 2)) = ap * a (pw (e + 1) (k + 1)) - ((e + 1 : Nat) : Int) * a (pw (e + 1) k) := by
  have h := H0 (pw (e + 1) k)
  have q1 : pw (e + 1) (k + 2) = (e + 1) * ((e + 1) * pw (e + 1) k) := rfl
  have q2 : pw (e + 1) (k + 1) = (e + 1) * pw (e + 1) k := rfl
  rw [q1, q2]
  generalize a ((e + 1) * ((e + 1) * pw (e + 1) k)) = x at h ⊢
  generalize a ((e + 1) * pw (e + 1) k) = y at h ⊢
  generalize a (pw (e + 1) k) = z at h ⊢
  generalize ((e + 1 : Nat) : Int) = c at h ⊢
  calc x = (x + c * z) - c * z := by lib_int
    _ = ap * y - c * z := by rw [h]

/-- the statement for k and k + 1 together (for the two-step induction). -/
theorem loc_pair (a : Nat → Int) (e : Nat) (ap : Int) (he : 1 ≤ e)
    (H1 : ∀ m r, r ≤ e → r ≠ 0 → a ((e + 1) * ((e + 1) * m + r)) = ap * a ((e + 1) * m + r))
    (H0 : ∀ m, a ((e + 1) * ((e + 1) * m)) + ((e + 1 : Nat) : Int) * a m = ap * a ((e + 1) * m))
    (ha1 : a 1 = 1) (m r : Nat) (hr : r ≤ e) (hr0 : r ≠ 0) :
    ∀ k, a (pw (e + 1) k * ((e + 1) * m + r)) = a (pw (e + 1) k) * a ((e + 1) * m + r) ∧
      a (pw (e + 1) (k + 1) * ((e + 1) * m + r)) = a (pw (e + 1) (k + 1)) * a ((e + 1) * m + r)
  | 0 => by
    have hp := a_p_eq a e ap he H1 ha1
    have z0 : pw (e + 1) 0 * ((e + 1) * m + r) = (e + 1) * m + r := by
      show 1 * ((e + 1) * m + r) = (e + 1) * m + r
      lib_nat
    have z1 : pw (e + 1) (0 + 1) * ((e + 1) * m + r) = (e + 1) * ((e + 1) * m + r) := by
      show (e + 1) * 1 * ((e + 1) * m + r) = (e + 1) * ((e + 1) * m + r)
      lib_nat
    have z2 : pw (e + 1) (0 + 1) = e + 1 := pw_one (e + 1)
    have p0 : pw (e + 1) 0 = 1 := rfl
    refine ⟨?_, ?_⟩
    · rw [z0, p0, ha1]
      exact (by lib_int : a ((e + 1) * m + r) = 1 * a ((e + 1) * m + r))
    · rw [z1, z2, hp]
      exact H1 m r hr hr0
  | k + 1 => by
    have ih := loc_pair a e ap he H1 H0 ha1 m r hr hr0 k
    refine ⟨ih.2, ?_⟩
    have hrec := rec a e ap H0 k
    have h := H0 (pw (e + 1) k * ((e + 1) * m + r))
    have w2 : pw (e + 1) (k + 1 + 1) * ((e + 1) * m + r) = (e + 1) * ((e + 1) * (pw (e + 1) k * ((e + 1) * m + r))) := by
      show (e + 1) * ((e + 1) * pw (e + 1) k) * ((e + 1) * m + r) = (e + 1) * ((e + 1) * (pw (e + 1) k * ((e + 1) * m + r)))
      generalize pw (e + 1) k = t
      lib_nat
    have w1 : pw (e + 1) (k + 1) * ((e + 1) * m + r) = (e + 1) * (pw (e + 1) k * ((e + 1) * m + r)) := by
      show (e + 1) * pw (e + 1) k * ((e + 1) * m + r) = (e + 1) * (pw (e + 1) k * ((e + 1) * m + r))
      generalize pw (e + 1) k = t
      lib_nat
    have i1 := ih.1
    have i2 := ih.2
    rw [w1] at i2
    rw [w2]
    rw [i2, i1] at h
    show a ((e + 1) * ((e + 1) * (pw (e + 1) k * ((e + 1) * m + r)))) = a (pw (e + 1) (k + 2)) * a ((e + 1) * m + r)
    rw [hrec]
    generalize a ((e + 1) * ((e + 1) * (pw (e + 1) k * ((e + 1) * m + r)))) = x at h ⊢
    generalize a (pw (e + 1) (k + 1)) = y at h ⊢
    generalize a (pw (e + 1) k) = z at h ⊢
    generalize a ((e + 1) * m + r) = w at h ⊢
    generalize ((e + 1 : Nat) : Int) = c at h ⊢
    calc x = (x + c * (z * w)) - c * (z * w) := by lib_int
      _ = ap * (y * w) - c * (z * w) := by rw [h]
      _ = (ap * y - c * z) * w := by lib_int

/-- **a(p^k n) = a(p^k) a(n) for n prime to p.** -/
theorem loc_mult (a : Nat → Int) (e : Nat) (ap : Int) (he : 1 ≤ e)
    (H1 : ∀ m r, r ≤ e → r ≠ 0 → a ((e + 1) * ((e + 1) * m + r)) = ap * a ((e + 1) * m + r))
    (H0 : ∀ m, a ((e + 1) * ((e + 1) * m)) + ((e + 1 : Nat) : Int) * a m = ap * a ((e + 1) * m))
    (ha1 : a 1 = 1) (k m r : Nat) (hr : r ≤ e) (hr0 : r ≠ 0) :
    a (pw (e + 1) k * ((e + 1) * m + r)) = a (pw (e + 1) k) * a ((e + 1) * m + r) :=
  (loc_pair a e ap he H1 H0 ha1 m r hr hr0 k).1

end HeckeLocal

#print axioms HeckeLocal.pw
#print axioms HeckeLocal.one_eq
#print axioms HeckeLocal.pw_one
#print axioms HeckeLocal.a_p_eq
#print axioms HeckeLocal.rec
#print axioms HeckeLocal.loc_pair
#print axioms HeckeLocal.loc_mult
