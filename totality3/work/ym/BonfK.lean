/-
  ym/BonfK — T45, G56e-4b: alternating binomial truncations of y^n = (1 − x)^n of every order (x = 1 − y, 0 ≤ y ≤ 1):
      Tr n K = Σ_{i ≤ K} (−1)^i C(n,i) x^i,   defined by Tr n 0 = 1, Tr 0 (K+1) = 1, Tr (n+1) (K+1) = Tr n (K+1) − x·Tr n K
    up_even   y^n ≤ Tr n (2k)            lo_odd   Tr n (2k+1) ≤ y^n
  Proof: the error E(n,K) = y^n − Tr n K satisfies E(n+1,K+1) = E(n,K+1) − x·E(n,K) and E(n,0) = y^n − 1 ≤ 0,
  so its sign alternates with K.  (Generalizes Bonf3, which is the order-3 lower bound; used to turn the
  termwise telescoping condition of G56e-4b1 into a polynomial inequality in (e, x).)
  Lean 4 core only, no axioms.
-/
import ym.TeleAM
import ym.N0CellC
import ym.ThetaLow

namespace BonfK

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Tr (y : R) : Nat → Nat → R
  | 0 => fun _ => K.one
  | n + 1 => fun k => match k with
    | 0 => K.one
    | k + 1 => K.add (Tr y n (k + 1)) (K.neg (K.mul (K.add K.one (K.neg y)) (Tr y n k)))

theorem tr_zero (y : R) (n : Nat) : Tr K y n 0 = K.one := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem tr_succ (y : R) (n k : Nat) :
    Tr K y (n + 1) (k + 1) = K.add (Tr K y n (k + 1)) (K.neg (K.mul (K.add K.one (K.neg y)) (Tr K y n k))) := rfl

/-- error recursion -/
theorem err_succ (y : R) (n k : Nat) :
    K.add (pwR K y (n + 1)) (K.neg (Tr K y (n + 1) (k + 1))) =
      K.add (K.add (pwR K y n) (K.neg (Tr K y n (k + 1))))
        (K.neg (K.mul (K.add K.one (K.neg y)) (K.add (pwR K y n) (K.neg (Tr K y n k))))) := by
  rw [tr_succ]
  show K.add (K.mul (pwR K y n) y) _ = _
  generalize pwR K y n = P; generalize Tr K y n (k + 1) = a; generalize Tr K y n k = b
  lib_ring

/-- joint statement: E(n, 2k) ≤ 0 and E(n, 2k+1) ≥ 0 -/
theorem both (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) :
    ∀ n k, O.le (K.add (pwR K y n) (K.neg (Tr K y n (2 * k)))) K.zero ∧
      O.le K.zero (K.add (pwR K y n) (K.neg (Tr K y n (2 * k + 1))))
  | 0, k => by
    have e0 : ∀ m, K.add (pwR K y 0) (K.neg (Tr K y 0 m)) = K.zero := fun m => by
      show K.add K.one (K.neg K.one) = K.zero
      lib_ring
    rw [e0, e0]
    exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1, k => by
    have x0 := AltSum.le_sub K O _ _ hy1
    have lo : O.le K.zero (K.add (pwR K y (n + 1)) (K.neg (Tr K y (n + 1) (2 * k + 1)))) := by
      rw [err_succ]
      have a := (both h1 y hy0 hy1 n k).2
      have b := (both h1 y hy0 hy1 n k).1
      have m := N0CellC.mul_le_l K O _ _ _ x0 b
      have s := O.add_le_add _ _ _ _ a (AltSum.le_sub K O _ _ m)
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
      · lib_ring
      · generalize pwR K y n = P; generalize Tr K y n (2 * k + 1) = u; generalize Tr K y n (2 * k) = v
        lib_ring
    refine ⟨?_, lo⟩
    cases k with
    | zero =>
      rw [show 2 * 0 = 0 from rfl, tr_zero]
      have p := Tail.pw_le_one K O h1 y hy0 hy1 (n + 1)
      have s := O.add_le_add _ _ _ _ p (O.le_refl (K.neg K.one))
      refine O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_)
      lib_ring
    | succ k =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by lib_nat, err_succ]
      have a := (both h1 y hy0 hy1 n (k + 1)).1
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by lib_nat] at a
      have b := (both h1 y hy0 hy1 n k).2
      have m := N0CellC.mul_le_l K O _ _ _ x0 b
      have s := O.add_le_add _ _ _ _ a m
      have s2 := O.add_le_add _ _ _ _ s (O.le_refl (K.neg (K.mul (K.add K.one (K.neg y))
        (K.add (pwR K y n) (K.neg (Tr K y n (2 * k + 1)))))))
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))
      · generalize pwR K y n = P; generalize Tr K y n (2 * k + 1 + 1) = u; generalize Tr K y n (2 * k + 1) = v
        lib_ring
      · generalize pwR K y n = P; generalize Tr K y n (2 * k + 1) = v
        lib_ring

theorem up_even (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (n k : Nat) :
    O.le (pwR K y n) (Tr K y n (2 * k)) := by
  have e := (both K O h1 y hy0 hy1 n k).1
  have s := O.add_le_add _ _ _ _ e (O.le_refl (Tr K y n (2 * k)))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize pwR K y n = P; generalize Tr K y n (2 * k) = t; lib_ring
  · generalize Tr K y n (2 * k) = t; lib_ring

theorem lo_odd (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (n k : Nat) :
    O.le (Tr K y n (2 * k + 1)) (pwR K y n) := by
  have e := (both K O h1 y hy0 hy1 n k).2
  have s := O.add_le_add _ _ _ _ e (O.le_refl (Tr K y n (2 * k + 1)))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize Tr K y n (2 * k + 1) = t; lib_ring
  · generalize pwR K y n = P; generalize Tr K y n (2 * k + 1) = t; lib_ring

end BonfK

#print axioms BonfK.tr_zero
#print axioms BonfK.tr_succ
#print axioms BonfK.err_succ
#print axioms BonfK.both
#print axioms BonfK.up_even
#print axioms BonfK.lo_odd
