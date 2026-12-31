/-
  lib/StirlingFall.lean — T46 shared library (G1989): powers in the falling binomial basis (natural numbers) and the
  monomial moments of a geometric sum.

    Sj D d          surjection numbers d!·S(D,d):  Sj (D+1) (d+1) = (d+1)(Sj D (d+1) + Sj D d), Sj 0 0 = 1
    absorb          k·C(k,d) = (d+1)·C(k,d+1) + d·C(k,d)
    stirling        k^D = Σ_{d ≤ D} Sj D d · C(k,d)
    mom_fall        0 ≤ ρ ≤ 1 ⇒ (1−ρ)^{D+1} Σ_{k<m} k^D ρ^k ≤ Σ_{d≤D} Sj D d ρ^d (1−ρ)^{D−d}     (ordered ring)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GeomFallPoly

namespace LibStirlingFall
open DetChain LibRing YMChain LibBinom LibGeomFall LibGeomFallPoly

def Sj : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | D + 1, d + 1 => (d + 1) * (Sj D (d + 1) + Sj D d)

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem Sj_hi : ∀ D d, D < d → Sj D d = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | D + 1, e + 1, h => by
    have h1 : D < e := Nat.lt_of_succ_lt_succ h
    show (e + 1) * (Sj D (e + 1) + Sj D e) = 0
    rw [Sj_hi D (e + 1) (Nat.lt_succ_of_lt h1), Sj_hi D e h1]
    lib_nat

theorem absorb : ∀ k d, k * C k d = (d + 1) * C k (d + 1) + d * C k d
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | k + 1, 0 => by
    show (k + 1) * C (k + 1) 0 = (0 + 1) * C (k + 1) 1 + 0 * C (k + 1) 0
    rw [LibBinomRem.C_one (k + 1), C_zero_right]; lib_nat
  | k + 1, e + 1 => by
    show (k + 1) * (C k e + C k (e + 1)) = (e + 1 + 1) * (C k (e + 1) + C k (e + 1 + 1)) + (e + 1) * (C k e + C k (e + 1))
    rw [show (k + 1) * (C k e + C k (e + 1)) = k * C k e + k * C k (e + 1) + C k e + C k (e + 1) by lib_nat,
      absorb k e, absorb k (e + 1)]
    lib_nat

theorem sumTo_ext (f g : Nat → Nat) (h : ∀ d, f d = g d) : ∀ n, sumTo f n = sumTo g n
  | 0 => rfl
  | n + 1 => by show sumTo f n + f n = sumTo g n + g n; rw [sumTo_ext f g h n, h n]

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo (fun d => f d + g d) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by
    show sumTo (fun d => f d + g d) n + (f n + g n) = (sumTo f n + f n) + (sumTo g n + g n)
    rw [sumTo_add f g n]; lib_nat

theorem sumTo_mul (c : Nat) (f : Nat → Nat) : ∀ n, c * sumTo f n = sumTo (fun d => c * f d) n
  | 0 => rfl
  | n + 1 => by
    show c * (sumTo f n + f n) = sumTo (fun d => c * f d) n + c * f n
    rw [← sumTo_mul c f n]; lib_nat

/-- Σ_{d<n+1} f d = f 0 + Σ_{d<n} f (d+1). -/
theorem sumTo_shift (f : Nat → Nat) : ∀ n, sumTo f (n + 1) = f 0 + sumTo (fun d => f (d + 1)) n
  | 0 => by show 0 + f 0 = f 0 + 0; lib_nat
  | n + 1 => by
    show sumTo f (n + 1) + f (n + 1) = f 0 + (sumTo (fun d => f (d + 1)) n + f (n + 1))
    rw [sumTo_shift f n]; lib_nat

/-- One step: Σ_{d<N+1} Sj (D+1) d C(k,d) = k · Σ_{d<N} Sj D d C(k,d) when Sj D N = 0. -/
theorem step (D k N : Nat) (hN : Sj D N = 0) :
    sumTo (fun d => Sj (D + 1) d * C k d) (N + 1) = k * sumTo (fun d => Sj D d * C k d) N := by
  rw [sumTo_shift]
  have e0 : Sj (D + 1) 0 * C k 0 = 0 := by show 0 * C k 0 = 0; lib_nat
  rw [e0, Nat.zero_add]
  -- left: Σ_{d<N} (d+1)(Sj D (d+1) + Sj D d) C(k,d+1)
  have eL : ∀ d, Sj (D + 1) (d + 1) * C k (d + 1)
      = (d + 1) * Sj D d * C k (d + 1) + (d + 1) * Sj D (d + 1) * C k (d + 1) := fun d => by
    show (d + 1) * (Sj D (d + 1) + Sj D d) * C k (d + 1) = _
    lib_nat
  rw [sumTo_ext _ _ eL N, sumTo_add]
  -- right: k Σ Sj D d C(k,d) = Σ Sj D d ((d+1) C(k,d+1) + d C(k,d))
  have eR : ∀ d, k * (Sj D d * C k d) = (d + 1) * Sj D d * C k (d + 1) + d * Sj D d * C k d := fun d => by
    rw [show k * (Sj D d * C k d) = Sj D d * (k * C k d) by lib_nat, absorb k d]
    lib_nat
  rw [sumTo_mul, sumTo_ext _ _ eR N, sumTo_add]
  -- Σ_{d<N} (d+1) Sj D (d+1) C(k,d+1) = Σ_{d<N} d Sj D d C(k,d)
  have sh := sumTo_shift (fun d => d * Sj D d * C k d) N
  have e1 : 0 * Sj D 0 * C k 0 = 0 := by lib_nat
  rw [e1, Nat.zero_add] at sh
  have last : sumTo (fun d => d * Sj D d * C k d) (N + 1) = sumTo (fun d => d * Sj D d * C k d) N := by
    show sumTo (fun d => d * Sj D d * C k d) N + N * Sj D N * C k N = _
    rw [hN]; lib_nat
  rw [last] at sh
  rw [show sumTo (fun d => (d + 1) * Sj D (d + 1) * C k (d + 1)) N = sumTo (fun d => d * Sj D d * C k d) N from sh.symm]

/-- **Stirling.** k^D = Σ_{d ≤ D} Sj D d · C(k,d). -/
theorem stirling (k : Nat) : ∀ D, k ^ D = sumTo (fun d => Sj D d * C k d) (D + 1)
  | 0 => by show 1 = 0 + 1 * C k 0; rw [C_zero_right]
  | D + 1 => by
    rw [step D k (D + 1) (Sj_hi D (D + 1) (Nat.lt_succ_self D)), ← stirling k D]
    show k ^ D * k = k * k ^ D
    exact Nat.mul_comm _ _

/-! ## Monomial moments of geometric sums -/

section Ord
variable {R : Type} (K : CRing R) (O : ORing K)

def cS (D : Nat) (d : Nat) : R := castN K (Sj D d)

def sumR (f : Nat → Nat) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sumR f n) (castN K (f n))

theorem castN_sumTo (f : Nat → Nat) : ∀ n, castN K (sumTo f n) = sumR K f n
  | 0 => rfl
  | n + 1 => by
    show castN K (sumTo f n + f n) = K.add (sumR K f n) (castN K (f n))
    rw [castN_add K (sumTo f n) (f n), castN_sumTo f n]

theorem W_cast (D k : Nat) : ∀ E, W K (cS K D) E k = sumR K (fun d => Sj D d * C k d) (E + 1) := by
  intro E
  induction E with
  | zero =>
    show K.mul (castN K (Sj D 0)) (castN K (C k 0)) = K.add K.zero (castN K (Sj D 0 * C k 0))
    rw [castN_mul K]; lib_ring
  | succ E ih =>
    show K.add (W K (cS K D) E k) (K.mul (castN K (Sj D (E + 1))) (castN K (C k (E + 1))))
      = K.add (sumR K (fun d => Sj D d * C k d) (E + 1)) (castN K (Sj D (E + 1) * C k (E + 1)))
    rw [ih, castN_mul K]

/-- Σ_{k<m} k^D ρ^k. -/
def MD (r : R) (D : Nat) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (MD r D m) (K.mul (castN K (m ^ D)) (pw K r m))

theorem MD_eq (r : R) (D : Nat) : ∀ m, MD K r D m = SW K (cS K D) r D m
  | 0 => rfl
  | m + 1 => by
    show K.add (MD K r D m) (K.mul (castN K (m ^ D)) (pw K r m)) = K.add (SW K (cS K D) r D m) (K.mul (W K (cS K D) D m) (pw K r m))
    rw [MD_eq r D m, W_cast K D m D, ← castN_sumTo K, ← stirling m D]

/-- **Monomial moments.** (1−ρ)^{D+1} Σ_{k<m} k^D ρ^k ≤ Σ_{d≤D} Sj D d ρ^d (1−ρ)^{D−d}. -/
theorem mom_fall (r : R) (hr : O.le K.zero r) (h1r : O.le K.zero (sub K K.one r)) (D m : Nat) :
    O.le (K.mul (pw K (sub K K.one r) (D + 1)) (MD K r D m)) (RB K (cS K D) r D) := by
  rw [MD_eq K r D m]
  exact poly_fall K O (cS K D) (fun d => LibLCHeat.castN_nonneg K O _) r hr h1r m D

end Ord

end LibStirlingFall

#print axioms LibStirlingFall.Sj_hi
#print axioms LibStirlingFall.absorb
#print axioms LibStirlingFall.sumTo_shift
#print axioms LibStirlingFall.step
#print axioms LibStirlingFall.stirling
#print axioms LibStirlingFall.castN_sumTo
#print axioms LibStirlingFall.W_cast
#print axioms LibStirlingFall.MD_eq
#print axioms LibStirlingFall.mom_fall

#print axioms LibStirlingFall.sumTo_ext
#print axioms LibStirlingFall.sumTo_add
#print axioms LibStirlingFall.sumTo_mul
