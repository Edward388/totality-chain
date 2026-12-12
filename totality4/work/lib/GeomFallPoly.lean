/-
  lib/GeomFallPoly.lean — T46 shared library (G1988): geometric sums with any polynomial weight written in the falling
  binomial basis, division-free, ordered ring, 0 ≤ ρ ≤ 1.

    W c D k        Σ_{d ≤ D} c_d C(k,d)                              (the weight)
    SW c ρ D m     Σ_{k<m} W c D k · ρ^k
    RB c ρ D       Σ_{d ≤ D} c_d ρ^d (1−ρ)^{D−d}                     (RB (D+1) = (1−ρ)·RB D + c_{D+1} ρ^{D+1})
    SW_eq          SW c ρ D m = Σ_{d ≤ D} c_d · Σ_{k<m} C(k,d) ρ^k    (any commutative ring)
    poly_fall      c_d ≥ 0 ⇒ (1−ρ)^{D+1} · SW c ρ D m ≤ RB c ρ D
  (D = 2, c = (A₀, A₁, 2A₂) with k² = 2C(k,2) + C(k,1) gives LibGeomFall.quad_le.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GeomFall
import lib.GeomTau

namespace LibGeomFallPoly
open DetChain LibRing YMChain LibBinom LibGeomFall

variable {R : Type} (K : CRing R)

def W (c : Nat → R) : Nat → Nat → R
  | 0, k => K.mul (c 0) (castN K (C k 0))
  | D + 1, k => K.add (W c D k) (K.mul (c (D + 1)) (castN K (C k (D + 1))))

def SW (c : Nat → R) (r : R) (D : Nat) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (SW c r D m) (K.mul (W K c D m) (pw K r m))

/-- Σ_{d ≤ D} c_d · Tf ρ d m. -/
def WS (c : Nat → R) (r : R) : Nat → Nat → R
  | 0, m => K.mul (c 0) (Tf K r 0 m)
  | D + 1, m => K.add (WS c r D m) (K.mul (c (D + 1)) (Tf K r (D + 1) m))

def RB (c : Nat → R) (r : R) : Nat → R
  | 0 => c 0
  | D + 1 => K.add (K.mul (sub K K.one r) (RB c r D)) (K.mul (c (D + 1)) (pw K r (D + 1)))

theorem WS_succ (c : Nat → R) (r : R) (m : Nat) : ∀ D,
    WS K c r D (m + 1) = K.add (WS K c r D m) (K.mul (W K c D m) (pw K r m))
  | 0 => by
    show K.mul (c 0) (K.add (Tf K r 0 m) (K.mul (castN K (C m 0)) (pw K r m)))
      = K.add (K.mul (c 0) (Tf K r 0 m)) (K.mul (K.mul (c 0) (castN K (C m 0))) (pw K r m))
    lib_ring
  | D + 1 => by
    show K.add (WS K c r D (m + 1)) (K.mul (c (D + 1)) (K.add (Tf K r (D + 1) m) (K.mul (castN K (C m (D + 1))) (pw K r m))))
      = K.add (K.add (WS K c r D m) (K.mul (c (D + 1)) (Tf K r (D + 1) m)))
          (K.mul (K.add (W K c D m) (K.mul (c (D + 1)) (castN K (C m (D + 1))))) (pw K r m))
    rw [WS_succ c r m D]
    lib_ring

theorem SW_eq (c : Nat → R) (r : R) (D : Nat) : ∀ m, SW K c r D m = WS K c r D m
  | 0 => by
    show K.zero = WS K c r D 0
    induction D with
    | zero => show K.zero = K.mul (c 0) K.zero; lib_ring
    | succ D ih => show K.zero = K.add (WS K c r D 0) (K.mul (c (D + 1)) K.zero); rw [← ih]; lib_ring
  | m + 1 => by
    show K.add (SW K c r D m) (K.mul (W K c D m) (pw K r m)) = _
    rw [SW_eq c r D m, WS_succ K c r m D]

section Ord
variable (O : ORing K)

/-- **G1988.** c_d ≥ 0 ⇒ (1−ρ)^{D+1} Σ_{k<m} (Σ_{d≤D} c_d C(k,d)) ρ^k ≤ Σ_{d≤D} c_d ρ^d (1−ρ)^{D−d}. -/
theorem poly_fall (c : Nat → R) (hc : ∀ d, O.le K.zero (c d)) (r : R) (hr : O.le K.zero r)
    (h1r : O.le K.zero (sub K K.one r)) (m : Nat) : ∀ D,
    O.le (K.mul (pw K (sub K K.one r) (D + 1)) (SW K c r D m)) (RB K c r D)
  | 0 => by
    rw [SW_eq K c r 0 m]
    have g := LibGeomTau.mulL K O (c 0) _ _ (hc 0) (geom_fall K O r hr h1r 0 m)
    have e1 : K.mul (c 0) (K.mul (pw K (sub K K.one r) (0 + 1)) (Tf K r 0 m))
        = K.mul (pw K (sub K K.one r) (0 + 1)) (WS K c r 0 m) := by
      show _ = K.mul _ (K.mul (c 0) (Tf K r 0 m)); lib_ring
    have e2 : K.mul (c 0) (pw K r 0) = RB K c r 0 := by show K.mul (c 0) K.one = c 0; lib_ring
    rw [e1, e2] at g; exact g
  | D + 1 => by
    have ih := poly_fall c hc r hr h1r m D
    rw [SW_eq K c r D m] at ih
    rw [SW_eq K c r (D + 1) m]
    have a := LibGeomTau.mulL K O (sub K K.one r) _ _ h1r ih
    have b := LibGeomTau.mulL K O (c (D + 1)) _ _ (hc (D + 1)) (geom_fall K O r hr h1r (D + 1) m)
    have s := O.add_le_add _ _ _ _ a b
    have e1 : K.add (K.mul (sub K K.one r) (K.mul (pw K (sub K K.one r) (D + 1)) (WS K c r D m)))
        (K.mul (c (D + 1)) (K.mul (pw K (sub K K.one r) (D + 1 + 1)) (Tf K r (D + 1) m)))
        = K.mul (pw K (sub K K.one r) (D + 1 + 1)) (WS K c r (D + 1) m) := by
      show _ = K.mul (K.mul (pw K (sub K K.one r) (D + 1)) (sub K K.one r))
        (K.add (WS K c r D m) (K.mul (c (D + 1)) (Tf K r (D + 1) m)))
      show K.add _ (K.mul (c (D + 1)) (K.mul (K.mul (pw K (sub K K.one r) (D + 1)) (sub K K.one r)) (Tf K r (D + 1) m))) = _
      lib_ring
    rw [e1] at s; exact s

end Ord

end LibGeomFallPoly

#print axioms LibGeomFallPoly.WS_succ
#print axioms LibGeomFallPoly.SW_eq
#print axioms LibGeomFallPoly.poly_fall
