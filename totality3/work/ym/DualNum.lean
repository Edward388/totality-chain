/-
  ym/DualNum — T45, G78m route (f), part 5b: dual numbers R[ε]/(ε²) as a DetChain.CRing on R × R.
  Every ring identity proved for an arbitrary CRing (ThetaDup2.dup_box, ThetaDup4 folds, ThetaHeat.anti_par)
  holds over the dual numbers; at y ↦ (y, y) = y(1 + ε) one has y^n ↦ (y^n, n y^n), so the ε-part of an
  identity is its logarithmic derivative y d/dy — e.g. Σ (−1)^d d² y^{d²} — with no calculus.
    D        the ring
    pw_eps   pwR (y, y) n = (y^n, n y^n)
    fst/snd of tU, tS (sums with weights 2 and signs (−1)^c)
  Lean 4 core only, no axioms.
-/
import ym.ThetaHeat

namespace DualNum

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem pext {a b c d : R} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by rw [h1, h2]

def dadd (a b : R × R) : R × R := (K.add a.1 b.1, K.add a.2 b.2)
def dmul (a b : R × R) : R × R := (K.mul a.1 b.1, K.add (K.mul a.1 b.2) (K.mul a.2 b.1))

theorem d_add_assoc : ∀ a b c : R × R, dadd K (dadd K a b) c = dadd K a (dadd K b c)
  | (_, _), (_, _), (_, _) => pext (K.add_assoc _ _ _) (K.add_assoc _ _ _)
theorem d_add_comm : ∀ a b : R × R, dadd K a b = dadd K b a
  | (_, _), (_, _) => pext (K.add_comm _ _) (K.add_comm _ _)
theorem d_zero_add : ∀ a : R × R, dadd K (K.zero, K.zero) a = a
  | (_, _) => pext (K.zero_add _) (K.zero_add _)
theorem d_add_neg : ∀ a : R × R, dadd K a (K.neg a.1, K.neg a.2) = (K.zero, K.zero)
  | (_, _) => pext (K.add_neg _) (K.add_neg _)
theorem d_mul_assoc : ∀ a b c : R × R, dmul K (dmul K a b) c = dmul K a (dmul K b c)
  | (a1, a2), (b1, b2), (c1, c2) => pext (K.mul_assoc _ _ _) (by
    show K.add (K.mul (K.mul a1 b1) c2) (K.mul (K.add (K.mul a1 b2) (K.mul a2 b1)) c1)
      = K.add (K.mul a1 (K.add (K.mul b1 c2) (K.mul b2 c1))) (K.mul a2 (K.mul b1 c1))
    lib_ring)
theorem d_mul_comm : ∀ a b : R × R, dmul K a b = dmul K b a
  | (a1, a2), (b1, b2) => pext (K.mul_comm _ _) (by
    show K.add (K.mul a1 b2) (K.mul a2 b1) = K.add (K.mul b1 a2) (K.mul b2 a1)
    lib_ring)
theorem d_one_mul : ∀ a : R × R, dmul K (K.one, K.zero) a = a
  | (a1, a2) => pext (K.one_mul _) (by
    show K.add (K.mul K.one a2) (K.mul K.zero a1) = a2
    lib_ring)
theorem d_distrib : ∀ a b c : R × R, dmul K a (dadd K b c) = dadd K (dmul K a b) (dmul K a c)
  | (a1, a2), (b1, b2), (c1, c2) => pext (K.distrib _ _ _) (by
    show K.add (K.mul a1 (K.add b2 c2)) (K.mul a2 (K.add b1 c1))
      = K.add (K.add (K.mul a1 b2) (K.mul a2 b1)) (K.add (K.mul a1 c2) (K.mul a2 c1))
    lib_ring)

/-- **the dual numbers** -/
def D : DetChain.CRing (R × R) where
  add := dadd K
  mul := dmul K
  neg := fun a => (K.neg a.1, K.neg a.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc := d_add_assoc K
  add_comm := d_add_comm K
  zero_add := d_zero_add K
  add_neg := d_add_neg K
  mul_assoc := d_mul_assoc K
  mul_comm := d_mul_comm K
  one_mul := d_one_mul K
  distrib := d_distrib K

/-- y(1 + ε) to the n is y^n (1 + n ε) -/
theorem pw_eps (y : R) : ∀ n, pwR (D K) (y, y) n = (pwR K y n, K.mul (cN K n) (pwR K y n))
  | 0 => by
    show ((K.one, K.zero) : R × R) = (K.one, K.mul K.zero K.one)
    exact pext rfl (by lib_ring)
  | n + 1 => by
    show (D K).mul (pwR (D K) (y, y) n) (y, y) = (K.mul (pwR K y n) y, K.mul (K.add K.one (cN K n)) (K.mul (pwR K y n) y))
    rw [pw_eps y n]
    show ((K.mul (pwR K y n) y, K.add (K.mul (pwR K y n) y) (K.mul (K.mul (cN K n) (pwR K y n)) y)) : R × R) = _
    exact pext rfl (by generalize pwR K y n = P; generalize cN K n = C; lib_ring)

/-- a real number is (r, 0) -/
def ofR (r : R) : R × R := (r, K.zero)

theorem sg_D : ∀ n, AltDiff.sg (D K) n = ofR K (AltDiff.sg K n)
  | 0 => rfl
  | n + 1 => by
    show (D K).neg (AltDiff.sg (D K) n) = _
    rw [sg_D n]
    show ((K.neg (AltDiff.sg K n), K.neg K.zero) : R × R) = (K.neg (AltDiff.sg K n), K.zero)
    exact pext rfl (by lib_ring)

theorem two_D : AltDiff.two (D K) = ofR K (AltDiff.two K) := by
  show ((K.add K.one K.one, K.add K.zero K.zero) : R × R) = (AltDiff.two K, K.zero)
  exact pext rfl (by lib_ring)

/-- components of U_N -/
theorem tU_D (g : Nat → R × R) : ∀ N, AltDiff.tU (D K) g N = (AltDiff.tU K (fun c => (g c).1) N, AltDiff.tU K (fun c => (g c).2) N)
  | 0 => rfl
  | N + 1 => by
    show (D K).add (AltDiff.tU (D K) g N) ((D K).mul (AltDiff.two (D K)) (g (N + 1))) = _
    rw [tU_D g N, two_D]
    show ((K.add (AltDiff.tU K (fun c => (g c).1) N) (K.mul (AltDiff.two K) (g (N + 1)).1),
        K.add (AltDiff.tU K (fun c => (g c).2) N) (K.add (K.mul (AltDiff.two K) (g (N + 1)).2) (K.mul K.zero (g (N + 1)).1))) : R × R)
      = (K.add (AltDiff.tU K (fun c => (g c).1) N) (K.mul (AltDiff.two K) (g (N + 1)).1),
        K.add (AltDiff.tU K (fun c => (g c).2) N) (K.mul (AltDiff.two K) (g (N + 1)).2))
    exact pext rfl (by
      generalize AltDiff.tU K (fun c => (g c).2) N = U; generalize (g (N + 1)).1 = a; generalize (g (N + 1)).2 = b
      lib_ring)

/-- components of T_N -/
theorem tS_D (g : Nat → R × R) : ∀ N, AltDiff.tS (D K) g N = (AltDiff.tS K (fun c => (g c).1) N, AltDiff.tS K (fun c => (g c).2) N)
  | 0 => rfl
  | N + 1 => by
    show (D K).add (AltDiff.tS (D K) g N) ((D K).mul (AltDiff.two (D K)) ((D K).mul (AltDiff.sg (D K) (N + 1)) (g (N + 1)))) = _
    rw [tS_D g N, two_D, sg_D]
    show ((K.add (AltDiff.tS K (fun c => (g c).1) N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (g (N + 1)).1)),
        K.add (AltDiff.tS K (fun c => (g c).2) N)
          (K.add (K.mul (AltDiff.two K) (K.add (K.mul (AltDiff.sg K (N + 1)) (g (N + 1)).2) (K.mul K.zero (g (N + 1)).1)))
            (K.mul K.zero (K.mul (AltDiff.sg K (N + 1)) (g (N + 1)).1)))) : R × R)
      = (K.add (AltDiff.tS K (fun c => (g c).1) N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (g (N + 1)).1)),
        K.add (AltDiff.tS K (fun c => (g c).2) N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (g (N + 1)).2)))
    exact pext rfl (by
      generalize AltDiff.tS K (fun c => (g c).2) N = U; generalize (g (N + 1)).1 = a; generalize (g (N + 1)).2 = b
      generalize AltDiff.sg K (N + 1) = s; generalize AltDiff.two K = t
      lib_ring)

end DualNum

#print axioms DualNum.pext
#print axioms DualNum.D
#print axioms DualNum.pw_eps
#print axioms DualNum.sg_D
#print axioms DualNum.two_D
#print axioms DualNum.tU_D
#print axioms DualNum.tS_D
