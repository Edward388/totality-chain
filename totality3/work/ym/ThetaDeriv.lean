/-
  ym/ThetaDeriv — T45, G78m route (f), part 5c: the duplication identity for the logarithmic derivatives.
    dup_exact   (any commutative ring) ϑ₃⁽ᴺ⁾(y) ϑ₄⁽ᴺ⁾(y) = ϑ₄⁽ᴺ⁾(y²)² + Σ_{p≤2N} E_p (V_p − T_N)
    dup_deriv   its ε-part over the dual numbers at y(1 + ε): with g = y^{c²}, g′ = c² y^{c²}, h = y^{2c²},
                h′ = 2c² y^{2c²}:   U(g) T(g′) + U(g′) T(g) = T(h) T(h′) + T(h′) T(h) + Err′,
                Err′ = ε-part of the box error.
  Lean 4 core only, no axioms.
-/
import ym.DualNum

namespace ThetaDeriv

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 ThetaDup3 ThetaDup4 ThetaDup5 DualNum

variable {R : Type} (K : DetChain.CRing R)

/-- **the box identity, ring version** -/
theorem dup_exact (y : R) (N : Nat) :
    K.mul (AltDiff.tU K (fun c => pwR K y (c * c)) N) (AltDiff.tS K (fun c => pwR K y (c * c)) N)
      = K.add (K.mul (AltDiff.tS K (f2 K y) N) (AltDiff.tS K (f2 K y) N))
          (QBinom.sumN K (fun p => K.mul (E K y N p) (K.add (V K y N p) (K.neg (AltDiff.tS K (f2 K y) N)))) (2 * N + 1)) := by
  rw [← dot_xs, ← dot_ys, dup_box]
  have hs : ∀ p, K.mul (E K y N p) (V K y N p)
      = K.add (K.mul (E K y N p) (AltDiff.tS K (f2 K y) N))
          (K.mul (E K y N p) (K.add (V K y N p) (K.neg (AltDiff.tS K (f2 K y) N)))) := fun p => by
    generalize E K y N p = e; generalize V K y N p = v; generalize AltDiff.tS K (f2 K y) N = t
    lib_ring
  rw [QBinom.sumN_ext K _ _ hs, QBinom.sumN_add, sumN_mulc]
  have hE : QBinom.sumN K (E K y N) (2 * N + 1) = AltDiff.tS K (f2 K y) N := sum_E K y N
  show K.add (K.mul (QBinom.sumN K (E K y N) (2 * N + 1)) _) _ = _
  rw [hE]

/-- components of a sum over the dual numbers -/
theorem sumN_D (h : Nat → R × R) : ∀ n, QBinom.sumN (D K) h n = (QBinom.sumN K (fun p => (h p).1) n, QBinom.sumN K (fun p => (h p).2) n)
  | 0 => rfl
  | n + 1 => by
    show (D K).add (QBinom.sumN (D K) h n) (h n) = _
    rw [sumN_D h n]
    rfl

theorem tU_ext (f g : Nat → R) (h : ∀ c, f c = g c) : ∀ N, AltDiff.tU K f N = AltDiff.tU K g N
  | 0 => h 0
  | N + 1 => by
    show K.add (AltDiff.tU K f N) (K.mul (AltDiff.two K) (f (N + 1))) = K.add (AltDiff.tU K g N) (K.mul (AltDiff.two K) (g (N + 1)))
    rw [tU_ext f g h N, h (N + 1)]

theorem pw1 (y : R) (n : Nat) : (pwR (D K) (y, y) n).1 = pwR K y n := by rw [pw_eps]
theorem pw2 (y : R) (n : Nat) : (pwR (D K) (y, y) n).2 = K.mul (cN K n) (pwR K y n) := by rw [pw_eps]

/-- the box error over the dual numbers -/
def errD (y : R) (N : Nat) : R × R :=
  QBinom.sumN (D K) (fun p => (D K).mul (E (D K) (y, y) N p)
    ((D K).add (V (D K) (y, y) N p) ((D K).neg (AltDiff.tS (D K) (f2 (D K) (y, y)) N)))) (2 * N + 1)

/-- **the derivative duplication identity** -/
theorem dup_deriv (y : R) (N : Nat) :
    K.add (K.mul (AltDiff.tU K (fun c => pwR K y (c * c)) N) (AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N))
        (K.mul (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N) (AltDiff.tS K (fun c => pwR K y (c * c)) N))
      = K.add (K.add (K.mul (AltDiff.tS K (f2 K y) N) (AltDiff.tS K (fun c => K.mul (cN K (2 * (c * c))) (pwR K y (2 * (c * c)))) N))
            (K.mul (AltDiff.tS K (fun c => K.mul (cN K (2 * (c * c))) (pwR K y (2 * (c * c)))) N) (AltDiff.tS K (f2 K y) N)))
          (errD K y N).2 := by
  have e0 : (D K).mul (AltDiff.tU (D K) (fun c => pwR (D K) (y, y) (c * c)) N) (AltDiff.tS (D K) (fun c => pwR (D K) (y, y) (c * c)) N)
      = (D K).add ((D K).mul (AltDiff.tS (D K) (f2 (D K) (y, y)) N) (AltDiff.tS (D K) (f2 (D K) (y, y)) N)) (errD K y N) :=
    dup_exact (D K) (y, y) N
  have e := congrArg Prod.snd e0
  rw [tU_D, tS_D, tS_D] at e
  rw [tU_ext K (fun c => (pwR (D K) (y, y) (c * c)).1) _ (fun c => pw1 K y (c * c)),
    tU_ext K (fun c => (pwR (D K) (y, y) (c * c)).2) _ (fun c => pw2 K y (c * c)),
    ThetaBound.tS_ext K (fun c => (pwR (D K) (y, y) (c * c)).1) _ (fun c => pw1 K y (c * c)),
    ThetaBound.tS_ext K (fun c => (pwR (D K) (y, y) (c * c)).2) _ (fun c => pw2 K y (c * c)),
    ThetaBound.tS_ext K (fun c => (f2 (D K) (y, y) c).1) _ (fun c => pw1 K y (2 * (c * c))),
    ThetaBound.tS_ext K (fun c => (f2 (D K) (y, y) c).2) _ (fun c => pw2 K y (2 * (c * c)))] at e
  exact e

end ThetaDeriv

#print axioms ThetaDeriv.dup_exact
#print axioms ThetaDeriv.sumN_D
#print axioms ThetaDeriv.tU_ext
#print axioms ThetaDeriv.pw1
#print axioms ThetaDeriv.pw2
#print axioms ThetaDeriv.errD
#print axioms ThetaDeriv.dup_deriv
