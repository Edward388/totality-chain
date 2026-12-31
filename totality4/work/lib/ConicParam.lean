/-
  lib/ConicParam.lean — T46 shared library (G2116, for agent2 G289f-4h-8): projection of a diagonal conic from a point
  on it, over any commutative ring, and the resulting map from a 2-covering (intersection of two quadrics) to a quartic.

  Q(x, y, z) = a x² + b y² + c z²,  B(P, R) = a x x' + b y y' + c z z',  P₀ with Q(P₀) = 0,
  φ(P) = Q(P)·P₀ − 2B(P₀, P)·P.
    phi_on      Q(φ P) = Q(P)²·Q(P₀); so Q(P₀) = 0 ⇒ φ P on the conic, for every P
    phi_shift   Q(P₀) = 0 ⇒ φ(P + λP₀) = φ(P)                     (φ depends only on the line P₀P)
    phi_hit     Q(P) = 0 ⇒ φ(P) = −2B(P₀, P)·P                     (every conic point is hit, up to a scalar)
    to_quartic  d₁u² + n t² = d₂v², d₁u² − n t² = d₃w², P₀ on the first conic (a, b, c) = (d₁, n, −d₂):
                for P' = (u, t, v) − λP₀ and μ = −2B(P₀, (u, t, v)):  d₃(μw)² = d₁φ_u(P')² − n φ_t(P')²
    ex5_mu, ex5 an instance for n = 5 with μ = 300
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac
import lib.IntRing

namespace LibConicParam
open DetChain LibRing

variable {R : Type} (K : CRing R)

def Q (a b c x y z : R) : R := K.add (K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y))) (K.mul c (K.mul z z))

def B (a b c x y z x' y' z' : R) : R :=
  K.add (K.add (K.mul a (K.mul x x')) (K.mul b (K.mul y y'))) (K.mul c (K.mul z z'))

/-- one coordinate of φ: Q(P)·p0 − 2B(P₀, P)·p -/
def phc (q bb p0 p : R) : R := K.add (K.mul q p0) (K.neg (K.mul (K.add bb bb) p))

theorem phi_on_id (a b c x0 y0 z0 x y z : R) :
    Q K a b c (phc K (Q K a b c x y z) (B K a b c x0 y0 z0 x y z) x0 x)
      (phc K (Q K a b c x y z) (B K a b c x0 y0 z0 x y z) y0 y)
      (phc K (Q K a b c x y z) (B K a b c x0 y0 z0 x y z) z0 z)
    = K.mul (K.mul (Q K a b c x y z) (Q K a b c x y z)) (Q K a b c x0 y0 z0) := by
  unfold phc Q B; lib_ring

/-- **φ lands on the conic.** -/
theorem phi_on (a b c x0 y0 z0 x y z : R) (h0 : Q K a b c x0 y0 z0 = K.zero) :
    Q K a b c (phc K (Q K a b c x y z) (B K a b c x0 y0 z0 x y z) x0 x)
      (phc K (Q K a b c x y z) (B K a b c x0 y0 z0 x y z) y0 y)
      (phc K (Q K a b c x y z) (B K a b c x0 y0 z0 x y z) z0 z) = K.zero := by
  rw [phi_on_id, h0]; generalize Q K a b c x y z = q; lib_ring

theorem Q_shift (a b c x0 y0 z0 x y z l : R) :
    Q K a b c (K.add x (K.mul l x0)) (K.add y (K.mul l y0)) (K.add z (K.mul l z0))
      = K.add (K.add (Q K a b c x y z) (K.mul (K.add l l) (B K a b c x0 y0 z0 x y z))) (K.mul (K.mul l l) (Q K a b c x0 y0 z0)) := by
  unfold Q B; lib_ring

theorem B_shift (a b c x0 y0 z0 x y z l : R) :
    B K a b c x0 y0 z0 (K.add x (K.mul l x0)) (K.add y (K.mul l y0)) (K.add z (K.mul l z0))
      = K.add (B K a b c x0 y0 z0 x y z) (K.mul l (Q K a b c x0 y0 z0)) := by
  unfold Q B; lib_ring

/-- **φ is constant on lines through P₀** (coordinate p of P, p0 of P₀). -/
theorem phi_shift (a b c x0 y0 z0 x y z l p0 p : R) (h0 : Q K a b c x0 y0 z0 = K.zero) :
    phc K (Q K a b c (K.add x (K.mul l x0)) (K.add y (K.mul l y0)) (K.add z (K.mul l z0)))
        (B K a b c x0 y0 z0 (K.add x (K.mul l x0)) (K.add y (K.mul l y0)) (K.add z (K.mul l z0))) p0 (K.add p (K.mul l p0))
      = phc K (Q K a b c x y z) (B K a b c x0 y0 z0 x y z) p0 p := by
  rw [Q_shift, B_shift, h0]
  unfold phc
  generalize Q K a b c x y z = q; generalize B K a b c x0 y0 z0 x y z = bb
  lib_ring

/-- **Every conic point is hit** (up to the scalar −2B(P₀, P)). -/
theorem phi_hit (a b c x0 y0 z0 x y z p0 p : R) (h : Q K a b c x y z = K.zero) :
    phc K (Q K a b c x y z) (B K a b c x0 y0 z0 x y z) p0 p = K.mul (K.neg (K.add (B K a b c x0 y0 z0 x y z) (B K a b c x0 y0 z0 x y z))) p := by
  rw [h]; unfold phc; generalize B K a b c x0 y0 z0 x y z = bb; lib_ring

/-- **From the 2-covering to the quartic.** First quadric d₁u² + n t² − d₂v² = 0 with point P₀ = (u₀, t₀, v₀),
  second d₁u² − n t² = d₃w²; P' = (u, t, v) − λP₀, μ = −2B(P₀, (u, t, v)). -/
theorem to_quartic (d1 d2 d3 n u0 t0 v0 u t v w l : R)
    (h0 : Q K d1 n (K.neg d2) u0 t0 v0 = K.zero)
    (h1 : Q K d1 n (K.neg d2) u t v = K.zero)
    (h2 : K.add (K.mul d1 (K.mul u u)) (K.neg (K.mul n (K.mul t t))) = K.mul d3 (K.mul w w)) :
    K.mul d3 (K.mul (K.mul (K.neg (K.add (B K d1 n (K.neg d2) u0 t0 v0 u t v) (B K d1 n (K.neg d2) u0 t0 v0 u t v))) w)
        (K.mul (K.neg (K.add (B K d1 n (K.neg d2) u0 t0 v0 u t v) (B K d1 n (K.neg d2) u0 t0 v0 u t v))) w))
      = K.add (K.mul d1 (K.mul
          (phc K (Q K d1 n (K.neg d2) (K.add u (K.mul (K.neg l) u0)) (K.add t (K.mul (K.neg l) t0)) (K.add v (K.mul (K.neg l) v0)))
            (B K d1 n (K.neg d2) u0 t0 v0 (K.add u (K.mul (K.neg l) u0)) (K.add t (K.mul (K.neg l) t0)) (K.add v (K.mul (K.neg l) v0))) u0
            (K.add u (K.mul (K.neg l) u0)))
          (phc K (Q K d1 n (K.neg d2) (K.add u (K.mul (K.neg l) u0)) (K.add t (K.mul (K.neg l) t0)) (K.add v (K.mul (K.neg l) v0)))
            (B K d1 n (K.neg d2) u0 t0 v0 (K.add u (K.mul (K.neg l) u0)) (K.add t (K.mul (K.neg l) t0)) (K.add v (K.mul (K.neg l) v0))) u0
            (K.add u (K.mul (K.neg l) u0)))))
        (K.neg (K.mul n (K.mul
          (phc K (Q K d1 n (K.neg d2) (K.add u (K.mul (K.neg l) u0)) (K.add t (K.mul (K.neg l) t0)) (K.add v (K.mul (K.neg l) v0)))
            (B K d1 n (K.neg d2) u0 t0 v0 (K.add u (K.mul (K.neg l) u0)) (K.add t (K.mul (K.neg l) t0)) (K.add v (K.mul (K.neg l) v0))) t0
            (K.add t (K.mul (K.neg l) t0)))
          (phc K (Q K d1 n (K.neg d2) (K.add u (K.mul (K.neg l) u0)) (K.add t (K.mul (K.neg l) t0)) (K.add v (K.mul (K.neg l) v0)))
            (B K d1 n (K.neg d2) u0 t0 v0 (K.add u (K.mul (K.neg l) u0)) (K.add t (K.mul (K.neg l) t0)) (K.add v (K.mul (K.neg l) v0))) t0
            (K.add t (K.mul (K.neg l) t0)))))) := by
  -- P' = P + (−λ)P₀ : φ(P') = φ(P) = μ·P
  have su : ∀ p0 p, phc K (Q K d1 n (K.neg d2) (K.add u (K.mul (K.neg l) u0)) (K.add t (K.mul (K.neg l) t0)) (K.add v (K.mul (K.neg l) v0)))
      (B K d1 n (K.neg d2) u0 t0 v0 (K.add u (K.mul (K.neg l) u0)) (K.add t (K.mul (K.neg l) t0)) (K.add v (K.mul (K.neg l) v0))) p0
      (K.add p (K.mul (K.neg l) p0))
      = K.mul (K.neg (K.add (B K d1 n (K.neg d2) u0 t0 v0 u t v) (B K d1 n (K.neg d2) u0 t0 v0 u t v))) p := fun p0 p => by
    rw [phi_shift K d1 n (K.neg d2) u0 t0 v0 u t v (K.neg l) p0 p h0]
    exact phi_hit K d1 n (K.neg d2) u0 t0 v0 u t v p0 p h1
  rw [su u0 u, su t0 t]
  generalize K.neg (K.add (B K d1 n (K.neg d2) u0 t0 v0 u t v) (B K d1 n (K.neg d2) u0 t0 v0 u t v)) = m
  have e : K.add (K.mul d1 (K.mul (K.mul m u) (K.mul m u))) (K.neg (K.mul n (K.mul (K.mul m t) (K.mul m t))))
      = K.mul (K.mul m m) (K.add (K.mul d1 (K.mul u u)) (K.neg (K.mul n (K.mul t t)))) := by lib_ring
  rw [e, h2]; lib_ring

/-- Example (congruent number n = 5, (d₁, d₂, d₃) = (1, 5, 5)): P = (−15, 6, 9), w = 3 on both quadrics, P₀ = (−15, −2, 7)
  on the first; μ = −2B(P₀, P) = 300 ≠ 0, so the quartic point is nontrivial. -/
theorem ex5_mu : B LibInt.intR 1 5 (-5) (-15) (-2) 7 (-15) 6 9 = -150 := by decide

/-- P' = P − P₀ = (0, 8, 2): φ(P') = μ·P = (−4500, 1800, 2700), and (φ_u, φ_t, μw) = (−4500, 1800, 900) is on the quartic
  5W² = φ_u² − 5φ_t². -/
theorem ex5 : phc LibInt.intR (Q LibInt.intR 1 5 (-5) 0 8 2) (B LibInt.intR 1 5 (-5) (-15) (-2) 7 0 8 2) (-15) 0 = -4500 ∧
    phc LibInt.intR (Q LibInt.intR 1 5 (-5) 0 8 2) (B LibInt.intR 1 5 (-5) (-15) (-2) 7 0 8 2) (-2) 8 = 1800 ∧
    phc LibInt.intR (Q LibInt.intR 1 5 (-5) 0 8 2) (B LibInt.intR 1 5 (-5) (-15) (-2) 7 0 8 2) 7 2 = 2700 ∧
    (5 : Int) * (900 * 900) = (-4500) * (-4500) - 5 * (1800 * 1800) := by decide

end LibConicParam

#print axioms LibConicParam.phi_on
#print axioms LibConicParam.phi_shift
#print axioms LibConicParam.phi_hit
#print axioms LibConicParam.to_quartic
#print axioms LibConicParam.ex5_mu
#print axioms LibConicParam.ex5

#print axioms LibConicParam.phi_on_id
#print axioms LibConicParam.Q_shift
#print axioms LibConicParam.B_shift
