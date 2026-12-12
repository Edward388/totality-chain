/-
  lib/CMNormHom.lean — T46 shared library (G2267, G2268, for agent1 T48/T50 (Hecke characters of imaginary quadratic
  fields)): the algebra behind the normalization and the Hecke relations of CM theta series, in R[θ]/(θ² − tθ + n)
  (lib/QuadT.tR) over any commutative ring R.
    res h x = x₁ + h x₂ (the residue map θ ↦ h)
    res_mul      res(xy) = res x · res y − x₂y₂ (h² − th + n)       (a ring map mod d when d ∣ h² − th + n)
    res_mul_d    t = 1, n = k, h = 2k, d = 4k − 1:  res(xy) = res x · res y − d·(k x₂y₂)   (ℤ[(1+√−d)/2] → ℤ/d)
    trT x = 2x₁ + t x₂ (trace),  N = nT (lib/QuadT)
    tr_mul_conj  tr(xy) + tr(x ȳ) = tr x · tr y                       (a_{pq} = aₚa_q for split p ≠ q)
    tr_sq        tr(x²) + N x = tr(x)² − N x, i.e. tr(x²) = tr(x)² − 2N x  (a_{p²} = aₚ² − p: π² + π̄² + ππ̄)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.QuadT

namespace LibCMNormHom
open DetChain LibRing LibQuadT

variable {R : Type} (K : CRing R) (t n : R)

def res (h : R) (x : R × R) : R := K.add x.1 (K.mul h x.2)

def trT (x : R × R) : R := K.add (K.add x.1 x.1) (K.mul t x.2)

theorem res_mul (h : R) (x y : R × R) :
    res K h ((tR K t n).mul x y) =
      sub K (K.mul (res K h x) (res K h y)) (K.mul (K.mul x.2 y.2) (K.add (sub K (K.mul h h) (K.mul t h)) n)) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, e⟩ := y
  show K.add (K.add (K.mul a c) (K.neg (K.mul n (K.mul b e))))
      (K.mul h (K.add (K.add (K.mul a e) (K.mul b c)) (K.mul t (K.mul b e)))) = _
  dsimp only [res, sub]; lib_ring

/-- **ℤ[ω] → ℤ/d is multiplicative** (t = 1, n = k, h = 2k, d = 4k − 1): normalized elements are closed under products. -/
theorem res_mul_d (k : R) (x y : R × R) :
    res K (K.add k k) ((tR K K.one k).mul x y) =
      sub K (K.mul (res K (K.add k k) x) (res K (K.add k k) y))
        (K.mul (sub K (K.add (K.add k k) (K.add k k)) K.one) (K.mul k (K.mul x.2 y.2))) := by
  rw [res_mul]; dsimp only [sub]; lib_ring

/-- **tr(xy) + tr(xȳ) = tr x · tr y** -/
theorem tr_mul_conj (x y : R × R) :
    K.add (trT K t ((tR K t n).mul x y)) (trT K t ((tR K t n).mul x (cjT K t y))) = K.mul (trT K t x) (trT K t y) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, e⟩ := y
  show K.add (trT K t (K.add (K.mul a c) (K.neg (K.mul n (K.mul b e))),
      K.add (K.add (K.mul a e) (K.mul b c)) (K.mul t (K.mul b e))))
    (trT K t (K.add (K.mul a (K.add c (K.mul t e))) (K.neg (K.mul n (K.mul b (K.neg e)))),
      K.add (K.add (K.mul a (K.neg e)) (K.mul b (K.add c (K.mul t e)))) (K.mul t (K.mul b (K.neg e))))) = _
  dsimp only [trT]; lib_ring

/-- **tr(x²) = tr(x)² − 2N(x)** -/
theorem tr_sq (x : R × R) :
    trT K t ((tR K t n).mul x x) = sub K (K.mul (trT K t x) (trT K t x)) (K.add (nT K t n x) (nT K t n x)) := by
  obtain ⟨a, b⟩ := x
  show trT K t (K.add (K.mul a a) (K.neg (K.mul n (K.mul b b))),
      K.add (K.add (K.mul a b) (K.mul b a)) (K.mul t (K.mul b b))) = _
  dsimp only [trT, nT, sub]; lib_ring

end LibCMNormHom

#print axioms LibCMNormHom.res_mul
#print axioms LibCMNormHom.res_mul_d
#print axioms LibCMNormHom.tr_mul_conj
#print axioms LibCMNormHom.tr_sq
