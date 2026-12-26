/-
  lang/LegendreJ — LGL Shimura step, piece E10 (the first modular curve with level structure: X(2) → X(1)). The
  Legendre curve y^2 = x (x − 1)(x − λ) carries a full level-2 structure (the points (0,0), (1,0), (λ,0)); its
  j-invariant is j(λ) = 256 (λ^2 − λ + 1)^3 / (λ^2 (λ − 1)^2) = Nj(λ) / Dj(λ). Changing the level structure acts by
  S_3 = GL_2(Z/2) through λ ↦ 1 − λ and λ ↦ 1/λ, and j is invariant:
      Nj(1 − λ) = Nj(λ),  Dj(1 − λ) = Dj(λ)                                     (nj_flip, dj_flip)
      λ μ = 1  ⇒  λ^6 Nj(μ) = Nj(λ),  λ^6 Dj(μ) = Dj(λ)                         (nj_inv, dj_inv)
      λ μ = 1  ⇒  Nj(μ) Dj(λ) = Nj(λ) Dj(μ)                                     (j_inv: j(1/λ) = j(λ))
  so j descends from the level-2 moduli (the λ-line) to the level-1 moduli: the forgetful map of Shimura curves
  X(2) → X(1) in its simplest case.
    c256, Q, Nj, Dj, q_flip, q_inv, nj_flip, dj_flip, nj_inv, dj_inv, j_flip, j_inv
  Lean 4 core plus lang/FrobTrace2 (for lib_ring); proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace LegendreJ

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- 256 as a ring element. -/
def c256 : R :=
  let two := K.add K.one K.one
  let four := K.mul two two
  let sixteen := K.mul four four
  K.mul sixteen sixteen

/-- λ^2 − λ + 1. -/
def Q (l : R) : R := K.add (K.add (K.mul l l) (K.neg l)) K.one

/-- the numerator 256 (λ^2 − λ + 1)^3. -/
def Nj (l : R) : R := K.mul (c256 K) (K.mul (Q K l) (K.mul (Q K l) (Q K l)))

/-- the denominator λ^2 (λ − 1)^2. -/
def Dj (l : R) : R := K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))

theorem q_flip (l : R) : Q K (K.add K.one (K.neg l)) = Q K l := by
  show K.add (K.add (K.mul (K.add K.one (K.neg l)) (K.add K.one (K.neg l))) (K.neg (K.add K.one (K.neg l)))) K.one
    = K.add (K.add (K.mul l l) (K.neg l)) K.one
  lib_ring

theorem nj_flip (l : R) : Nj K (K.add K.one (K.neg l)) = Nj K l := by
  show K.mul (c256 K) (K.mul (Q K (K.add K.one (K.neg l))) (K.mul (Q K (K.add K.one (K.neg l))) (Q K (K.add K.one (K.neg l)))))
    = K.mul (c256 K) (K.mul (Q K l) (K.mul (Q K l) (Q K l)))
  rw [q_flip K l]

theorem dj_flip (l : R) : Dj K (K.add K.one (K.neg l)) = Dj K l := by
  show K.mul (K.mul (K.add K.one (K.neg l)) (K.add K.one (K.neg l)))
      (K.mul (K.add (K.add K.one (K.neg l)) (K.neg K.one)) (K.add (K.add K.one (K.neg l)) (K.neg K.one)))
    = K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))
  lib_ring

/-- λ^2 Q(μ) = Q(λ) when λ μ = 1. -/
theorem q_inv (l m : R) (h : K.mul l m = K.one) : K.mul (K.mul l l) (Q K m) = Q K l := by
  show K.mul (K.mul l l) (K.add (K.add (K.mul m m) (K.neg m)) K.one) = K.add (K.add (K.mul l l) (K.neg l)) K.one
  have e : K.mul (K.mul l l) (K.add (K.add (K.mul m m) (K.neg m)) K.one)
      = K.add (K.add (K.mul (K.mul l m) (K.mul l m)) (K.neg (K.mul l (K.mul l m)))) (K.mul l l) := by lib_ring
  rw [e, h]
  lib_ring

theorem nj_inv (l m : R) (h : K.mul l m = K.one) :
    K.mul (K.mul (K.mul l l) (K.mul (K.mul l l) (K.mul l l))) (Nj K m) = Nj K l := by
  show K.mul (K.mul (K.mul l l) (K.mul (K.mul l l) (K.mul l l))) (K.mul (c256 K) (K.mul (Q K m) (K.mul (Q K m) (Q K m))))
    = K.mul (c256 K) (K.mul (Q K l) (K.mul (Q K l) (Q K l)))
  rw [← q_inv K l m h]
  lib_ring

theorem dj_inv (l m : R) (h : K.mul l m = K.one) :
    K.mul (K.mul (K.mul l l) (K.mul (K.mul l l) (K.mul l l))) (Dj K m) = Dj K l := by
  show K.mul (K.mul (K.mul l l) (K.mul (K.mul l l) (K.mul l l)))
      (K.mul (K.mul m m) (K.mul (K.add m (K.neg K.one)) (K.add m (K.neg K.one))))
    = K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))
  have e : K.mul (K.mul (K.mul l l) (K.mul (K.mul l l) (K.mul l l)))
      (K.mul (K.mul m m) (K.mul (K.add m (K.neg K.one)) (K.add m (K.neg K.one))))
      = K.mul (K.mul (K.mul l m) (K.mul l m))
          (K.mul (K.mul l l) (K.mul (K.add (K.mul l m) (K.neg l)) (K.add (K.mul l m) (K.neg l)))) := by lib_ring
  rw [e, h]
  lib_ring

/-- **j(1 − λ) = j(λ)** (cross-multiplied). -/
theorem j_flip (l : R) : K.mul (Nj K (K.add K.one (K.neg l))) (Dj K l) = K.mul (Nj K l) (Dj K (K.add K.one (K.neg l))) := by
  rw [nj_flip K l, dj_flip K l]

/-- **j(1/λ) = j(λ)** (cross-multiplied). -/
theorem j_inv (l m : R) (h : K.mul l m = K.one) : K.mul (Nj K m) (Dj K l) = K.mul (Nj K l) (Dj K m) := by
  rw [← nj_inv K l m h, ← dj_inv K l m h]
  lib_ring

end

end LegendreJ

#print axioms LegendreJ.c256
#print axioms LegendreJ.Q
#print axioms LegendreJ.Nj
#print axioms LegendreJ.Dj
#print axioms LegendreJ.q_flip
#print axioms LegendreJ.nj_flip
#print axioms LegendreJ.dj_flip
#print axioms LegendreJ.q_inv
#print axioms LegendreJ.nj_inv
#print axioms LegendreJ.dj_inv
#print axioms LegendreJ.j_flip
#print axioms LegendreJ.j_inv
