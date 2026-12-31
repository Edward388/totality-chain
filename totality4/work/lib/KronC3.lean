/-
  lib/KronC3.lean — T46 shared library, cycle 621 (G382, G383): x³ coefficient of Kronecker products (6× form) and 2×2 coefficients.

  Any commutative ring, A (n'+1)², B (m'+1)², a, e, g = tr, e2, e3 of (A), b, f, h = same of (B):
    tr_cube_kron  tr((A⊗B)³) = tr A³ · tr B³
    e3_kron6      6e3(A⊗B) = 6(a³h + b³g + ab·ef − 3aeh − 3bfg + 3gh)
    c_two         2×2: c₁ = t, c₂ = d  (CharPolyC)
  Lean 4 core only, no axioms.
-/
import lib.OrbitGen

namespace LibKronC3
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibKronDetGen LibCharQuad LibE3Rec

variable {R : Type} (K : CRing R)

theorem tr_cube_kron (n' m' : Nat) (A B : Nat → Nat → R) :
    trace (toSemi K) ((m' + 1) * (n' + 1)) (mmul (toSemi K) ((m' + 1) * (n' + 1)) (mmul (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) (fl (m' + 1) (kron K A B))) (fl (m' + 1) (kron K A B)))
      = K.mul (trace (toSemi K) (n' + 1) (mmul (toSemi K) (n' + 1) (mmul (toSemi K) (n' + 1) A A) A))
          (trace (toSemi K) (m' + 1) (mmul (toSemi K) (m' + 1) (mmul (toSemi K) (m' + 1) B B) B)) := by
  rw [LibE3Sim.tr_cube, LibE3Sim.tr_cube K (n' + 1) A, LibE3Sim.tr_cube K (m' + 1) B]
  exact LibKronPowFlat.tr_fl_pow K n' m' A B 3

def six : R := K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one

/-- **6e3(A⊗B) = 6(a³h + b³g + ab·ef − 3aeh − 3bfg + 3gh).** -/
theorem e3_kron6 (n' m' : Nat) (A B : Nat → Nat → R) :
    K.mul (six K) (e3 K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)))
      = K.mul (six K) (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (trace (toSemi K) (n' + 1) A) (trace (toSemi K) (n' + 1) A)) (trace (toSemi K) (n' + 1) A)) (e3 K (m' + 1) B)) (K.mul (K.mul (K.mul (trace (toSemi K) (m' + 1) B) (trace (toSemi K) (m' + 1) B)) (trace (toSemi K) (m' + 1) B)) (e3 K (n' + 1) A))) (K.mul (K.mul (trace (toSemi K) (n' + 1) A) (trace (toSemi K) (m' + 1) B)) (K.mul (e2 K (n' + 1) A) (e2 K (m' + 1) B)))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (trace (toSemi K) (n' + 1) A) (K.mul (e2 K (n' + 1) A) (e3 K (m' + 1) B)))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (trace (toSemi K) (m' + 1) B) (K.mul (e2 K (m' + 1) B) (e3 K (n' + 1) A)))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (e3 K (n' + 1) A) (e3 K (m' + 1) B)))) := by
  have hX := LibNewtonGen3.newton3 K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B))
  have hA := LibNewtonGen3.newton3 K (n' + 1) A
  have hB := LibNewtonGen3.newton3 K (m' + 1) B
  have h2 := LibE2Kron.e2_kron2 K n' m' A B
  rw [tr_cube_kron, LibSU2Trace.tr_kron_flat, hA, hB] at hX
  generalize e3 K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) = x3 at hX ⊢
  generalize e2 K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) = x2 at hX h2 ⊢
  generalize trace (toSemi K) (n' + 1) A = a at hX h2 ⊢; generalize trace (toSemi K) (m' + 1) B = b at hX h2 ⊢
  generalize e2 K (n' + 1) A = e at hX h2 ⊢; generalize e2 K (m' + 1) B = f at hX h2 ⊢
  generalize e3 K (n' + 1) A = g at hX ⊢; generalize e3 K (m' + 1) B = h at hX ⊢
  unfold six
  have ex : K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) x3
      = K.add (K.mul (K.add K.one K.one) (K.add (K.mul (K.add (K.add (K.mul (K.mul a a) a) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a e)))) (K.mul (K.add (K.add K.one K.one) K.one) g)) (K.add (K.add (K.mul (K.mul b b) b) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul b f)))) (K.mul (K.add (K.add K.one K.one) K.one) h))) (K.neg (K.mul (K.mul (K.mul a b) (K.mul a b)) (K.mul a b)))))
          (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul a b) (K.mul (K.add K.one K.one) x2))) := by
    rw [hX]; lib_ring
  rw [ex, h2]
  lib_ring

theorem c_two (M : Nat → Nat → R) :
    LibCharPolyC.c K 1 2 M = K.add (M 0 0) (M 1 1) ∧ LibCharPolyC.c K 2 2 M = K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0))) := by
  refine ⟨?_, ?_⟩
  · rw [LibCharPolyC.c1]; show K.add (M 0 0) (K.add (M 1 1) K.zero) = _; lib_ring
  · rw [LibCharPolyC.c2, LibE2Small.e2_two]

end LibKronC3

#print axioms LibKronC3.e3_kron6
#print axioms LibKronC3.c_two

#print axioms LibKronC3.tr_cube_kron
