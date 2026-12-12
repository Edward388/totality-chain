/-
  lib/AdjLocal.lean — T46 shared library, cycle 581 (G293′): local factor of the adjoint lift Ad = Sym² ⊗ det⁻¹ (matrix version of agent1 lang/AdjointLocal).

  Any commutative ring, A any 2×2, t = tr A, d = det A, e (candidate inverse of d), u = de:
    adj_general   det(I − (ex) Sym²A) = 1 − (t²e − u)x + u(t²e − u)x² − u³x³
    adj_local     de = 1 ⇒ det(I − (ex) Sym²A) = (1 − x)(1 − (t²e − 2)x + x²)      (Satake form of the Gelbart–Jacquet adjoint lift)
  (x ↦ ex in SU2Adams.sym2_euler_chi.)
  Lean 4 core only, no axioms.
-/
import lib.Det5

namespace LibAdjLocal
open DetChain LibRing LibDet LibEulerSum LibSU2Char

variable {R : Type} (K : CRing R) (A : Nat → Nat → R) (e x : R)

theorem adj_general : det K 3 (imx K (LibSym2.s2 K A) (K.mul e x)) = K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) e) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) e))) x))) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) e) (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) e) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) e)))) (K.mul x x))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) e) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) e)) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) e)) (K.mul (K.mul x x) x))) := by
  rw [LibSU2Adams.sym2_euler_chi]
  show K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one))) (K.mul e x)))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one)))) (K.mul (K.mul e x) (K.mul e x)))) (K.neg (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.mul (K.mul e x) (K.mul e x)) (K.mul e x)))) = _
  generalize (K.add (A 0 0) (A 1 1)) = t
  generalize (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) = d
  lib_ring

theorem adj_local (h : K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) e = K.one) : det K 3 (imx K (LibSym2.s2 K A) (K.mul e x)) = K.mul (K.add K.one (K.neg x)) (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) e) (K.neg (K.add K.one K.one))) x))) (K.mul x x)) := by
  rw [adj_general, h]
  generalize (K.add (A 0 0) (A 1 1)) = t
  lib_ring

end LibAdjLocal

#print axioms LibAdjLocal.adj_general
#print axioms LibAdjLocal.adj_local
