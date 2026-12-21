/-
  lib/CGDiag.lean — T46 shared library, cycle 486 (G147): local-factor version of Clebsch–Gordan for diagonal A.

  any commutative ring, A 2×2 diagonal (A₀₁ = A₁₀ = 0, a = A₀₀, e = A₁₁, d = ae):
    s2_diag      Sym²A = diag(a², ae, e²)                          (j, l < 3)
    A_diag       A = diag(a, e)                                    (i, k < 2)
    fl_AS        fl(A ⊗ Sym²A) = diag(γ),  γ = (a·a², a·ae, a·e², e·a², e·ae, e·e²)   (p, q < 6)
    cg_euler     det(I − x(A⊗Sym²A)) = det(I − x Sym³A) · det(I − x·dA)
  (local-factor version of A⊗Sym²A = Sym³A ⊕ det·A, diagonal (Satake) case; the general version of G142 needs a similarity matrix as well.)
  Lean 4 core only, no axioms.
-/
import lib.RSDiag

namespace LibCGDiag
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibDivModOwn LibKronDetGen LibCircDet LibEulerSum

variable {R : Type} (K : CRing R)

def sig (a e : R) (j : Nat) : R := cond (Nat.beq j 0) (K.mul a a) (cond (Nat.beq j 1) (K.mul a e) (K.mul e e))
def alp (a e : R) (i : Nat) : R := cond (Nat.beq i 0) a e

variable (A : Nat → Nat → R) (h01 : A 0 1 = K.zero) (h10 : A 1 0 = K.zero)

include h01 h10 in
theorem s2_diag (j l : Nat) (hj : j < 3) (hl : l < 3) :
    LibSym2.s2 K A j l = dg K (sig K (A 0 0) (A 1 1)) j l := by
  rcases LibSym2.three j hj with rfl | rfl | rfl <;> rcases LibSym2.three l hl with rfl | rfl | rfl
  · show (K.mul (A 0 0) (A 0 0)) = K.mul (K.mul (A 0 0) (A 0 0)) K.one
    lib_ring
  · show (K.mul (A 0 0) (A 0 1)) = K.mul (K.mul (A 0 0) (A 1 1)) K.zero
    rw [h01]; lib_ring
  · show (K.mul (A 0 1) (A 0 1)) = K.mul (K.mul (A 1 1) (A 1 1)) K.zero
    rw [h01]; lib_ring
  · show (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))) = K.mul (K.mul (A 0 0) (A 0 0)) K.zero
    rw [h10]; lib_ring
  · show (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))) = K.mul (K.mul (A 0 0) (A 1 1)) K.one
    rw [h01, h10]; lib_ring
  · show (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))) = K.mul (K.mul (A 1 1) (A 1 1)) K.zero
    rw [h01]; lib_ring
  · show (K.mul (A 1 0) (A 1 0)) = K.mul (K.mul (A 0 0) (A 0 0)) K.zero
    rw [h10]; lib_ring
  · show (K.mul (A 1 0) (A 1 1)) = K.mul (K.mul (A 0 0) (A 1 1)) K.zero
    rw [h10]; lib_ring
  · show (K.mul (A 1 1) (A 1 1)) = K.mul (K.mul (A 1 1) (A 1 1)) K.one
    lib_ring

include h01 h10 in
theorem A_diag (i k : Nat) (hi : i < 2) (hk : k < 2) : A i k = dg K (alp (A 0 0) (A 1 1)) i k := by
  rcases LibPow2.two i hi with rfl | rfl <;> rcases LibPow2.two k hk with rfl | rfl
  · show _ = K.mul (A 0 0) (idM K 0 0); rw [LibPow2.id00]; lib_ring
  · show _ = K.mul (A 1 1) (idM K 0 1); rw [LibPow2.id01, h01]; lib_ring
  · show _ = K.mul (A 0 0) (idM K 1 0); rw [LibPow2.id10, h10]; lib_ring
  · show _ = K.mul (A 1 1) (idM K 1 1); rw [LibPow2.id11]; lib_ring

include h01 h10 in
theorem fl_AS (p q : Nat) (hp : p < 3 * 2) (hq : q < 3 * 2) :
    fl 3 (kron K A (LibSym2.s2 K A)) p q
      = dg K (LibRSDiag.γ K 3 (alp (A 0 0) (A 1 1)) (sig K (A 0 0) (A 1 1))) p q := by
  rw [← LibRSDiag.fl_diag K 2 (alp (A 0 0) (A 1 1)) (sig K (A 0 0) (A 1 1)) p q]
  have hp1 := dm_lt 2 2 p (by rw [Nat.mul_comm]; exact hp)
  have hq1 := dm_lt 2 2 q (by rw [Nat.mul_comm]; exact hq)
  show K.mul (A (dm 3 p).1 (dm 3 q).1) (LibSym2.s2 K A (dm 3 p).2 (dm 3 q).2)
    = K.mul (dg K (alp (A 0 0) (A 1 1)) (dm 3 p).1 (dm 3 q).1) (dg K (sig K (A 0 0) (A 1 1)) (dm 3 p).2 (dm 3 q).2)
  rw [A_diag K A h01 h10 _ _ hp1 hq1, s2_diag K A h01 h10 _ _ (dm_inv 2 p).2 (dm_inv 2 q).2]

include h01 h10 in
/-- **Diagonal A: det(I − x(A⊗Sym²A)) = det(I − x Sym³A) · det(I − x·dA).** -/
theorem cg_euler (x : R) :
    det K (3 * 2) (imx K (fl 3 (kron K A (LibSym2.s2 K A))) x)
      = K.mul (det K 4 (LibSym3Euler.im4 K A x))
          (det K 2 (imx K (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j)) x)) := by
  have e1 : det K (3 * 2) (imx K (fl 3 (kron K A (LibSym2.s2 K A))) x)
      = det K (3 * 2) (imx K (dg K (LibRSDiag.γ K 3 (alp (A 0 0) (A 1 1)) (sig K (A 0 0) (A 1 1)))) x) :=
    det_ext K _ _ _ (fun p q hp hq => by
      show K.add (idM K p q) (K.neg (K.mul x (fl 3 (kron K A (LibSym2.s2 K A)) p q))) = K.add (idM K p q) (K.neg (K.mul x _))
      rw [fl_AS K A h01 h10 p q hp hq])
  rw [e1, LibDiagEuler.det_I_x_diag, LibSym3Euler.det_sym3_euler, LibGL2Euler.det_IxA]
  show (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (K.mul (A 0 0) (A 1 1))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (K.mul (A 0 0) (A 1 1))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1))) x))) K.one)))))) = _
  unfold LibEulerFactor2.F
  rw [h01, h10]
  generalize A 0 0 = a
  generalize A 1 1 = e
  lib_ring

end LibCGDiag

#print axioms LibCGDiag.s2_diag
#print axioms LibCGDiag.A_diag
#print axioms LibCGDiag.fl_AS
#print axioms LibCGDiag.cg_euler
