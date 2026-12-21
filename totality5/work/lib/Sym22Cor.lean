/-
  lib/Sym22Cor.lean — T46 shared library, cycle 554 (G248, G251): corollaries of the general decomposition of Sym²⊗Sym².

  Any commutative ring, A any 2×2, d = det A:
    sym22_psum    tr(Sym²A⊗Sym²A)^k = (d²)^k + tr(d·Sym²A)^k + tr(S4 A)^k     (P, Q of Sym22 + BlockPow twice)
    sym22_twist   L(Sym²(cA)⊗Sym²(cA))(x) = L(Sym²A⊗Sym²A)(c⁴x)             (SymScale.s2_smul + TwistLocal)
  Lean 4 core only, no axioms.
-/
import lib.A3Gen

namespace LibSym22Cor
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibKron LibKronDetGen LibDivModOwn LibSym2 LibSym22

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

/-- **tr(Sym²A⊗Sym²A)^k = (d²)^k + tr(d Sym²A)^k + tr(S4 A)^k.** -/
theorem sym22_psum (k : Nat) :
    trace (toSemi K) (3 * 3) (mpow (toSemi K) (3 * 3) (fl 3 (kron K (s2 K A) (s2 K A))) k)
      = K.add (K.add (pw K (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) k)
          (trace (toSemi K) 3 (mpow (toSemi K) 3 (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (s2 K A i j)) k)))
          (trace (toSemi K) 5 (mpow (toSemi K) 5 (S4 K A) k)) := by
  show trace (toSemi K) 9 (mpow (toSemi K) 9 (M9 K A) k) = _
  have e0 : trace (toSemi K) 9 (mpow (toSemi K) 9 (M9 K A) k) = trace (toSemi K) 9 (mpow (toSemi K) 9 (mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K)) k) := by
    rw [← LibTracePowSim.tr_conj K 9 (Pm9 K) (mpow (toSemi K) 9 (M9 K A) k) (Qm9 K) (qp9 K)]
    exact LibTracePow34.trace_congr K 9 _ _ (fun i hi =>
      (LibTracePowSim.pow_conj K 9 (Pm9 K) (M9 K A) (Qm9 K) (pq9 K) (qp9 K) k i i hi hi).symm)
  rw [e0]
  show trace (toSemi K) (1 + 8) (mpow (toSemi K) (1 + 8) (mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K)) k) = _
  rw [LibBlockPow.tr_block_pow K 1 8 _ (fun s j hs hj => low1 K A (1 + s) j (Nat.le_add_right 1 s) (Nat.add_lt_add_left hs 1) hj) k]
  show K.add _ (trace (toSemi K) (3 + 5) (mpow (toSemi K) (3 + 5) (fun i j => mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K) (1 + i) (1 + j)) k)) = _
  rw [LibBlockPow.tr_block_pow K 3 5 _ (fun s j hs hj => low2 K A (3 + s) j (Nat.le_add_right 3 s) (Nat.add_lt_add_left hs 3) hj) k]
  have e1 : trace (toSemi K) 1 (mpow (toSemi K) 1 (mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K)) k) = pw K (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) k := by
    show K.add (mpow (toSemi K) 1 (mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K)) k 0 0) K.zero = _
    rw [LibTriEuler.mpow_one K (fun i j => mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K) i j) k]
    show K.add (pw K (mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K) 0 0) k) K.zero = _
    rw [c00 K A]
    generalize pw K (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) k = p; lib_ring
  have e2 := LibTracePow34.trace_congr K 3 _ _ (fun i hi =>
    LibTracePowSim.mpow_congr K 3 (fun i j => mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K) (1 + i) (1 + j)) (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (s2 K A i j))
      (fun i j hi hj => mid K A i j hi hj) k i i hi hi)
  have e3 := LibTracePow34.trace_congr K 5 _ _ (fun i hi =>
    LibTracePowSim.mpow_congr K 5 (fun i j => (fun i j => mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K) (1 + i) (1 + j)) (3 + i) (3 + j)) (S4 K A)
      (fun i j hi hj => last K A i j hi hj) k i i hi hi)
  rw [e1, e2, e3]
  generalize pw K (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) k = P
  generalize trace (toSemi K) 3 (mpow (toSemi K) 3 (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (s2 K A i j)) k) = U
  generalize trace (toSemi K) 5 (mpow (toSemi K) 5 (S4 K A) k) = W
  lib_ring

/-- **L(Sym²(cA)⊗Sym²(cA))(x) = L(Sym²A⊗Sym²A)(c⁴x).** -/
theorem sym22_twist (c x : R) :
    det K (3 * 3) (imx K (fl 3 (kron K (s2 K (fun a b => K.mul c (A a b))) (s2 K (fun a b => K.mul c (A a b))))) x)
      = det K (3 * 3) (imx K (fl 3 (kron K (s2 K A) (s2 K A))) (K.mul (K.mul (K.mul (K.mul c c) c) c) x)) := by
  rw [← LibTwistLocal.twist_euler]
  exact det_ext K _ _ _ (fun p q hp hq => by
    show K.add (idM K p q) (K.neg (K.mul x (K.mul (s2 K (fun a b => K.mul c (A a b)) (dm 3 p).1 (dm 3 q).1)
        (s2 K (fun a b => K.mul c (A a b)) (dm 3 p).2 (dm 3 q).2)))) = _
    rw [LibSymScale.s2_smul K A c _ _ (dm_lt 2 3 p hp) (dm_lt 2 3 q hq),
      LibSymScale.s2_smul K A c _ _ (dm_inv 2 p).2 (dm_inv 2 q).2]
    show _ = K.add (idM K p q) (K.neg (K.mul x (K.mul (K.mul (K.mul (K.mul c c) c) c)
      (K.mul (s2 K A (dm 3 p).1 (dm 3 q).1) (s2 K A (dm 3 p).2 (dm 3 q).2)))))
    generalize idM K p q = I; generalize s2 K A (dm 3 p).1 (dm 3 q).1 = u; generalize s2 K A (dm 3 p).2 (dm 3 q).2 = v
    lib_ring)

end LibSym22Cor

#print axioms LibSym22Cor.sym22_psum
#print axioms LibSym22Cor.sym22_twist
