/-
  lib/BlockSim3.lean — T46 shared library, cycle 559: similarity + three-block upper triangular ⇒ threefold factorization of the local factor.

  Any commutative ring, M ((a+b+c)×(a+b+c)), PQ = I; if C = PMQ is a | b | c block upper triangular with diagonal blocks equal to X, Y, Z, then
    block_sim3_euler   det(I − xM) = det(I − xX) · det(I − xY) · det(I − xZ)
    block_sim3_psum    if also QP = I, then tr M^k = tr X^k + tr Y^k + tr Z^k
  (BlockSim.block_sim_euler with a | (b + c), then BlockEuler on the lower-right block with b | c.)
  Lean 4 core only, no axioms.
-/
import lib.BlockSim

namespace LibBlockSim3
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum

variable {R : Type} (K : CRing R) (a b c : Nat) (M P Q X Y Z : Nat → Nat → R)

/-- **det(I − xM) = L(X) L(Y) L(Z).** -/
theorem block_sim3_euler
    (hPQ : ∀ i j, i < a + (b + c) → j < a + (b + c) → mmul (toSemi K) (a + (b + c)) P Q i j = idM K i j)
    (hlow1 : ∀ s j, s < b + c → j < a → mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + s) j = K.zero)
    (hlow2 : ∀ s j, s < c → j < b → mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + (b + s)) (a + j) = K.zero)
    (hX : ∀ i j, i < a → j < a → mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q i j = X i j)
    (hY : ∀ i j, i < b → j < b → mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + i) (a + j) = Y i j)
    (hZ : ∀ i j, i < c → j < c → mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + (b + i)) (a + (b + j)) = Z i j)
    (x : R) :
    det K (a + (b + c)) (imx K M x) = K.mul (K.mul (det K a (imx K X x)) (det K b (imx K Y x))) (det K c (imx K Z x)) := by
  rw [LibBlockSim.block_sim_euler K a (b + c) M P Q X
      (fun i j => mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + i) (a + j)) hPQ hlow1 hX
      (fun i j _ _ => rfl) x]
  refine Eq.trans (congrArg (K.mul _) (LibBlockEuler.block_euler K b c _ x (fun i j hi hi' hj => by
    obtain ⟨s, rfl⟩ := LibNatSub.le_ex hi
    exact hlow2 s j (Nat.lt_of_add_lt_add_left hi') hj))) ?_
  have e2 : det K b (imx K (fun i j => mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + i) (a + j)) x)
      = det K b (imx K Y x) :=
    det_ext K b _ _ (fun i j hi hj => by
      show K.add (idM K i j) (K.neg (K.mul x (mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + i) (a + j)))) = _
      rw [hY i j hi hj]; rfl)
  have e3 : det K c (imx K (fun i j => (fun i j => mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + i) (a + j)) (b + i) (b + j)) x)
      = det K c (imx K Z x) :=
    det_ext K c _ _ (fun i j hi hj => by
      show K.add (idM K i j) (K.neg (K.mul x (mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + (b + i)) (a + (b + j))))) = _
      rw [hZ i j hi hj]; rfl)
  rw [e2, e3]
  generalize det K a (imx K X x) = U; generalize det K b (imx K Y x) = V; generalize det K c (imx K Z x) = W
  lib_ring

/-- **tr M^k = tr X^k + tr Y^k + tr Z^k.** -/
theorem block_sim3_psum
    (hPQ : ∀ i j, i < a + (b + c) → j < a + (b + c) → mmul (toSemi K) (a + (b + c)) P Q i j = idM K i j)
    (hQP : ∀ i j, i < a + (b + c) → j < a + (b + c) → mmul (toSemi K) (a + (b + c)) Q P i j = idM K i j)
    (hlow1 : ∀ s j, s < b + c → j < a → mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + s) j = K.zero)
    (hlow2 : ∀ s j, s < c → j < b → mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + (b + s)) (a + j) = K.zero)
    (hX : ∀ i j, i < a → j < a → mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q i j = X i j)
    (hY : ∀ i j, i < b → j < b → mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + i) (a + j) = Y i j)
    (hZ : ∀ i j, i < c → j < c → mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + (b + i)) (a + (b + j)) = Z i j)
    (k : Nat) :
    trace (toSemi K) (a + (b + c)) (mpow (toSemi K) (a + (b + c)) M k)
      = K.add (K.add (trace (toSemi K) a (mpow (toSemi K) a X k)) (trace (toSemi K) b (mpow (toSemi K) b Y k)))
          (trace (toSemi K) c (mpow (toSemi K) c Z k)) := by
  rw [LibBlockSim.block_sim_psum K a (b + c) M P Q X
      (fun i j => mmul (toSemi K) (a + (b + c)) (mmul (toSemi K) (a + (b + c)) P M) Q (a + i) (a + j)) hPQ hlow1 hX
      (fun i j _ _ => rfl) hQP k]
  rw [LibBlockPow.tr_block_pow K b c _ (fun s j hs hj => hlow2 s j hs hj) k,
    LibTracePow34.trace_congr K b _ _ (fun i hi => LibTracePowSim.mpow_congr K b _ Y hY k i i hi hi),
    LibTracePow34.trace_congr K c _ _ (fun i hi => LibTracePowSim.mpow_congr K c _ Z hZ k i i hi hi)]
  generalize trace (toSemi K) a (mpow (toSemi K) a X k) = U
  generalize trace (toSemi K) b (mpow (toSemi K) b Y k) = V
  generalize trace (toSemi K) c (mpow (toSemi K) c Z k) = W
  lib_ring

end LibBlockSim3

#print axioms LibBlockSim3.block_sim3_euler
#print axioms LibBlockSim3.block_sim3_psum
