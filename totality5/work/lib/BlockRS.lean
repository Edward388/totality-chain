/-
  lib/BlockRS.lean — T46 shared library, cycle 545 (G228, G230): block upper triangular × general, agreement of the two upper-triangular RS formulas.

  Any commutative ring:
    block_rs_last   M ((n+1)×(n+1)) with last row 0 before the diagonal, U arbitrary: L(M⊗U) = L(M|_n ⊗ U) · L(M_nn·U)
    rs_agree        T, U upper triangular: Π_a L(T_aa·U) of TriGenRS = Π_aΠ_b(1 − T_aa U_bb x) of KronTri
  Lean 4 core only, no axioms.
-/
import lib.GenTriRS

namespace LibBlockRS
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibDivModOwn

variable {R : Type} (K : CRing R)

/-- **L(M⊗U) = L(M|_n⊗U) L(M_nn U)** (last row block upper triangular, U arbitrary). -/
theorem block_rs_last (n m' : Nat) (M U : Nat → Nat → R) (hM : ∀ j, j < n → M n j = K.zero) (x : R) :
    det K ((n + 1) * (m' + 1)) (imx K (fl (m' + 1) (kron K M U)) x)
      = K.mul (det K (n * (m' + 1)) (imx K (fl (m' + 1) (kron K M U)) x))
          (det K (m' + 1) (imx K (fun i j => K.mul (M n n) (U i j)) x)) := by
  rw [LibKronBlock.kron_block_euler K n 1 m' M U x (fun i j hi hi' hj => by
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi') hi
      subst e; exact hM j hj), Nat.one_mul]
  refine congrArg (K.mul _) ?_
  exact det_ext K (m' + 1) _ _ (fun p q hp hq => by
    show K.add (idM K p q) (K.neg (K.mul x (K.mul (M (n + (dm (m' + 1) p).1) (n + (dm (m' + 1) q).1)) (U (dm (m' + 1) p).2 (dm (m' + 1) q).2))))
      = K.add (idM K p q) (K.neg (K.mul x (K.mul (M n n) (U p q))))
    rw [LibTriGenRS.dm_small m' p hp, LibTriGenRS.dm_small m' q hq]; rfl)

/-- **Agreement of the two upper-triangular RS formulas.** -/
theorem rs_agree (n m' : Nat) (T U : Nat → Nat → R) (hU : ∀ i j, j < i → i < m' + 1 → U i j = K.zero) (x : R) :
    prodN K (fun a => det K (m' + 1) (imx K (fun i j => K.mul (T a a) (U i j)) x)) n
      = prodN K (fun a => prodN K (fun b => K.add K.one (K.neg (K.mul (K.mul (T a a) (U b b)) x))) (m' + 1)) n :=
  LibKronTri.prodN_ext K n _ _ (fun a _ => LibTwistLocal.twist_tri K (T a a) (m' + 1) U hU x)

end LibBlockRS

#print axioms LibBlockRS.block_rs_last
#print axioms LibBlockRS.rs_agree
