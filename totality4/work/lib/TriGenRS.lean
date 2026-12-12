/-
  lib/TriGenRS.lean — T46 shared library, cycle 543 (G223, G227): RS local factor of upper triangular × general matrix.

  Any commutative ring, T (n×n) upper triangular, U (m×m, m = m'+1) any matrix:
    dm_small      p < m ⇒ dm m p = (0, p)
    tri_gen_rs    L(T⊗U) = Π_{a<n} L(T_aa·U)                         (induction via KronBlock.kron_block_euler)
    tri_gen_rs2   T 2×2 upper triangular, U 2×2: L(T⊗U) = (1 − a·tr U x + a²det U x²)(1 − d·tr U x + d²det U x²)
  (If π is of Borel form, then for any σ, L(π×σ) = Π L(σ ⊗ α_a); no semisimplicity hypothesis on the right factor.)
  Lean 4 core only, no axioms.
-/
import lib.SymScale

namespace LibTriGenRS
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibDivModOwn LibTriEuler

variable {R : Type} (K : CRing R)

theorem dm_small (m' p : Nat) (hp : p < m' + 1) : dm (m' + 1) p = (0, p) := by
  have e := dm_spec m' 0 p hp
  rw [Nat.zero_mul, Nat.zero_add] at e; exact e

/-- **L(T⊗U) = Π_a L(T_aa·U)** (T upper triangular, U arbitrary). -/
theorem tri_gen_rs (m' : Nat) (T U : Nat → Nat → R) (x : R) : ∀ n, (∀ i j, j < i → i < n → T i j = K.zero) →
    det K (n * (m' + 1)) (imx K (fl (m' + 1) (kron K T U)) x)
      = prodN K (fun a => det K (m' + 1) (imx K (fun i j => K.mul (T a a) (U i j)) x)) n
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | n + 1, hT => by
    rw [LibKronBlock.kron_block_euler K n 1 m' T U x (fun i j hi hi' hj => hT i j (Nat.lt_of_lt_of_le hj hi) hi'),
      tri_gen_rs m' T U x n (fun i j hji hi => hT i j hji (Nat.lt_succ_of_lt hi)), prodN_last, Nat.one_mul]
    refine congrArg (K.mul _) ?_
    exact det_ext K (m' + 1) _ _ (fun p q hp hq => by
      show K.add (idM K p q) (K.neg (K.mul x (K.mul (T (n + (dm (m' + 1) p).1) (n + (dm (m' + 1) q).1)) (U (dm (m' + 1) p).2 (dm (m' + 1) q).2))))
        = K.add (idM K p q) (K.neg (K.mul x (K.mul (T n n) (U p q))))
      rw [dm_small m' p hp, dm_small m' q hq]; rfl)

/-- **T 2×2 upper triangular, U 2×2: L(T⊗U) = (1 − a tr U x + a² det U x²)(1 − d tr U x + d² det U x²).** -/
theorem tri_gen_rs2 (T U : Nat → Nat → R) (h10 : T 1 0 = K.zero) (x : R) :
    det K (2 * 2) (imx K (fl 2 (kron K T U)) x)
      = K.mul (K.add (K.add K.one (K.neg (K.mul (K.mul (T 0 0) (K.add (U 0 0) (U 1 1))) x)))
            (K.mul (K.mul (K.mul (T 0 0) (T 0 0)) (K.add (K.mul (U 0 0) (U 1 1)) (K.neg (K.mul (U 0 1) (U 1 0))))) (K.mul x x)))
          (K.add (K.add K.one (K.neg (K.mul (K.mul (T 1 1) (K.add (U 0 0) (U 1 1))) x)))
            (K.mul (K.mul (K.mul (T 1 1) (T 1 1)) (K.add (K.mul (U 0 0) (U 1 1)) (K.neg (K.mul (U 0 1) (U 1 0))))) (K.mul x x))) := by
  rw [tri_gen_rs K 1 T U x 2 (LibTriUnip.tri2 K T h10)]
  show K.mul (det K 2 (imx K (fun i j => K.mul (T 0 0) (U i j)) x))
    (K.mul (det K 2 (imx K (fun i j => K.mul (T 1 1) (U i j)) x)) K.one) = _
  rw [LibGL2Inv.euler2, LibGL2Inv.euler2, LibGL2Inv.tr2, LibGL2Inv.tr2, LibDet.det_two, LibDet.det_two]
  unfold det2; lib_ring

end LibTriGenRS

#print axioms LibTriGenRS.dm_small
#print axioms LibTriGenRS.tri_gen_rs
#print axioms LibTriGenRS.tri_gen_rs2
