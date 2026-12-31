/-
  lib/KronConj.lean — T46 shared library, cycle 492 (G151b): similarity of A⊗Sym²A (6×6 flattening).

  Any commutative ring, P, Q, A 2×2, PQ = I (i, j < 2), fl = KronDetGen.fl 3 (6 = 3·2):
    fl_kron_mul    fl(X⊗Y)·fl(Z⊗W) = fl(XZ ⊗ YW)                        (entrywise)
    pq6            fl(P⊗Sym²P)·fl(Q⊗Sym²Q) = I                          (p, q < 6)
    conj6          fl(P⊗Sym²P)·fl(A⊗Sym²A)·fl(Q⊗Sym²Q) = fl(PAQ ⊗ Sym²(PAQ))   (p, q < 6)
    cg_conj_det    det(I − x fl(PAQ ⊗ Sym²(PAQ))) = det(I − x fl(A⊗Sym²A))
  Lean 4 core only, no axioms.
-/
import lib.SymConj

namespace LibKronConj
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibDivModOwn LibKronDetGen LibEulerSum LibSym2

variable {R : Type} (K : CRing R)

theorem fl_kron_mul (X Y Z W : Nat → Nat → R) (p q : Nat) :
    mmul (toSemi K) (3 * 2) (fl 3 (kron K X Y)) (fl 3 (kron K Z W)) p q
      = fl 3 (kron K (mmul (toSemi K) 2 X Z) (mmul (toSemi K) 3 Y W)) p q := by
  refine Eq.trans (fl_mul K 1 2 (kron K X Y) (kron K Z W) p q) ?_
  exact mixed K 2 3 X Y Z W _ _ _ _

variable (P Q A : Nat → Nat → R) (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)

theorem rng_dm (p : Nat) (hp : p < 3 * 2) : (dm 3 p).1 < 2 ∧ (dm 3 p).2 < 3 :=
  ⟨dm_lt 2 2 p (by rw [Nat.mul_comm]; exact hp), (dm_inv 2 p).2⟩

include hPQ in
theorem pq6 (p q : Nat) (hp : p < 3 * 2) (hq : q < 3 * 2) :
    mmul (toSemi K) (3 * 2) (fl 3 (kron K P (s2 K P))) (fl 3 (kron K Q (s2 K Q))) p q = idM K p q := by
  rw [fl_kron_mul]
  have ⟨hp1, hp2⟩ := rng_dm p hp
  have ⟨hq1, hq2⟩ := rng_dm q hq
  show K.mul (mmul (toSemi K) 2 P Q (dm 3 p).1 (dm 3 q).1) (mmul (toSemi K) 3 (s2 K P) (s2 K Q) (dm 3 p).2 (dm 3 q).2) = _
  rw [hPQ _ _ hp1 hq1, ← s2_mul K P Q _ _ hp2 hq2, s2_congr K _ (idM K) (fun a b ha hb => hPQ a b ha hb),
    LibSymConj.s2_id K _ _ hp2 hq2, LibKronEuler.id_split K 2 p q]

theorem conj6 (p q : Nat) (hp : p < 3 * 2) (hq : q < 3 * 2) :
    mmul (toSemi K) (3 * 2) (mmul (toSemi K) (3 * 2) (fl 3 (kron K P (s2 K P))) (fl 3 (kron K A (s2 K A)))) (fl 3 (kron K Q (s2 K Q))) p q
      = fl 3 (kron K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q))) p q := by
  refine Eq.trans (LibAdj.mmul_congr_l K (3 * 2) _ (fl 3 (kron K (mmul (toSemi K) 2 P A) (mmul (toSemi K) 3 (s2 K P) (s2 K A))))
    _ p q (fun l _ => fl_kron_mul K P (s2 K P) A (s2 K A) p l)) ?_
  refine Eq.trans (fl_kron_mul K (mmul (toSemi K) 2 P A) (mmul (toSemi K) 3 (s2 K P) (s2 K A)) Q (s2 K Q) p q) ?_
  have ⟨hp1, hp2⟩ := rng_dm p hp
  have ⟨hq1, hq2⟩ := rng_dm q hq
  show K.mul (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q (dm 3 p).1 (dm 3 q).1)
      (mmul (toSemi K) 3 (mmul (toSemi K) 3 (s2 K P) (s2 K A)) (s2 K Q) (dm 3 p).2 (dm 3 q).2)
    = K.mul (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q (dm 3 p).1 (dm 3 q).1)
      (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) (dm 3 p).2 (dm 3 q).2)
  have e : s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) (dm 3 p).2 (dm 3 q).2
      = mmul (toSemi K) 3 (mmul (toSemi K) 3 (s2 K P) (s2 K A)) (s2 K Q) (dm 3 p).2 (dm 3 q).2 :=
    (s2_mul K (mmul (toSemi K) 2 P A) Q _ _ hp2 hq2).trans
      (LibAdj.mmul_congr_l K 3 _ (mmul (toSemi K) 3 (s2 K P) (s2 K A)) (s2 K Q) _ _ (fun l hl => s2_mul K P A _ l hp2 hl))
  rw [e]

include hPQ in
/-- **det(I − x fl(PAQ ⊗ Sym²(PAQ))) = det(I − x fl(A⊗Sym²A)).** -/
theorem cg_conj_det (x : R) :
    det K (3 * 2) (imx K (fl 3 (kron K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q)))) x)
      = det K (3 * 2) (imx K (fl 3 (kron K A (s2 K A))) x) := by
  rw [← LibSimInv.det_sim K (3 * 2) (fl 3 (kron K P (s2 K P))) (fl 3 (kron K A (s2 K A))) (fl 3 (kron K Q (s2 K Q))) x
    (fun p q hp hq => pq6 K P Q hPQ p q hp hq)]
  apply det_ext K (3 * 2); intro p q hp hq
  show K.add (idM K p q) (K.neg (K.mul x (fl 3 _ p q))) = K.add (idM K p q) (K.neg (K.mul x (mmul (toSemi K) (3 * 2) _ _ p q)))
  rw [conj6 K P Q A p q hp hq]

end LibKronConj

#print axioms LibKronConj.fl_kron_mul
#print axioms LibKronConj.pq6
#print axioms LibKronConj.conj6
#print axioms LibKronConj.cg_conj_det

#print axioms LibKronConj.rng_dm
