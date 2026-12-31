/-
  lib/DiagCoef5.lean — T46 shared library, cycle 654 (G457): c₅(diag α) = e₅(α).

    c_ext5   equal entries in range ⇒ equal c₅
    c_dg5    c₅(diag α) = e₅(α)       (DiagCoef.es)
  Lean 4 core only, no axioms.
-/
import lib.Newton5x4

namespace LibDiagCoef5
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibCharPolyC LibCircDet LibDiagCoef

variable {R : Type} (K : CRing R)

theorem c_ext5 (n : Nat) (M M' : Nat → Nat → R) (h : ∀ i j, i < n → j < n → M i j = M' i j) : c K 5 n M = c K 5 n M' := by
  rw [LibE5Rec.c5_e5, LibE5Rec.c5_e5]; exact LibE5DsumMain.e5_ext K n M M' h

theorem c_dg5 : ∀ (n : Nat) (α : Nat → R), c K 5 n (dg K α) = es K α 5 n
  | 0, _ => LibCoefMult.c_vanish K 0 _ 5 (Nat.succ_pos 4)
  | n + 1, α => by
    rw [show c K 5 (n + 1) (dg K α) = c K 5 (1 + n) (dg K α) by rw [Nat.add_comm n 1], c_ext5 K (1 + n) _ _ (fun i j _ _ => dg_split K α i j),
      LibCoefMult5.c_dsum5, c1_one, c_dg5 n, c_dg4 K n, c_dg3 K n, c_dg2 K n, c_dg1 K n,
      LibCoefMult.c_vanish K 1 _ 2 (by decide), LibCoefMult.c_vanish K 1 _ 3 (by decide),
      LibCoefMult.c_vanish K 1 _ 4 (by decide), LibCoefMult.c_vanish K 1 _ 5 (by decide)]
    show _ = K.add (es K (fun i => α (i + 1)) 5 n) (K.mul (α 0) (es K (fun i => α (i + 1)) 4 n))
    generalize es K (fun i => α (i + 1)) 5 n = e5; generalize es K (fun i => α (i + 1)) 4 n = e4
    generalize es K (fun i => α (i + 1)) 3 n = e3; generalize es K (fun i => α (i + 1)) 2 n = e2
    generalize es K (fun i => α (i + 1)) 1 n = e1; generalize α 0 = a; lib_ring

end LibDiagCoef5

#print axioms LibDiagCoef5.c_dg5

#print axioms LibDiagCoef5.c_ext5
