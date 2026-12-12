/-
  ym/VFoldRev — T45, G56e-4b5f (a), large L: the folded difference sum as one alternating sum of the reversed,
  smoothly continued sequence (used for A_L(L+1) and X_L; f is read only at |·| arguments).
      fold_rev   Σ_{k ≤ L} (f(|2k − L|) − f(|2k − L − 1|)) = Alt_{L+1}(j ↦ f(|j − L|) − f(|j − L − 1|))
  Lean 4 core only, no axioms.
-/
import ym.VAltF
import ym.TailBig
import ym.HeatR

namespace VFoldRev

open DetChain SU2Char

variable {R : Type} (K : CRing R)

/-- r_j = f(|j − L|) − f(|j − (L+1)|) -/
def rr (f : Nat → R) (L j : Nat) : R :=
  K.add (f (CgSplit.dist j L)) (K.neg (f (CgSplit.dist j (L + 1))))

theorem fold_rev (f : Nat → R) (L : Nat) :
    QBinom.sumN K (fun k => K.add (f (CgSplit.dist (2 * k) L)) (K.neg (f (CgSplit.dist (2 * k) (L + 1))))) (L + 1)
      = BooleAlt.alt K (rr K f L) (L + 1) := by
  rw [VAltF.fold_dlt K f L,
    VAltF.alt_rev K (BooleAlt.dlt K f) (fun j => K.neg (rr K f L j)) L (fun i j hij => by
      show K.add (f (i + 1)) (K.neg (f i))
        = K.neg (K.add (f (CgSplit.dist j L)) (K.neg (f (CgSplit.dist j (L + 1)))))
      rw [← hij, show i + j = j + i by lib_nat, show j + i + 1 = j + (i + 1) by lib_nat,
        HeatR.dist_add j i, HeatR.dist_add j (i + 1)]
      generalize f i = a; generalize f (i + 1) = b
      lib_ring),
    TailBig.alt_neg K (rr K f L) (L + 1)]
  generalize BooleAlt.alt K (rr K f L) (L + 1) = A
  lib_ring

end VFoldRev

#print axioms VFoldRev.fold_rev
