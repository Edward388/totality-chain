/-
  lib/CovCheb.lean — T46 shared library: Chebyshev's inequality for similarly ordered pairs.

    covRow_nn    every (a.x − b.x)(a.y − b.y) ≥ 0 ⇒ covRow a l ≥ 0
    covPair_nn   all pairs similarly ordered ⇒ covPair l ≥ 0
    cov_cheb     all pairs similarly ordered ⇒ Σx · Σy ≤ n · Σxy
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CovId
import lib.PascalLC

namespace LibCovCheb
open DetChain LibRing YMChain LibPascalLC LibCovId

variable {R : Type} (K : CRing R) (O : ORing K)

theorem covRow_nn (a : R × R) : ∀ l : List (R × R),
    (∀ b, List.Mem b l → O.le K.zero (K.mul (sub K a.1 b.1) (sub K a.2 b.2))) → O.le K.zero (covRow K a l)
  | [], _ => O.le_refl _
  | b :: l, h => congr_le K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (h b (List.Mem.head l)) (covRow_nn a l (fun c hm => h c (List.Mem.tail b hm))))

theorem covPair_nn : ∀ l : List (R × R),
    (∀ a b, List.Mem a l → List.Mem b l → O.le K.zero (K.mul (sub K a.1 b.1) (sub K a.2 b.2))) →
      O.le K.zero (covPair K l)
  | [], _ => O.le_refl _
  | a :: l, h => congr_le K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (covRow_nn K O a l (fun b hb => h a b (List.Mem.head l) (List.Mem.tail a hb)))
        (covPair_nn l (fun x y hx hy => h x y (List.Mem.tail a hx) (List.Mem.tail a hy))))

theorem cov_cheb (l : List (R × R))
    (h : ∀ a b, List.Mem a l → List.Mem b l → O.le K.zero (K.mul (sub K a.1 b.1) (sub K a.2 b.2))) :
    O.le (K.mul (sx K l) (sy K l)) (K.mul (castN K l.length) (sxy K l)) := by
  rw [cov_id K l]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl (K.mul (sx K l) (sy K l))) (covPair_nn K O l h))

end LibCovCheb

#print axioms LibCovCheb.covRow_nn
#print axioms LibCovCheb.covPair_nn
#print axioms LibCovCheb.cov_cheb
