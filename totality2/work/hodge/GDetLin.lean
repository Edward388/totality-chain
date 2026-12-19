/-
  hodge/GDetLin.lean — HODGE goal HC-T3c-3d (the determinant bound is linear in delta): the bounds of
  hodge/GDet satisfy pB B k >= 0, dB B delta k >= 0 (B, delta >= 0) and
      dB B delta k = delta * dB B 1 k,
  so determinants of bounded matrices with entries delta-close are (dB B 1 k) delta-close.
    bsum_mul      sum of delta X over a list = delta (sum of X)
    bsum_nn       a sum of nonnegative constants is nonnegative
    pB_nn, dB_nn  nonnegativity
    dB_lin        the statement
    det_lin       GDet.det_bd with the linear bound
  Lean 4 core plus hodge/GDet. Proofs by hand.
-/
import hodge.GDet

namespace GDetLin
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeRegroup GBd GDet

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem bsum_mul {α : Type} (δ X : Q) : ∀ l : List α, bsum (fun _ => M δ X) l = M δ (bsum (fun _ => X) l)
  | [] => by show ratR.zero = M δ ratR.zero; lib_ring
  | _ :: l => by
    show A (M δ X) (bsum (fun _ => M δ X) l) = M δ (A X (bsum (fun _ => X) l))
    rw [bsum_mul δ X l]
    lib_ring

theorem bsum_nn {α : Type} (X : Q) (hX : ratPos.nn X) : ∀ l : List α, ratPos.nn (bsum (fun _ => X) l)
  | [] => ratPos.nn_zero
  | _ :: l => ratPos.nn_add _ _ hX (bsum_nn X hX l)

theorem pB_nn (B : Q) (hB : ratPos.nn B) : ∀ k, ratPos.nn (pB B k)
  | 0 => ex_one_nn
  | k + 1 => bsum_nn _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hB (pB_nn B hB k)) (ratPos.nn_mul _ _ hB (pB_nn B hB k))) _

theorem dB_nn (B δ : Q) (hB : ratPos.nn B) (hδ : ratPos.nn δ) : ∀ k, ratPos.nn (dB B δ k)
  | 0 => ratPos.nn_zero
  | k + 1 => bsum_nn _ (ratPos.nn_add _ _
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hδ (pB_nn B hB k)) (ratPos.nn_mul _ _ hδ (pB_nn B hB k)))
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hB (dB_nn B δ hB hδ k)) (ratPos.nn_mul _ _ hB (dB_nn B δ hB hδ k)))) _

/-- **dB B delta k = delta dB B 1 k.** -/
theorem dB_lin (B δ : Q) : ∀ k, dB B δ k = M δ (dB B ratR.one k)
  | 0 => by show ratR.zero = M δ ratR.zero; lib_ring
  | k + 1 => by
    show bsum (fun _ => A (A (M δ (pB B k)) (M δ (pB B k))) (A (M B (dB B δ k)) (M B (dB B δ k))))
        (List.range (k + 1))
      = M δ (bsum (fun _ => A (A (M ratR.one (pB B k)) (M ratR.one (pB B k)))
        (A (M B (dB B ratR.one k)) (M B (dB B ratR.one k)))) (List.range (k + 1)))
    rw [dB_lin B δ k, ← bsum_mul]
    have e : A (A (M δ (pB B k)) (M δ (pB B k))) (A (M B (M δ (dB B ratR.one k))) (M B (M δ (dB B ratR.one k))))
        = M δ (A (A (M ratR.one (pB B k)) (M ratR.one (pB B k)))
          (A (M B (dB B ratR.one k)) (M B (dB B ratR.one k)))) := by
      generalize pB B k = P
      generalize dB B ratR.one k = D
      lib_ring
    rw [e]

/-- **Determinants of bounded matrices with delta-close entries are (dB B 1 k) delta-close.** -/
theorem det_lin {F : Type} (e1 e2 : F → GQ) (B δ : Q) (hB : ratPos.nn B) (hδ : ratPos.nn δ) (k : Nat)
    (rows : List (List F)) (hl : rows.length = k) (h : ∀ r, r ∈ rows → ∀ x, x ∈ r → Ok B δ (e1 x) (e2 x)) :
    GBd (gsub (gdet k (ev e1 rows)) (gdet k (ev e2 rows))) (M δ (dB B ratR.one k)) := by
  rw [← dB_lin B δ k]
  exact (det_bd e1 e2 B δ hB hδ k rows hl h).2.2

end GDetLin

#print axioms GDetLin.bsum_mul
#print axioms GDetLin.bsum_nn
#print axioms GDetLin.pB_nn
#print axioms GDetLin.dB_nn
#print axioms GDetLin.dB_lin
#print axioms GDetLin.det_lin
