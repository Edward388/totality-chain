/-
  hodge/GNormBd.lean — HODGE goal HC-T3c-3g1 (squared norms and componentwise bounds): the closeness notions of the
  fixed statement (DistC, CauchyC, ContCoef) bound |z|^2 = gnorm2 z by e^2, while hodge/GDet works with
  componentwise bounds GBd. For e >= 0:
      gnorm2 z <= e^2  gives  GBd z e,           GBd z L  gives  gnorm2 z <= (2L)^2.
    bd_of_sq      x^2 <= e^2 gives -e <= x <= e (hodge/LoGlue.root_le, split on the sign of x)
    gbd_of_norm   the first implication
    norm_of_gbd   the second
  Lean 4 core plus hodge/GBd, hodge/LoGlue, hodge/QLe. Proofs by hand.
-/
import hodge.GBd
import hodge.LoGlue
import hodge.QLe

namespace GNormBd
open Open.HodgeF LibRat Open.RQ LibRing BdLip GBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

/-- **x^2 <= e^2, e >= 0 give -e <= x <= e.** -/
theorem bd_of_sq (x e : Q) (he : ratPos.nn e) (h : ratPos.nn (A (M e e) (N (M x x)))) : Bd x e := by
  cases rat_total x with
  | inl hx =>
    exact ⟨LoGlue.root_le e x he hx h, ratPos.nn_add _ _ he hx⟩
  | inr hx =>
    have h' : ratPos.nn (A (M e e) (N (M (N x) (N x)))) := nn_eq _ _ (by lib_ring) h
    exact ⟨nn_eq _ (A e (N x)) rfl (ratPos.nn_add _ _ he hx),
      nn_eq _ (A e (N (N x))) (by lib_ring) (LoGlue.root_le e (N x) he hx h')⟩

/-- **gnorm2 z <= e^2 gives GBd z e.** -/
theorem gbd_of_norm (z : GQ) (e : Q) (he : ratPos.nn e) (h : leQ (gnorm2 z) (M e e)) : GBd z e := by
  have t : ratPos.nn (A (M e e) (N (A (M z.1 z.1) (M z.2 z.2)))) := QLe.nn_sub_of_le h
  exact ⟨bd_of_sq z.1 e he (nn_eq _ _ (by lib_ring) (ratPos.nn_add _ _ t (ratPos.nn_sq z.2))),
    bd_of_sq z.2 e he (nn_eq _ _ (by lib_ring) (ratPos.nn_add _ _ t (ratPos.nn_sq z.1)))⟩

theorem sq_le (x L : Q) (h : Bd x L) : ratPos.nn (A (M L L) (N (M x x))) :=
  nn_eq _ (M (A L (N x)) (A L x)) (by lib_ring) (ratPos.nn_mul _ _ h.1 h.2)

/-- **GBd z L gives gnorm2 z <= (2L)^2.** -/
theorem norm_of_gbd (z : GQ) (L : Q) (h : GBd z L) : leQ (gnorm2 z) (M (A L L) (A L L)) := by
  apply QLe.le_of_nn_sub
  have t1 := sq_le z.1 L h.1
  have t2 := sq_le z.2 L h.2
  show ratPos.nn (A (M (A L L) (A L L)) (N (A (M z.1 z.1) (M z.2 z.2))))
  exact nn_eq _ (A (A (A (M L L) (N (M z.1 z.1))) (A (M L L) (N (M z.2 z.2)))) (A (M L L) (M L L))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ t1 t2) (ratPos.nn_add _ _ (ratPos.nn_sq L) (ratPos.nn_sq L)))

end GNormBd

#print axioms GNormBd.nn_eq
#print axioms GNormBd.bd_of_sq
#print axioms GNormBd.gbd_of_norm
#print axioms GNormBd.sq_le
#print axioms GNormBd.norm_of_gbd
