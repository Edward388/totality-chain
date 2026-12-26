/-
  ns/WCSq.lean — T37 goal G795cnB2-S3a (weighted Cauchy-Schwarz without square roots): over a list of modes, if every
  term satisfies t_k^2 <= a_k b_k with a_k, b_k >= 0, then (sum t)^2 <= (sum a)(sum b). Used twice (inner sum over p,
  outer sum over k) for the cubic bound TriadSq of ns/StretchSq.
    sq_nn        x^2 >= 0
    cross        t^2 <= a b, T^2 <= A B (all of a b A B >= 0) give 2 t T <= a B + A b
    wcs          the list statement
  Lean 4 core plus ns/StretchSq. Proofs by hand.
-/
import ns.StretchSq

namespace WCSq
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS NSChain DyadicSmallGlobal

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem sq_nn (x : Q) : ratPos.nn (M x x) := ratPos.nn_sq x

/-- **2 t T <= a B + A b from t^2 <= a b and T^2 <= A B.** -/
theorem cross (t T a b X Y : Q) (ha : ratPos.nn a) (hb : ratPos.nn b) (hX : ratPos.nn X) (hY : ratPos.nn Y)
    (h1 : ratPos.nn (A (M a b) (N (M t t)))) (h2 : ratPos.nn (A (M X Y) (N (M T T)))) :
    ratPos.nn (A (A (M a Y) (M X b)) (N (A (M t T) (M t T)))) := by
  have hs : ratPos.nn (A (M a Y) (M X b)) := ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha hY) (ratPos.nn_mul _ _ hX hb)
  have sq : ratPos.nn (A (M (A (M a Y) (M X b)) (A (M a Y) (M X b))) (N (M (A (M t T) (M t T)) (A (M t T) (M t T))))) := by
    have e : A (M (A (M a Y) (M X b)) (A (M a Y) (M X b))) (N (M (A (M t T) (M t T)) (A (M t T) (M t T))))
        = A (M (A (M a Y) (N (M X b))) (A (M a Y) (N (M X b))))
          (StretchSq.X4 (A (M (A (M a b) (N (M t t))) (M X Y)) (M (M t t) (A (M X Y) (N (M T T)))))) := by
      unfold StretchSq.X4
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (sq_nn _)
      (StretchSq.nn4 _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h1 (ratPos.nn_mul _ _ hX hY)) (ratPos.nn_mul _ _ (sq_nn t) h2)))
  exact StretchSq.nn_of_le _ _ (SqRoot.le_of_sq_le ratR RatModel.ratOrd _ _ hs (CNEnergyStep.le_of _ _ sq))

/-- **Weighted Cauchy-Schwarz over a list of modes.** -/
theorem wcs (t a b : K3 → Q) (ha : ∀ k, ratPos.nn (a k)) (hb : ∀ k, ratPos.nn (b k))
    (h : ∀ k, ratPos.nn (A (M (a k) (b k)) (N (M (t k) (t k))))) : ∀ l : List K3,
    ratPos.nn (A (M (lsumK a l) (lsumK b l)) (N (M (lsumK t l) (lsumK t l))))
  | [] => PpLip.nn_eq (by show A (M ratR.zero ratR.zero) (N (M ratR.zero ratR.zero)) = ratR.zero; lib_ring) ratPos.nn_zero
  | k :: l => by
    have ih := wcs t a b ha hb h l
    have c := cross (t k) (lsumK t l) (a k) (b k) (lsumK a l) (lsumK b l) (ha k) (hb k)
      (CNEnergyBox.lsum_nn a ha l) (CNEnergyBox.lsum_nn b hb l) (h k) ih
    show ratPos.nn (A (M (A (a k) (lsumK a l)) (A (b k) (lsumK b l))) (N (M (A (t k) (lsumK t l)) (A (t k) (lsumK t l)))))
    revert ih c
    generalize lsumK a l = X
    generalize lsumK b l = Y
    generalize lsumK t l = T
    intro ih c
    have hk := h k
    revert hk c ih
    generalize a k = ak
    generalize b k = bk
    generalize t k = tk
    intro hk c ih
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hk (ratPos.nn_add _ _ c ih))

end WCSq

#print axioms WCSq.sq_nn
#print axioms WCSq.cross
#print axioms WCSq.wcs
