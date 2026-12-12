/-
  ns/SignedSum.lean — T37 cycle 251 (goal G9): the triangle inequality for sums, in squared form, every ordered field.

  Lean 4 core plus ns/TransferBound (le_of_sq_signed), lib/OField, lib/RingTac.
    mul_le_of_sq   t² ≤ m², T² ≤ M², m, M ≥ 0, mM ≠ 0  ⇒  tT ≤ mM
    signed_sum     t_i² ≤ m_i², m_i ≥ 0, m_i ≠ 0  ⇒  (Σ t)² ≤ (Σ m)²   (prod_ne, sum_ne: no zero products)
  With t = a signed triad term and m its magnitude (TriadBound: t² ≤ |u|²|k|²|v|²|w|²), this is the domination
  T² ≤ (Σ a S)² that TransferBound takes as input.
-/
import ns.TransferBound

namespace SignedSum
open DetChain NSChain LibRing LibCS LibGron LibOF TransferBound

variable {R : Type} (K : CRing R) {I : Type}

theorem mul_le_of_sq (P : Pos K) (F : OF K P) (t T m M : R) (hm : P.nn m) (hM : P.nn M)
    (h0 : K.mul m M ≠ K.zero)
    (ht : le K P (K.mul t t) (K.mul m m)) (hT : le K P (K.mul T T) (K.mul M M)) :
    le K P (K.mul t T) (K.mul m M) := by
  apply le_of_sq_signed K P F _ _ (P.nn_mul _ _ hm hM) h0
  -- (tT)² = t²T² ≤ m²T² ≤ m²M²
  have a := le_mul_left K P (P.nn_sq T) ht
  have b := le_mul_left K P (P.nn_sq m) hT
  unfold le at a b ⊢
  rw [show sub K (K.mul (K.mul m M) (K.mul m M)) (K.mul (K.mul t T) (K.mul t T))
      = K.add (sub K (K.mul (K.mul m m) (K.mul M M)) (K.mul (K.mul m m) (K.mul T T)))
          (sub K (K.mul (K.mul T T) (K.mul m m)) (K.mul (K.mul T T) (K.mul t t))) by lib_ring]
  exact P.nn_add _ _ b a

theorem prod_ne (P : Pos K) (F : OF K P) (x y : R) (hx : x ≠ K.zero) (hy : y ≠ K.zero) : K.mul x y ≠ K.zero := by
  intro h
  apply hy
  have hi := F.mul_inv x hx
  calc y = K.mul (K.mul x (F.inv x)) y := by rw [hi]; lib_ring
    _ = K.mul (F.inv x) (K.mul x y) := by lib_ring
    _ = K.zero := by rw [h]; lib_ring

theorem sum_ne (P : Pos K) (F : OF K P) (m : I → R) (hm : ∀ i, P.nn (m i)) (h0 : ∀ i, m i ≠ K.zero) :
    ∀ (j : I) (l : List I), lsum K m (j :: l) ≠ K.zero := by
  intro j l h
  have hr : P.nn (lsum K m l) := by
    have g : ∀ l : List I, P.nn (lsum K m l) := by
      intro l; induction l with
      | nil => exact P.nn_zero
      | cons x l ihl => exact P.nn_add _ _ (hm x) ihl
    exact g l
  apply h0 j
  apply F.antisymm _ (hm j)
  have e : K.neg (m j) = lsum K m l := by
    have h' : K.add (m j) (lsum K m l) = K.zero := h
    calc K.neg (m j) = K.add (K.neg (m j)) (K.add (m j) (lsum K m l)) := by rw [h']; lib_ring
      _ = lsum K m l := by lib_ring
  rw [e]; exact hr

theorem signed_sum (P : Pos K) (F : OF K P) (t m : I → R) (hm : ∀ i, P.nn (m i))
    (h0 : ∀ i, m i ≠ K.zero) (ht : ∀ i, le K P (K.mul (t i) (t i)) (K.mul (m i) (m i))) :
    ∀ l : List I, le K P (K.mul (lsum K t l) (lsum K t l)) (K.mul (lsum K m l) (lsum K m l))
  | [] => by
    unfold le; show P.nn (sub K (K.mul K.zero K.zero) (K.mul K.zero K.zero))
    rw [show sub K (K.mul K.zero K.zero) (K.mul K.zero K.zero) = K.zero by lib_ring]; exact P.nn_zero
  | i :: l => by
    have ih := signed_sum P F t m hm h0 ht l
    have hM : P.nn (lsum K m l) := by
      have g : ∀ l : List I, P.nn (lsum K m l) := by
        intro l; induction l with
        | nil => exact P.nn_zero
        | cons x l ihl => exact P.nn_add _ _ (hm x) ihl
      exact g l
    have cross : le K P (K.mul (t i) (lsum K t l)) (K.mul (m i) (lsum K m l)) := by
      cases l with
      | nil =>
        unfold le; show P.nn (sub K (K.mul (m i) K.zero) (K.mul (t i) K.zero))
        rw [show sub K (K.mul (m i) K.zero) (K.mul (t i) K.zero) = K.zero by lib_ring]; exact P.nn_zero
      | cons j l' =>
        exact mul_le_of_sq K P F _ _ _ _ (hm i) hM (prod_ne K P F _ _ (h0 i) (sum_ne K P F m hm h0 j l')) (ht i) ih
    unfold le at ih cross ⊢
    show P.nn (sub K (K.mul (K.add (m i) (lsum K m l)) (K.add (m i) (lsum K m l)))
      (K.mul (K.add (t i) (lsum K t l)) (K.add (t i) (lsum K t l))))
    rw [show sub K (K.mul (K.add (m i) (lsum K m l)) (K.add (m i) (lsum K m l)))
        (K.mul (K.add (t i) (lsum K t l)) (K.add (t i) (lsum K t l)))
      = K.add (K.add (sub K (K.mul (m i) (m i)) (K.mul (t i) (t i)))
          (sub K (K.mul (lsum K m l) (lsum K m l)) (K.mul (lsum K t l) (lsum K t l))))
          (K.add (sub K (K.mul (m i) (lsum K m l)) (K.mul (t i) (lsum K t l)))
                 (sub K (K.mul (m i) (lsum K m l)) (K.mul (t i) (lsum K t l)))) by lib_ring]
    exact P.nn_add _ _ (P.nn_add _ _ (ht i) ih) (P.nn_add _ _ cross cross)

end SignedSum

#print axioms SignedSum.mul_le_of_sq
#print axioms SignedSum.prod_ne
#print axioms SignedSum.sum_ne
#print axioms SignedSum.signed_sum
