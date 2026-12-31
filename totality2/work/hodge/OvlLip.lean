/-
  hodge/OvlLip.lean — HODGE goal HC-T1d-2c-8c1 (toward the injective clause of the product triangulation): the
  coordinates of a point of the staircase triangulation of a product of simplices are overlap lengths
  ovl a b c d = max(0, min(b, d) - max(a, c)) of the intervals [a, b] and [c, d] of the cumulative sums of the two
  factor points, and these are Lipschitz: moving a, b, c, d by at most ea, eb, ec, ed moves ovl by at most
  ea + eb + ec + ed (ovl_lip).
    LB            two-sided bound |x| <= L
    maxQ, ovl     max (by bleQ, no choice) and the overlap length
    min_lip, max_lip, sub_lip, zero_lb     Lipschitz bounds of min, max and difference
    ovl_lip       the statement
  Lean 4 core plus hodge/OctInj. Proofs by hand.
-/
import hodge.OctInj

namespace OvlLip
open Open.HodgeF LibRat Open.RQ QBle LibRing OctInj

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- |x| <= L, as two one-sided bounds. -/
abbrev LB (x L : Q) : Prop := ratPos.nn (A L (N x)) ∧ ratPos.nn (A L x)

def maxQ (a b : Q) : Q := cond (bleQ a b) b a

/-- The overlap length of [a, b] and [c, d]. -/
def ovl (a b c d : Q) : Q := maxQ ratR.zero (A (minQ b d) (N (maxQ a c)))

/-- **min is Lipschitz.** -/
theorem min_lip (a b a' b' ea eb : Q) (na : ratPos.nn ea) (nb : ratPos.nn eb)
    (ha : LB (A a (N a')) ea) (hb : LB (A b (N b')) eb) : LB (A (minQ a b) (N (minQ a' b'))) (A ea eb) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  show LB (A (cond (bleQ a b) a b) (N (cond (bleQ a' b') a' b'))) (A ea eb)
  cases BleOf.ble_cases a b with
  | inl h =>
    cases BleOf.ble_cases a' b' with
    | inl h' =>
      rw [h.1, h'.1]
      show LB (A a (N a')) (A ea eb)
      exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ ha1 nb), PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ ha2 nb)⟩
    | inr h' =>
      rw [h.1, h'.1]
      show LB (A a (N b')) (A ea eb)
      exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ hb1 h.2) na),
        PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ ha2 h'.2) nb)⟩
  | inr h =>
    cases BleOf.ble_cases a' b' with
    | inl h' =>
      rw [h.1, h'.1]
      show LB (A b (N a')) (A ea eb)
      exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ ha1 h.2) nb),
        PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ hb2 h'.2) na)⟩
    | inr h' =>
      rw [h.1, h'.1]
      show LB (A b (N b')) (A ea eb)
      exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hb1 na), PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hb2 na)⟩

/-- **max is Lipschitz.** -/
theorem max_lip (a b a' b' ea eb : Q) (na : ratPos.nn ea) (nb : ratPos.nn eb)
    (ha : LB (A a (N a')) ea) (hb : LB (A b (N b')) eb) : LB (A (maxQ a b) (N (maxQ a' b'))) (A ea eb) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  show LB (A (cond (bleQ a b) b a) (N (cond (bleQ a' b') b' a'))) (A ea eb)
  cases BleOf.ble_cases a b with
  | inl h =>
    cases BleOf.ble_cases a' b' with
    | inl h' =>
      rw [h.1, h'.1]
      show LB (A b (N b')) (A ea eb)
      exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hb1 na), PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hb2 na)⟩
    | inr h' =>
      rw [h.1, h'.1]
      show LB (A b (N a')) (A ea eb)
      exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ hb1 h'.2) na),
        PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ ha2 h.2) nb)⟩
  | inr h =>
    cases BleOf.ble_cases a' b' with
    | inl h' =>
      rw [h.1, h'.1]
      show LB (A a (N b')) (A ea eb)
      exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ ha1 h'.2) nb),
        PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ hb2 h.2) na)⟩
    | inr h' =>
      rw [h.1, h'.1]
      show LB (A a (N a')) (A ea eb)
      exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ ha1 nb), PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ ha2 nb)⟩

/-- **A difference is Lipschitz.** -/
theorem sub_lip (x y x' y' e1 e2 : Q) (hx : LB (A x (N x')) e1) (hy : LB (A y (N y')) e2) :
    LB (A (A x (N y)) (N (A x' (N y')))) (A e1 e2) :=
  ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hx.1 hy.2), PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hx.2 hy.1)⟩

theorem zero_lb : LB (A ratR.zero (N ratR.zero)) ratR.zero :=
  ⟨PpLip.nn_eq (by lib_ring) ratPos.nn_zero, PpLip.nn_eq (by lib_ring) ratPos.nn_zero⟩

/-- **The overlap length is Lipschitz in the four endpoints.** -/
theorem ovl_lip (a b c d a' b' c' d' ea eb ec ed : Q) (na : ratPos.nn ea) (nb : ratPos.nn eb) (nc : ratPos.nn ec)
    (nd : ratPos.nn ed) (ha : LB (A a (N a')) ea) (hb : LB (A b (N b')) eb) (hc : LB (A c (N c')) ec)
    (hd : LB (A d (N d')) ed) :
    LB (A (ovl a b c d) (N (ovl a' b' c' d'))) (A ratR.zero (A (A eb ed) (A ea ec))) :=
  max_lip _ _ _ _ _ _ ratPos.nn_zero (ratPos.nn_add _ _ (ratPos.nn_add _ _ nb nd) (ratPos.nn_add _ _ na nc)) zero_lb
    (sub_lip _ _ _ _ _ _ (min_lip _ _ _ _ _ _ nb nd hb hd) (max_lip _ _ _ _ _ _ na nc ha hc))

end OvlLip

#print axioms OvlLip.LB
#print axioms OvlLip.maxQ
#print axioms OvlLip.ovl
#print axioms OvlLip.min_lip
#print axioms OvlLip.max_lip
#print axioms OvlLip.sub_lip
#print axioms OvlLip.zero_lb
#print axioms OvlLip.ovl_lip
