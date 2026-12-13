/-
  T330 piece 1065. found/Pnp1065 -- the inner part of the third level at exact lengths (route
  (a)-3, toward the Karp--Lipton collapse: the swap of Pnp1053 needs the universal string and the
  existential string at fixed lengths; with the padding of Pnp1050, "for every y2 of length at most
  pe b2 |w| there is y3 of length at most pe b3 |enc w y2| with V3 false" becomes "for every q2 of
  length pe b2 |w| + 1 there is z of length S3 + 1 with Vin true", where S3 bounds every
  pe b3 |enc w y2| and Vin checks the length of pU z and V3).

  S3, Vin: the bound and the Boolean inner check. ble_t, and_t: Boolean facts. inner_pad: the
  equivalence.
    * S3, Vin, ble_t, and_t, inner_pad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1050

namespace Found.Pnp1065

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp1047 (pU)
open Found.Pnp1050 (ex_pad all_pad len_le_of_succ)

def S3 (b2 b3 : PE) (w : List Bool) : Nat := pe b3 (w.length + w.length + 2 + pe b2 w.length)

def Vin (V3 : List Bool -> Bool) (b3 : PE) (w q2 z : List Bool) : Bool :=
  Nat.ble (pU z).length (pe b3 (enc w (pU q2)).length) && !(V3 (enc (enc w (pU q2)) (pU z)))

theorem ble_t (a b : Nat) (h : a <= b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem and_t (a b : Bool) (h : (a && b) = true) : a = true /\ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem inner_pad (V3 : List Bool -> Bool) (b2 b3 : PE) (w : List Bool) :
    (forall y2 : List Bool, y2.length <= pe b2 w.length ->
      Exists fun y3 : List Bool => y3.length <= pe b3 (enc w y2).length /\ V3 (enc (enc w y2) y3) = false) <->
    (forall q2 : List Bool, q2.length = pe b2 w.length + 1 ->
      Exists fun z : List Bool => z.length = S3 b2 b3 w + 1 /\ Vin V3 b3 w q2 z = true) := by
  refine (all_pad _ _).trans ⟨fun h q2 hq => ?_, fun h q2 hq => ?_⟩
  · have hB : pe b3 (enc w (pU q2)).length <= S3 b2 b3 w := by
      refine pe_mono _ _ ?_ b3
      rw [Found.Owf140.enc_len]
      exact Nat.add_le_add_left (len_le_of_succ q2 _ hq) _
    obtain ⟨y3, hy3, hv⟩ := h q2 hq
    exact (ex_pad (fun y => Nat.ble y.length (pe b3 (enc w (pU q2)).length) && !(V3 (enc (enc w (pU q2)) y)))
      (S3 b2 b3 w)).1 ⟨y3, Nat.le_trans hy3 hB, by rw [ble_t _ _ hy3, hv]; rfl⟩
  · obtain ⟨z, hz, hv⟩ := h q2 hq
    obtain ⟨h1, h2⟩ := and_t _ _ hv
    refine ⟨pU z, Nat.le_of_ble_eq_true h1, ?_⟩
    cases e : V3 (enc (enc w (pU q2)) (pU z)) with
    | false => rfl
    | true => rw [e] at h2; exact Bool.noConfusion h2

end Found.Pnp1065

#print axioms Found.Pnp1065.ble_t
#print axioms Found.Pnp1065.and_t
#print axioms Found.Pnp1065.inner_pad
