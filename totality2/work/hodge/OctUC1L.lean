/-
  hodge/OctUC1L.lean — HODGE goal HC-T1d-2c-1 (coordinate differences for vertex lists with repetitions): the
  bounds of hodge/OctUC1 for any vertex list of length at most 5 (at most four edge directions, as for the projected
  chains of the product complex hodge/ProdOct), with 64 in place of 16: for points u, v of equal length with
  |u_b - v_b| <= delta, the coordinates of q and the value m move by at most 8 delta:
      (Delta q1)^2, (Delta q2)^2, (Delta m)^2 <= 64 delta^2.
    all_mem, le_of_ble, lenL, lenL_four, sixtyfour, len_drop, coord_close, dm_close, dq1_close, dq2_close
  Lean 4 core plus hodge/AffDiff, hodge/SimpUnit. Proofs by hand.
-/
import hodge.AffDiff
import hodge.SimpUnit

namespace OctUC1L
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox SimpConv SimpUnit AffDiff LibCS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F16" => A (A F4 F4) (A F4 F4)
local notation "F64" => A (A F16 F16) (A F16 F16)

theorem all_mem {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α), l.all p = true → x ∈ l → p x = true
  | [], _, _, h => nomatch h
  | a :: l, x, h, hm => by
    have h' : (p a && l.all p) = true := h
    cases ha : p a with
    | false =>
      rw [ha] at h'
      exact nomatch h'
    | true =>
      rw [ha] at h'
      cases hm with
      | head => exact ha
      | tail _ hm' => exact all_mem p l x h' hm'

theorem le_of_ble : ∀ (a b : Nat), Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_ble a b h)

/-- Length as a rational. -/
def lenL : List Q → Q
  | [] => ratR.zero
  | _ :: l => A ratR.one (lenL l)

theorem zero_le2 (c : Q) (h : ratPos.nn c) : ratPos.nn (A c (N ratR.zero)) := by
  have e : A c (N ratR.zero) = c := by lib_ring
  rw [e]
  exact h

theorem lenL_nn : ∀ l : List Q, ratPos.nn (lenL l)
  | [] => ratPos.nn_zero
  | _ :: l => ratPos.nn_add _ _ ex_one_nn (lenL_nn l)

theorem lone_le (a0 : Q) : ∀ (as s t : List Q), ratPos.nn (A (lenL as) (N (lone (dpairs a0 as s t))))
  | [], _, _ => zero_le2 _ ratPos.nn_zero
  | a :: as, [], _ => zero_le2 _ (lenL_nn (a :: as))
  | a :: as, _ :: _, [] => zero_le2 _ (lenL_nn (a :: as))
  | a :: as, x :: s, y :: t => by
    have e : A (lenL (a :: as)) (N (lone (dpairs a0 (a :: as) (x :: s) (y :: t))))
        = A (lenL as) (N (lone (dpairs a0 as s t))) := by
      show A (A ratR.one (lenL as)) (N (A ratR.one (lone (dpairs a0 as s t)))) = _
      lib_ring
    rw [e]
    exact lone_le a0 as s t

theorem lenL_four : ∀ l : List Q, l.length ≤ 4 → ratPos.nn (A F4 (N (lenL l)))
  | [], _ => by
    have e : A F4 (N (lenL [])) = F4 := by
      show A F4 (N ratR.zero) = _
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
  | [_], _ => by
    show ratPos.nn (A F4 (N (A ratR.one ratR.zero)))
    have e' : A F4 (N (A ratR.one ratR.zero)) = A (A ratR.one ratR.one) ratR.one := by lib_ring
    rw [e']
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) ex_one_nn
  | [_, _], _ => by
    show ratPos.nn (A F4 (N (A ratR.one (A ratR.one ratR.zero))))
    have e' : A F4 (N (A ratR.one (A ratR.one ratR.zero))) = A ratR.one ratR.one := by lib_ring
    rw [e']
    exact ratPos.nn_add _ _ ex_one_nn ex_one_nn
  | [_, _, _], _ => by
    show ratPos.nn (A F4 (N (A ratR.one (A ratR.one (A ratR.one ratR.zero)))))
    have e' : A F4 (N (A ratR.one (A ratR.one (A ratR.one ratR.zero)))) = ratR.one := by lib_ring
    rw [e']
    exact ex_one_nn
  | [_, _, _, _], _ => by
    show ratPos.nn (A F4 (N (A ratR.one (A ratR.one (A ratR.one (A ratR.one ratR.zero))))))
    have e' : A F4 (N (A ratR.one (A ratR.one (A ratR.one (A ratR.one ratR.zero))))) = ratR.zero := by lib_ring
    rw [e']
    exact ratPos.nn_zero
  | _ :: _ :: _ :: _ :: _ :: _, h => (Nat.not_succ_le_self 4 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))) h)).elim

theorem sixtyfour_id (L δ : Q) :
    A (M F64 (M δ δ)) (N (M (M L (M δ δ)) (M L F4)))
      = M (M F4 (M δ δ)) (M (A F4 (N L)) (A F4 L)) := by
  lib_ring

/-- 0 ≤ L ≤ 4 ⇒ (Lδ²)(4L) ≤ 64δ². -/
theorem sixtyfour (L δ X : Q) (hL : ratPos.nn L) (h4 : ratPos.nn (A F4 (N L)))
    (hX : ratPos.nn (A (M (M L (M δ δ)) (M L F4)) (N X))) : ratPos.nn (A (M F64 (M δ δ)) (N X)) := by
  apply trans_nn _ _ _ _ hX
  rw [sixtyfour_id]
  exact ratPos.nn_mul _ _ (ratPos.nn_mul _ _ f4_nn (ratPos.nn_sq δ))
    (ratPos.nn_mul _ _ h4 (ratPos.nn_add _ _ f4_nn hL))

theorem len_map (f : Nat → Q) : ∀ l : List Nat, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

theorem len_drop (s : Simp) (hs : s.length ≤ 5) (f : Nat → Q) : ((dropN 1 s).map f).length ≤ 4 := by
  have h := hs
  cases s with
  | nil => exact Nat.zero_le _
  | cons v s' =>
    show (s'.map f).length ≤ 4
    rw [len_map]
    exact Nat.le_of_succ_le_succ h

/-- The generic close bound for one affine coordinate on an octahedral simplex. -/
theorem coord_close (s : Simp) (hs : s.length ≤ 5) (f : Nat → Q) (hf : ∀ v, Unit (f v)) (δ : Q) (u v : List Q)
    (hl : u.length = v.length) (hc : CloseL u v δ) :
    ratPos.nn (A (M F64 (M δ δ)) (N (M (A (affQ (f (nthD s 0 0)) ((dropN 1 s).map f) u)
      (N (affQ (f (nthD s 0 0)) ((dropN 1 s).map f) v)))
      (A (affQ (f (nthD s 0 0)) ((dropN 1 s).map f) u) (N (affQ (f (nthD s 0 0)) ((dropN 1 s).map f) v)))))) := by
  have ac := aff_close (f (nthD s 0 0)) δ (hf _) ((dropN 1 s).map f) u v (map_unit f hf _) hl hc
  have l2 := trans_nn _ _ _ (lenL_four _ (len_drop s hs f)) (lone_le (f (nthD s 0 0)) ((dropN 1 s).map f) u v)
  exact sixtyfour _ δ _ (lone_nn _) l2 ac

theorem dm_close (s : Simp) (hs : s.length ≤ 5) (δ : Q) (u v : List Q) (hl : u.length = v.length) (hc : CloseL u v δ) :
    ratPos.nn (A (M F64 (M δ δ)) (N (M (A (mOf s u) (N (mOf s v))) (A (mOf s u) (N (mOf s v)))))) :=
  coord_close s hs mv (fun v => (unit v).2.2) δ u v hl hc

theorem dq1_close (s : Simp) (hs : s.length ≤ 5) (δ : Q) (u v : List Q) (hl : u.length = v.length) (hc : CloseL u v δ) :
    ratPos.nn (A (M F64 (M δ δ)) (N (M (A (qOf s u).1 (N (qOf s v).1)) (A (qOf s u).1 (N (qOf s v).1))))) := by
  show ratPos.nn (A (M F64 (M δ δ)) (N (M (A (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) u).1
    (N (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) v).1))
    (A (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) u).1 (N (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) v).1)))))
  rw [affG_fst, affG_fst, map_fst]
  exact coord_close s hs (fun v => (qv v).1) (fun v => (unit v).1) δ u v hl hc

theorem dq2_close (s : Simp) (hs : s.length ≤ 5) (δ : Q) (u v : List Q) (hl : u.length = v.length) (hc : CloseL u v δ) :
    ratPos.nn (A (M F64 (M δ δ)) (N (M (A (qOf s u).2 (N (qOf s v).2)) (A (qOf s u).2 (N (qOf s v).2))))) := by
  show ratPos.nn (A (M F64 (M δ δ)) (N (M (A (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) u).2
    (N (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) v).2))
    (A (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) u).2 (N (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) v).2)))))
  rw [affG_snd, affG_snd, map_snd]
  exact coord_close s hs (fun v => (qv v).2) (fun v => (unit v).2.1) δ u v hl hc

end OctUC1L

#print axioms OctUC1L.all_mem
#print axioms OctUC1L.le_of_ble
#print axioms OctUC1L.zero_le2
#print axioms OctUC1L.lenL_nn
#print axioms OctUC1L.lone_le
#print axioms OctUC1L.lenL_four
#print axioms OctUC1L.sixtyfour_id
#print axioms OctUC1L.sixtyfour
#print axioms OctUC1L.len_map
#print axioms OctUC1L.len_drop
#print axioms OctUC1L.coord_close
#print axioms OctUC1L.dm_close
#print axioms OctUC1L.dq1_close
#print axioms OctUC1L.dq2_close
