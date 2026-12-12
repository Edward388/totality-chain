/-
  hodge/OctUC1.lean — HODGE goal HC-T1c-d4b (coordinate differences): on every simplex s of the octahedral complex
  (at most two edge directions), for points u, v of equal length with |u_b − v_b| ≤ δ, the coordinates of q and
  the value m move by at most 4δ:
      (Δq₁)², (Δq₂)², (Δm)² ≤ 16 δ².
    all_mem, len_oct, lenL, lone_le, lenL_two, sixteen, dq1_close, dq2_close, dm_close
  Lean 4 core plus hodge/AffDiff, hodge/SimpUnit. Proofs by hand.
-/
import hodge.AffDiff
import hodge.SimpUnit

namespace OctUC1
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox SimpConv SimpUnit AffDiff LibCS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F16" => A (A F4 F4) (A F4 F4)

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

theorem chk_len : octK.all (fun s => Nat.ble s.length 3) = true := rfl

theorem le_of_ble : ∀ (a b : Nat), Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_ble a b h)

/-- Every simplex of the octahedral complex has at most three vertices. -/
theorem len_oct (s : Simp) (hs : s ∈ octK) : s.length ≤ 3 :=
  le_of_ble _ _ (all_mem _ octK s chk_len hs)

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

theorem lenL_two : ∀ l : List Q, l.length ≤ 2 → ratPos.nn (A (A ratR.one ratR.one) (N (lenL l)))
  | [], _ => by
    have e : A (A ratR.one ratR.one) (N (lenL [])) = A ratR.one ratR.one := by
      show A (A ratR.one ratR.one) (N ratR.zero) = _
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ ex_one_nn ex_one_nn
  | [_], _ => by
    show ratPos.nn (A (A ratR.one ratR.one) (N (A ratR.one ratR.zero)))
    have e' : A (A ratR.one ratR.one) (N (A ratR.one ratR.zero)) = ratR.one := by lib_ring
    rw [e']
    exact ex_one_nn
  | [_, _], _ => by
    show ratPos.nn (A (A ratR.one ratR.one) (N (A ratR.one (A ratR.one ratR.zero))))
    have e' : A (A ratR.one ratR.one) (N (A ratR.one (A ratR.one ratR.zero))) = ratR.zero := by lib_ring
    rw [e']
    exact ratPos.nn_zero
  | _ :: _ :: _ :: _, h => (Nat.not_succ_le_self 2 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.zero_le _)))) h)).elim

theorem sixteen_id (L δ : Q) :
    A (M F16 (M δ δ)) (N (M (M L (M δ δ)) (M L F4)))
      = M (M F4 (M δ δ)) (M (A (A ratR.one ratR.one) (N L)) (A (A ratR.one ratR.one) L)) := by
  lib_ring

/-- 0 ≤ L ≤ 2 ⇒ (Lδ²)(4L) ≤ 16δ². -/
theorem sixteen (L δ X : Q) (hL : ratPos.nn L) (h2 : ratPos.nn (A (A ratR.one ratR.one) (N L)))
    (hX : ratPos.nn (A (M (M L (M δ δ)) (M L F4)) (N X))) : ratPos.nn (A (M F16 (M δ δ)) (N X)) := by
  apply trans_nn _ _ _ _ hX
  rw [sixteen_id]
  exact ratPos.nn_mul _ _ (ratPos.nn_mul _ _ f4_nn (ratPos.nn_sq δ))
    (ratPos.nn_mul _ _ h2 (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) hL))

theorem len_map (f : Nat → Q) : ∀ l : List Nat, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

theorem len_drop (s : Simp) (hs : s ∈ octK) (f : Nat → Q) : ((dropN 1 s).map f).length ≤ 2 := by
  have h := len_oct s hs
  cases s with
  | nil => exact Nat.zero_le _
  | cons v s' =>
    show (s'.map f).length ≤ 2
    rw [len_map]
    exact Nat.le_of_succ_le_succ h

/-- The generic close bound for one affine coordinate on an octahedral simplex. -/
theorem coord_close (s : Simp) (hs : s ∈ octK) (f : Nat → Q) (hf : ∀ v, Unit (f v)) (δ : Q) (u v : List Q)
    (hl : u.length = v.length) (hc : CloseL u v δ) :
    ratPos.nn (A (M F16 (M δ δ)) (N (M (A (affQ (f (nthD s 0 0)) ((dropN 1 s).map f) u)
      (N (affQ (f (nthD s 0 0)) ((dropN 1 s).map f) v)))
      (A (affQ (f (nthD s 0 0)) ((dropN 1 s).map f) u) (N (affQ (f (nthD s 0 0)) ((dropN 1 s).map f) v)))))) := by
  have ac := aff_close (f (nthD s 0 0)) δ (hf _) ((dropN 1 s).map f) u v (map_unit f hf _) hl hc
  have l2 := trans_nn _ _ _ (lenL_two _ (len_drop s hs f)) (lone_le (f (nthD s 0 0)) ((dropN 1 s).map f) u v)
  exact sixteen _ δ _ (lone_nn _) l2 ac

theorem dm_close (s : Simp) (hs : s ∈ octK) (δ : Q) (u v : List Q) (hl : u.length = v.length) (hc : CloseL u v δ) :
    ratPos.nn (A (M F16 (M δ δ)) (N (M (A (mOf s u) (N (mOf s v))) (A (mOf s u) (N (mOf s v)))))) :=
  coord_close s hs mv (fun v => (unit v).2.2) δ u v hl hc

theorem dq1_close (s : Simp) (hs : s ∈ octK) (δ : Q) (u v : List Q) (hl : u.length = v.length) (hc : CloseL u v δ) :
    ratPos.nn (A (M F16 (M δ δ)) (N (M (A (qOf s u).1 (N (qOf s v).1)) (A (qOf s u).1 (N (qOf s v).1))))) := by
  show ratPos.nn (A (M F16 (M δ δ)) (N (M (A (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) u).1
    (N (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) v).1))
    (A (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) u).1 (N (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) v).1)))))
  rw [affG_fst, affG_fst, map_fst]
  exact coord_close s hs (fun v => (qv v).1) (fun v => (unit v).1) δ u v hl hc

theorem dq2_close (s : Simp) (hs : s ∈ octK) (δ : Q) (u v : List Q) (hl : u.length = v.length) (hc : CloseL u v δ) :
    ratPos.nn (A (M F16 (M δ δ)) (N (M (A (qOf s u).2 (N (qOf s v).2)) (A (qOf s u).2 (N (qOf s v).2))))) := by
  show ratPos.nn (A (M F16 (M δ δ)) (N (M (A (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) u).2
    (N (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) v).2))
    (A (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) u).2 (N (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) v).2)))))
  rw [affG_snd, affG_snd, map_snd]
  exact coord_close s hs (fun v => (qv v).2) (fun v => (unit v).2.1) δ u v hl hc

end OctUC1

#print axioms OctUC1.all_mem
#print axioms OctUC1.chk_len
#print axioms OctUC1.le_of_ble
#print axioms OctUC1.len_oct
#print axioms OctUC1.zero_le2
#print axioms OctUC1.lenL_nn
#print axioms OctUC1.lone_le
#print axioms OctUC1.lenL_two
#print axioms OctUC1.sixteen_id
#print axioms OctUC1.sixteen
#print axioms OctUC1.len_map
#print axioms OctUC1.len_drop
#print axioms OctUC1.coord_close
#print axioms OctUC1.dm_close
#print axioms OctUC1.dq1_close
#print axioms OctUC1.dq2_close
