/-
  hodge/DupTriple.lean — T41 cycle 285 (goal G28): the duplication triple {u, u + m/2, m − 2u} is balanced for every
  even m = 2h and 0 < u < h, and the second pair family AP(m/4) + (m/2 − 2, m − 2) always splits into two such
  triples — it is never irreducible (symbolic in q ≥ 2).

  Lean 4 core plus hodge/TwistIndec (splits_eq), hodge/APPairGen (euclid, not_dvd_small), hodge/APPair (mod_rep,
  comp, decomp), hodge/HalfGeneral (half_mul), hodge/GcdHand (units_odd), lib/NatNorm.
    tsum_dup      for odd t with h ∤ tu: ⟨tu⟩ + ⟨t(u+h)⟩ + ⟨tw⟩ = 3h   (2u + w = 2h)
    dup_bal       bal (2h) [u, u+h, w]
    fam2_split    the splitting ([1, 1+2q, 4q−2], [1+q, 1+3q, 2q−2]) is balanced on both sides
    fam2_red      indec (4q) [1, 1+q, 1+2q, 1+3q, 2q−2, 4q−2] = false   (q ≥ 2)
-/
import hodge.TwistIndec

namespace DupTriple
open ModHand HalfGeneral Indecomp GcdHand APPair APPairIrrGen APPairGen TwistBal

theorem tsum_dup (h u w t : Nat) (hh : 0 < h) (hw : u + u + w = h + h) (ht : isOdd t = true)
    (hnd : (t * u) % h ≠ 0) :
    (t * u) % (h + h) + ((t * (u + h)) % (h + h) + (t * w) % (h + h)) = h + h + h := by
  have hm : 0 < h + h := Nat.lt_of_lt_of_le hh (Nat.le_add_right h h)
  have x_lt := Nat.mod_lt (t * u) hm
  -- ⟨t(u+h)⟩ = ⟨x + h⟩
  have e1 : (t * (u + h)) % (h + h) = ((t * u) % (h + h) + h) % (h + h) := by
    rw [Nat.left_distrib, ← mod_add (t * u) (t * h) _ hm, half_mul h t hh ht]
  -- ⟨tw⟩ + ⟨2x⟩ = m
  have ⟨k, hk⟩ := decomp (t * u) (h + h) hm
  generalize hx : (t * u) % (h + h) = x at e1 x_lt hk
  have hx0 : 0 < x := by
    cases x with
    | succ x => exact Nat.succ_pos x
    | zero =>
      apply absurd _ hnd
      rw [hk, Nat.zero_add, ((show ((h) + (h))*(k) = 0 + (2*(k))*(h) from NatNorm.sound [h, k] (.mul (.add (.var 0) (.var 0)) (.var 1)) (.add (.lit 0) (.mul (.mul (.lit 2) (.var 1)) (.var 0))) rfl)), add_mul_mod' 0 h hh, mod_lt' 0 h hh]
  have hxh : x ≠ h := by
    intro e
    apply hnd
    rw [hk, e, ((show (h) + ((h) + (h))*(k) = 0 + (1 + 2*(k))*(h) from NatNorm.sound [h, k] (.add (.var 0) (.mul (.add (.var 0) (.var 0)) (.var 1))) (.add (.lit 0) (.mul (.add (.lit 1) (.mul (.lit 2) (.var 1))) (.var 0))) rfl)), add_mul_mod' 0 h hh, mod_lt' 0 h hh]
  have hc2 : (t * (u + u)) % (h + h) = (x + x) % (h + h) := by
    rw [((show (t)*((u) + (u)) = (t)*(u) + (t)*(u) from NatNorm.sound [t, u] (.mul (.var 0) (.add (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) rfl)), ← mod_add _ _ _ hm, hx]
  have hcomp : ∀ r, (t * (u + u)) % (h + h) = r → 0 < r → r < h + h → (t * w) % (h + h) + r = h + h := by
    intro r hr r0 rl
    apply comp (t * w) (t * (u + u)) (h + h) r hm hr r0 rl
    rw [((show (t)*(w) + (t)*((u) + (u)) = (t)*((u) + (u) + (w)) from NatNorm.sound [t, w, u] (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.var 2) (.var 2)))) (.mul (.var 0) (.add (.add (.var 2) (.var 2)) (.var 1))) rfl)), hw]
    exact mod_rep _ 0 _ t hm ((show (t)*((h) + (h)) = 0 + (t)*((h) + (h)) from NatNorm.sound [t, h] (.mul (.var 0) (.add (.var 1) (.var 1))) (.add (.lit 0) (.mul (.var 0) (.add (.var 1) (.var 1)))) rfl))
  cases Nat.lt_or_ge x h with
  | inl l =>
    have r1 : (x + h) % (h + h) = x + h := mod_lt' _ _ (Nat.add_lt_add_right l h)
    have r2 : (x + x) % (h + h) = x + x := mod_lt' _ _ (add_lt_add' _ _ _ _ l l)
    rw [hc2, r2] at hcomp
    have hc := hcomp (x + x) rfl (Nat.lt_of_lt_of_le hx0 (Nat.le_add_right x x)) (add_lt_add' _ _ _ _ l l)
    rw [e1, r1]
    apply add_right_cancel' _ _ (x + x)
    rw [((show (x) + ((x) + (h) + ((t * w) % (h + h))) + ((x) + (x)) = (x) + (x) + (h) + (((t * w) % (h + h)) + ((x) + (x))) from NatNorm.sound [x, h, (t * w) % (h + h)] (.add (.add (.var 0) (.add (.add (.var 0) (.var 1)) (.var 2))) (.add (.var 0) (.var 0))) (.add (.add (.add (.var 0) (.var 0)) (.var 1)) (.add (.var 2) (.add (.var 0) (.var 0)))) rfl)), hc]
    exact ((show (x) + (x) + (h) + ((h) + (h)) = (h) + (h) + (h) + ((x) + (x)) from NatNorm.sound [x, h] (.add (.add (.add (.var 0) (.var 0)) (.var 1)) (.add (.var 1) (.var 1))) (.add (.add (.add (.var 1) (.var 1)) (.var 1)) (.add (.var 0) (.var 0))) rfl))
  | inr g =>
    have ⟨y, hy⟩ := Nat.le.dest g
    have hyh : y < h := Nat.lt_of_add_lt_add_left (hy ▸ x_lt)
    have hy0 : 0 < y := by
      cases y with
      | succ y => exact Nat.succ_pos y
      | zero => exact absurd (by rw [← hy]; rfl) hxh
    have r1 : (x + h) % (h + h) = y := by
      rw [← hy]; apply mod_rep _ _ _ 1 (Nat.lt_of_lt_of_le hyh (Nat.le_add_right h h)); exact ((show (h) + (y) + (h) = (y) + 1*((h) + (h)) from NatNorm.sound [h, y] (.add (.add (.var 0) (.var 1)) (.var 0)) (.add (.var 1) (.mul (.lit 1) (.add (.var 0) (.var 0)))) rfl))
    have r2 : (x + x) % (h + h) = y + y := by
      rw [← hy]; apply mod_rep _ _ _ 1 (add_lt_add' _ _ _ _ hyh hyh); exact ((show (h) + (y) + ((h) + (y)) = (y) + (y) + 1*((h) + (h)) from NatNorm.sound [h, y] (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.add (.add (.var 1) (.var 1)) (.mul (.lit 1) (.add (.var 0) (.var 0)))) rfl))
    rw [hc2, r2] at hcomp
    have hc := hcomp (y + y) rfl (Nat.lt_of_lt_of_le hy0 (Nat.le_add_right y y)) (add_lt_add' _ _ _ _ hyh hyh)
    rw [e1, r1, ← hy]
    apply add_right_cancel' _ _ (y + y)
    rw [((show (h) + (y) + ((y) + ((t * w) % (h + h))) + ((y) + (y)) = (h) + (y) + (y) + (((t * w) % (h + h)) + ((y) + (y))) from NatNorm.sound [h, y, (t * w) % (h + h)] (.add (.add (.add (.var 0) (.var 1)) (.add (.var 1) (.var 2))) (.add (.var 1) (.var 1))) (.add (.add (.add (.var 0) (.var 1)) (.var 1)) (.add (.var 2) (.add (.var 1) (.var 1)))) rfl)), hc]
    exact ((show (h) + (y) + (y) + ((h) + (h)) = (h) + (h) + (h) + ((y) + (y)) from NatNorm.sound [h, y] (.add (.add (.add (.var 0) (.var 1)) (.var 1)) (.add (.var 0) (.var 0))) (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.add (.var 1) (.var 1))) rfl))

/-- **The duplication triple is balanced.** -/
theorem dup_bal (h u w : Nat) (hu : 0 < u) (huh : u < h) (hw : u + u + w = h + h) :
    bal (h + h) [u, u + h, w] = true := by
  have hh : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le u) huh
  have hm : 0 < h + h := Nat.lt_of_lt_of_le hh (Nat.le_add_right h h)
  unfold bal FermatPrime.units
  apply all_fr_intro
  intro t _ hp
  have hg := Nat.eq_of_beq_eq_true hp
  have ht : isOdd t = true := unit_isOdd h t hg
  have hnd : (t * u) % h ≠ 0 := by
    intro z
    have ⟨N, hN⟩ := decomp (t * u) h hh
    rw [z, Nat.zero_add] at hN
    have ⟨k, hk⟩ := euclid t (h + h) h u hg ⟨N, hN⟩ ⟨2 * u, ((show ((h) + (h))*(u) = (h)*(2*(u)) from NatNorm.sound [h, u] (.mul (.add (.var 0) (.var 0)) (.var 1)) (.mul (.var 0) (.mul (.lit 2) (.var 1))) rfl))⟩
    exact not_dvd_small h u k hu huh hk
  show Nat.beq ((t * u) % (h + h) + ((t * (u + h)) % (h + h) + ((t * w) % (h + h) + 0))
    + ((t * u) % (h + h) + ((t * (u + h)) % (h + h) + ((t * w) % (h + h) + 0)))) (3 * (h + h)) = true
  rw [Nat.add_zero, tsum_dup h u w t hh hw ht hnd, ((show (h) + (h) + (h) + ((h) + (h) + (h)) = 3*((h) + (h)) from NatNorm.sound [h] (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.add (.add (.var 0) (.var 0)) (.var 0))) (.mul (.lit 3) (.add (.var 0) (.var 0))) rfl))]
  exact beq_self _

theorem all_mem {α : Type} (P : α → Bool) {a : α} : ∀ {l : List α}, a ∈ l → l.all P = true → P a = true
  | _ :: _, List.Mem.head _, h => by
    have h' : (P a && _) = true := h
    cases e : P a with
    | true => rfl
    | false => rw [e] at h'; exact Bool.noConfusion h'
  | b :: l, List.Mem.tail _ m, h => by
    have h' : (P b && l.all P) = true := h
    cases e : l.all P with
    | true => exact all_mem P m e
    | false => rw [e] at h'; cases e2 : P b <;> rw [e2] at h' <;> exact Bool.noConfusion h'

/-- **The second pair family always splits.** (q ≥ 2, c + 2 = 2q, d + 2 = 4q) -/
theorem fam2_red (q c d : Nat) (hq : 2 ≤ q) (hc : c + 2 = 2 * q) (hd : d + 2 = 4 * q) :
    indec (4 * q) [1, 1 + q, 1 + 2 * q, 1 + 3 * q, c, d] = false := by
  have ⟨r, hr⟩ := Nat.le.dest hq
  -- first triple: u = 1, h = 2q
  have b1 : bal (2 * q + 2 * q) [1, 1 + 2 * q, d] = true := by
    apply dup_bal _ 1 d (Nat.succ_pos 0)
    · rw [← hr]; exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_pos 0)) (by rw [((show 2*(2 + (r)) = 2 + (2 + 2*(r)) from NatNorm.sound [r] (.mul (.lit 2) (.add (.lit 2) (.var 0))) (.add (.lit 2) (.add (.lit 2) (.mul (.lit 2) (.var 0)))) rfl))]; exact Nat.le_add_right 2 _)
    · rw [((show 1 + 1 + (d) = (d) + 2 from NatNorm.sound [d] (.add (.add (.lit 1) (.lit 1)) (.var 0)) (.add (.var 0) (.lit 2)) rfl)), hd]; exact ((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))
  have b2 : bal (2 * q + 2 * q) [1 + q, 1 + q + 2 * q, c] = true := by
    apply dup_bal _ (1 + q) c (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 q))
    · rw [← hr, ((show 2*(2 + (r)) = 1 + (2 + (r)) + (1 + (r)) from NatNorm.sound [r] (.mul (.lit 2) (.add (.lit 2) (.var 0))) (.add (.add (.lit 1) (.add (.lit 2) (.var 0))) (.add (.lit 1) (.var 0))) rfl))]; exact Nat.lt_add_of_pos_right (by rw [Nat.add_comm]; exact Nat.succ_pos r)
    · rw [((show 1 + (q) + (1 + (q)) + (c) = (c) + 2 + 2*(q) from NatNorm.sound [q, c] (.add (.add (.add (.lit 1) (.var 0)) (.add (.lit 1) (.var 0))) (.var 1)) (.add (.add (.var 1) (.lit 2)) (.mul (.lit 2) (.var 0))) rfl)), hc]
  rw [((show 2*(q) + 2*(q) = 4*(q) from NatNorm.sound [q] (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) (.mul (.lit 4) (.var 0)) rfl)), ((show 1 + (q) + 2*(q) = 1 + 3*(q) from NatNorm.sound [q] (.add (.add (.lit 1) (.var 0)) (.mul (.lit 2) (.var 0))) (.add (.lit 1) (.mul (.lit 3) (.var 0))) rfl))] at b2
  rw [((show 2*(q) + 2*(q) = 4*(q) from NatNorm.sound [q] (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) (.mul (.lit 4) (.var 0)) rfl))] at b1
  cases hi : indec (4 * q) [1, 1 + q, 1 + 2 * q, 1 + 3 * q, c, d] with
  | false => rfl
  | true =>
    unfold indec at hi
    rw [splits_eq] at hi
    have mem : ([1, 1 + 2 * q, d], [1 + q, 1 + 3 * q, c]) ∈ splitsG [1, 1 + q, 1 + 2 * q, 1 + 3 * q, c, d] :=
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))
    have := all_mem _ mem hi
    have this' : (([1, 1 + 2 * q, d] : List Nat).isEmpty || ([1 + q, 1 + 3 * q, c] : List Nat).isEmpty ||
      !(bal (4 * q) [1, 1 + 2 * q, d] && bal (4 * q) [1 + q, 1 + 3 * q, c])) = true := this
    rw [b1, b2] at this'
    exact Bool.noConfusion this'

end DupTriple

#print axioms DupTriple.tsum_dup
#print axioms DupTriple.dup_bal
#print axioms DupTriple.all_mem
#print axioms DupTriple.fam2_red
