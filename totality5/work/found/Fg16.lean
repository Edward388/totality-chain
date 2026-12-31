/-
  T185 (Fagin: NP = ESO), part 16. found/Fg16 — under the natural order the
  tableau's tuple predicates are conditions on base-n values: least tuple =
  value 0, greatest = value n^d - 1, successor = value + 1, equality =
  equality, unary positions = values < n, the last unary position =
  value n - 1.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg15

namespace Found

namespace Fg

open Gt

theorem lmap_id' : (l : List Nat) → lmapG (fun x => x) l = l
  | [] => rfl
  | x :: l => by show x :: lmapG (fun x => x) l = x :: l; rw [lmap_id' l]

theorem tupEq_id (B : FStr) : (xs ys : List Nat) → lenG xs = lenG ys → (TupEq B (fun x => x) xs ys ↔ xs = ys)
  | [], [], _ => ⟨fun _ => rfl, fun _ => trivial⟩
  | x :: xs, y :: ys, hl => ⟨fun ⟨h1, h2⟩ => by
        show x :: xs = y :: ys
        rw [show x = y from h1, (tupEq_id B xs ys (Nat.succ.inj hl)).1 h2],
      fun h => have e := List.cons.inj h; ⟨e.1, (tupEq_id B xs ys (Nat.succ.inj hl)).2 e.2⟩⟩
  | [], _ :: _, hl => Nat.noConfusion hl
  | _ :: _, [], hl => Nat.noConfusion hl

theorem split_last : (e : Nat) → (l : List Nat) → lenG l = e + 1 → ∃ p x, lenG p = e ∧ l = appG p [x]
  | 0, [x], _ => ⟨[], x, rfl, rfl⟩
  | 0, [], h => Nat.noConfusion h
  | 0, _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)
  | _ + 1, [], h => Nat.noConfusion h
  | e + 1, a :: l, h => match split_last e l (Nat.succ.inj h) with
    | ⟨p, x, hp, hl⟩ => ⟨a :: p, x, congrArg (· + 1) hp, by rw [hl]; rfl⟩

theorem pow_pos1 (n : Nat) (hn : 1 ≤ n) : (k : Nat) → 1 ≤ n ^ k
  | 0 => by rw [Nat.pow_zero]; exact Nat.le_refl 1
  | k + 1 => by rw [Nat.pow_succ]; exact Nat.le_trans (pow_pos1 n hn k) (Nat.le_mul_of_pos_right _ hn)

theorem allMaxL_of_num (n : Nat) (hn : 1 ≤ n) : (l : List Nat) → DigitsLt n l → num n l + 1 = n ^ lenG l → AllMaxL n l
  | [], _, _ => trivial
  | a :: as, ⟨ha, hs⟩, h => by
    have hk := num_lt n as hs
    have h' : a * n ^ lenG as + num n as + 1 = n ^ (lenG as + 1) := h
    have hpos : 1 ≤ n ^ lenG as := pow_pos1 n hn (lenG as)
    have ha' : a + 1 = n := match Nat.lt_or_ge (a + 1) n with
      | .inl hl => by
        have h1 : a * n ^ lenG as + num n as + 1 ≤ (a + 1) * n ^ lenG as := by
          rw [Nat.add_assoc, Nat.succ_mul]; exact Nat.add_le_add_left hk _
        have h2 : (a + 1) * n ^ lenG as < (a + 1 + 1) * n ^ lenG as := by
          rw [Nat.succ_mul (a + 1)]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hpos _)
        have h3 : (a + 1 + 1) * n ^ lenG as ≤ n * n ^ lenG as := Nat.mul_le_mul_right _ hl
        have q := Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
        rw [h', Nat.pow_succ, Nat.mul_comm] at q
        exact absurd q (Nat.lt_irrefl _)
      | .inr hg => Nat.le_antisymm ha hg
    refine ⟨ha', allMaxL_of_num n hn as hs ?_⟩
    have q : a * n ^ lenG as + (num n as + 1) = a * n ^ lenG as + n ^ lenG as := by
      rw [← Nat.add_assoc, h', Nat.pow_succ, ← ha', Nat.mul_succ, Nat.mul_comm]
    exact addLeftCancel _ q

theorem digits_prefix (n : Nat) : (p l : List Nat) → DigitsLt n (appG p l) → DigitsLt n p ∧ DigitsLt n l
  | [], _, h => ⟨trivial, h⟩
  | _ :: p, l, ⟨ha, h⟩ => ⟨⟨ha, (digits_prefix n p l h).1⟩, (digits_prefix n p l h).2⟩

namespace TabP

variable (P : TabP) {B : FStr} (hN : ∀ x y, x < B.n → y < B.n → (ltR P.iLT B x y ↔ x < y)) (hn : 1 ≤ B.n)

include hN hn in
theorem mn_iff {xs : List Nat} (hx : DigitsLt B.n xs) : P.Mn B xs ↔ num B.n xs = 0 := by
  have q := allMin_nat P.iLT hN (fun x => x) xs (by rw [lmap_id']; exact hx)
  rw [lmap_id'] at q
  exact q.trans (num_zero_iff B.n hn xs hx).symm

include hN hn in
theorem mx_iff {xs : List Nat} (hx : DigitsLt B.n xs) : P.Mx B xs ↔ num B.n xs + 1 = B.n ^ lenG xs := by
  have q := allMax_nat P.iLT hN (fun x => x) xs (by rw [lmap_id']; exact hx)
  rw [lmap_id'] at q
  exact q.trans ⟨num_max B.n hn xs, allMaxL_of_num B.n hn xs hx⟩

include hN hn in
theorem sc_iff {xs ys : List Nat} (hl : lenG xs = lenG ys) (hx : DigitsLt B.n xs) (hy : DigitsLt B.n ys) :
    P.Sc B xs ys ↔ num B.n ys = num B.n xs + 1 := by
  have q := tupSucc_nat P.iLT hN (fun x => x) xs ys hl (by rw [lmap_id']; exact hx) (by rw [lmap_id']; exact hy)
  rw [lmap_id', lmap_id'] at q
  refine q.trans ⟨fun ⟨h1, h2⟩ => by rw [h2]; exact (inc_spec B.n hn xs hx h1).2, fun h => ?_⟩
  have hnm : ¬ AllMaxL B.n xs := fun hm => by
    have e := num_max B.n hn xs hm
    have q2 := num_lt B.n ys hy
    rw [h, e, hl] at q2
    exact Nat.lt_irrefl _ q2
  have r := inc_spec B.n hn xs hx hnm
  exact ⟨hnm, num_inj B.n ys _ (by rw [incL_len]; exact hl.symm) hy r.1 (h.trans r.2.symm)⟩

omit hN hn in
theorem eqt_iff {xs ys : List Nat} (hl : lenG xs = lenG ys) : TabP.Eqt B xs ys ↔ xs = ys := tupEq_id B xs ys hl

theorem one_tuple : (x : List Nat) → lenG x = 1 → ∃ x0, x = [x0]
  | [x0], _ => ⟨x0, rfl⟩
  | [], h => Nat.noConfusion h
  | _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)

include hN hn in
theorem unary_iff {s : List Nat} (hs : TabP.Tu B P.d s) : P.Unary B s ↔ num B.n s < B.n := by
  constructor
  · intro ⟨p, ⟨hpl, hpd⟩, x, ⟨hxl, hxd⟩, hmn, he⟩
    match one_tuple x hxl with
    | ⟨x0, hx0⟩ =>
    subst hx0
    have hs' : s = appG p [x0] := (eqt_iff (B := B) (by rw [len_appG, hpl, hs.1]; rfl)).1 he
    rw [hs', num_app1, (P.mn_iff hN hn hpd).1 hmn, Nat.zero_mul, Nat.zero_add]
    exact hxd.1
  · intro h
    match split_last P.e s hs.1 with
    | ⟨p, x0, hpl, hsp⟩ =>
    have hd := digits_prefix B.n p [x0] (hsp ▸ hs.2)
    rw [hsp, num_app1] at h
    have hp0 : num B.n p = 0 := match num B.n p, h with
      | 0, _ => rfl
      | k + 1, h => absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left B.n (Nat.succ_pos k))
          (Nat.le_add_right _ _)) h) (Nat.lt_irrefl _)
    exact ⟨p, ⟨hpl, hd.1⟩, [x0], ⟨rfl, hd.2⟩, (P.mn_iff hN hn hd.1).2 hp0,
      (eqt_iff (B := B) (by rw [hsp, len_appG, len_appG]; rfl)).2 (by rw [hsp]; rfl)⟩

theorem num_single (n x0 : Nat) : num n [x0] = x0 := by
  show x0 * n ^ 0 + 0 = x0
  rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]

include hN hn in
theorem unaryLast_iff {s : List Nat} (hs : TabP.Tu B P.d s) : P.UnaryLast B s ↔ num B.n s + 1 = B.n := by
  constructor
  · intro ⟨p, ⟨hpl, hpd⟩, x, ⟨hxl, hxd⟩, hmn, hmx, he⟩
    match one_tuple x hxl with
    | ⟨x0, hx0⟩ =>
    subst hx0
    have hs' : s = appG p [x0] := (eqt_iff (B := B) (by rw [len_appG, hpl, hs.1]; rfl)).1 he
    have hm := (P.mx_iff hN hn hxd).1 hmx
    rw [num_single] at hm
    have hp1 : B.n ^ lenG [x0] = B.n := by show B.n ^ (0 + 1) = B.n; rw [Nat.zero_add, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hs', num_app1, (P.mn_iff hN hn hpd).1 hmn, Nat.zero_mul, Nat.zero_add, hm, hp1]
  · intro h
    match split_last P.e s hs.1 with
    | ⟨p, x0, hpl, hsp⟩ =>
    have hd := digits_prefix B.n p [x0] (hsp ▸ hs.2)
    rw [hsp, num_app1] at h
    have hp0 : num B.n p = 0 := match num B.n p, h with
      | 0, _ => rfl
      | k + 1, h => absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left B.n (Nat.succ_pos k))
          (Nat.le_add_right _ _)) (Nat.lt_of_succ_le (Nat.le_of_eq h))) (Nat.lt_irrefl _)
    rw [hp0, Nat.zero_mul, Nat.zero_add] at h
    exact ⟨p, ⟨hpl, hd.1⟩, [x0], ⟨rfl, hd.2⟩, (P.mn_iff hN hn hd.1).2 hp0,
      (P.mx_iff hN hn hd.2).2 (by
        rw [num_single]
        show x0 + 1 = B.n ^ (0 + 1)
        rw [Nat.zero_add, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact h),
      (eqt_iff (B := B) (by rw [hsp, len_appG, len_appG]; rfl)).2 (by rw [hsp]; rfl)⟩

end TabP

end Fg

end Found

#print axioms Found.Fg.tupEq_id
#print axioms Found.Fg.split_last
#print axioms Found.Fg.allMaxL_of_num
#print axioms Found.Fg.TabP.sc_iff
#print axioms Found.Fg.TabP.unary_iff
#print axioms Found.Fg.TabP.unaryLast_iff
#print axioms Found.Fg.lmap_id'
#print axioms Found.Fg.pow_pos1
#print axioms Found.Fg.digits_prefix
#print axioms Found.Fg.TabP.mn_iff
#print axioms Found.Fg.TabP.mx_iff
#print axioms Found.Fg.TabP.eqt_iff
#print axioms Found.Fg.TabP.one_tuple
#print axioms Found.Fg.TabP.num_single
