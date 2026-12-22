import lib.acc.AccSignQ
import lib.acc.AccSignFix
/-
  lib/acc/AccSpare.lean — T46 shared library, P vs NP cell 5' (round 362, walls W53/W58: spare ones avoiding fixed
  literals). Counting lemmas for a fixed-literal list K: at most |K| positions are fixed (hitK, via sw_or_le and the
  single-point bound one_pt); among the positions L, …, L + e − 1 at least e − |K| are free (free_ge); the first c free
  positions at or after L (spare) number exactly c whenever c ≤ the free count (spare_cnt). Also the split of a sum
  along a Boolean selector (sw_cond).
    sw_mono, sw_or_le, one_pt, hitK, cntF, spare, spare_inv, spare_cnt, sw_cond, cnt_ble, free_ge
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSpare
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccSignFix (memK cK)
open LibAccSignQ (sw_add blt_lt blt_ge)

theorem sw_mono (x y : Nat → Bool) : ∀ n, (∀ j, j < n → x j = true → y j = true) →
    sw (fun _ => 1) x n ≤ sw (fun _ => 1) y n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    show sw (fun _ => 1) x n + cond (x n) 1 0 ≤ sw (fun _ => 1) y n + cond (y n) 1 0
    have ih := sw_mono x y n (fun j hj => h j (Nat.lt_succ_of_lt hj))
    cases hx : x n
    · exact Nat.le_trans (Nat.add_le_add_right ih 0) (Nat.add_le_add_left (Nat.zero_le _) _)
    · rw [h n (Nat.lt_succ_self n) hx]; exact Nat.add_le_add_right ih 1

theorem sw_or_le (x y : Nat → Bool) : ∀ n,
    sw (fun _ => 1) (fun j => x j || y j) n ≤ sw (fun _ => 1) x n + sw (fun _ => 1) y n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show sw (fun _ => 1) (fun j => x j || y j) n + cond (x n || y n) 1 0
      ≤ sw (fun _ => 1) x n + cond (x n) 1 0 + (sw (fun _ => 1) y n + cond (y n) 1 0)
    have ih := sw_or_le x y n
    generalize sw (fun _ => 1) (fun j => x j || y j) n = A at ih ⊢
    generalize sw (fun _ => 1) x n = B at ih ⊢
    generalize sw (fun _ => 1) y n = C at ih ⊢
    have e : B + cond (x n) 1 0 + (C + cond (y n) 1 0) = (B + C) + (cond (x n) 1 0 + cond (y n) 1 0) := by lib_nat
    rw [e]
    apply Nat.add_le_add ih
    cases x n <;> cases y n <;> decide

theorem one_pt (p : Nat) : ∀ n, sw (fun _ => 1) (fun j => Nat.beq p j) n ≤ 1 ∧
    (n ≤ p → sw (fun _ => 1) (fun j => Nat.beq p j) n = 0)
  | 0 => ⟨Nat.zero_le 1, fun _ => rfl⟩
  | n + 1 => by
    have ih := one_pt p n
    show sw (fun _ => 1) (fun j => Nat.beq p j) n + cond (Nat.beq p n) 1 0 ≤ 1 ∧
      (n + 1 ≤ p → sw (fun _ => 1) (fun j => Nat.beq p j) n + cond (Nat.beq p n) 1 0 = 0)
    match Nat.decEq p n with
    | isTrue e =>
      subst e
      rw [beq_self, ih.2 (Nat.le_refl _)]
      exact ⟨Nat.le_refl 1, fun h => absurd h (Nat.not_succ_le_self _)⟩
    | isFalse ne =>
      rw [LibAccMod2Affine.beq_ne ne]
      exact ⟨ih.1, fun h => ih.2 (Nat.le_of_succ_le h)⟩

/-- **At most |K| positions are fixed.** -/
theorem hitK : ∀ (K : List (Prod Nat Bool)) (n : Nat), sw (fun _ => 1) (fun j => memK K j) n ≤ K.length
  | [], n => by
    show sw (fun _ => 1) (fun _ => false) n ≤ 0
    rw [LibAccFormTab.sw_false]
    exact Nat.le_refl 0
  | q :: K, n => by
    show sw (fun _ => 1) (fun j => Nat.beq q.1 j || memK K j) n ≤ K.length + 1
    exact Nat.le_trans (sw_or_le _ _ n) (by
      rw [Nat.add_comm K.length 1]
      exact Nat.add_le_add (one_pt q.1 n).1 (hitK K n))

/-- number of free positions j' with L ≤ j' < j. -/
def cntF (K : List (Prod Nat Bool)) (L : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => cntF K L j + cond (Nat.ble L j && !memK K j) 1 0

/-- the first c free positions at or after L. -/
def spare (K : List (Prod Nat Bool)) (L c j : Nat) : Bool := Nat.ble L j && !memK K j && Nat.blt (cntF K L j) c

theorem blt_false {a c : Nat} (h : c ≤ a) : Nat.blt a c = false := by
  cases q : Nat.blt a c
  · rfl
  · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true q) h) (Nat.lt_irrefl _)

theorem spare_inv (K : List (Prod Nat Bool)) (L c : Nat) : ∀ n,
    (cntF K L n ≤ c → sw (fun _ => 1) (spare K L c) n = cntF K L n) ∧
    (c ≤ cntF K L n → sw (fun _ => 1) (spare K L c) n = c)
  | 0 => ⟨fun _ => rfl, fun h => (Nat.le_antisymm h (Nat.zero_le c)).symm ▸ rfl⟩
  | n + 1 => by
    have ih := spare_inv K L c n
    show (cntF K L n + cond (Nat.ble L n && !memK K n) 1 0 ≤ c →
        sw (fun _ => 1) (spare K L c) n + cond (Nat.ble L n && !memK K n && Nat.blt (cntF K L n) c) 1 0
          = cntF K L n + cond (Nat.ble L n && !memK K n) 1 0) ∧
      (c ≤ cntF K L n + cond (Nat.ble L n && !memK K n) 1 0 →
        sw (fun _ => 1) (spare K L c) n + cond (Nat.ble L n && !memK K n && Nat.blt (cntF K L n) c) 1 0 = c)
    cases hf : (Nat.ble L n && !memK K n)
    · exact ⟨fun h => by rw [ih.1 h]; rfl, fun h => by rw [ih.2 h]; rfl⟩
    · match Nat.lt_or_ge (cntF K L n) c with
      | .inl l =>
        rw [blt_lt l, ih.1 (Nat.le_of_lt l)]
        exact ⟨fun _ => rfl, fun h => Nat.le_antisymm l h⟩
      | .inr l =>
        rw [blt_false l, ih.2 l]
        exact ⟨fun h => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le l) h) (Nat.lt_irrefl c), fun _ => rfl⟩

theorem spare_cnt (K : List (Prod Nat Bool)) (L c n : Nat) (h : c ≤ cntF K L n) :
    sw (fun _ => 1) (spare K L c) n = c := (spare_inv K L c n).2 h

/-- **Split of a sum along a selector.** -/
theorem sw_cond (a : Nat → Nat) (e u v : Nat → Bool) : ∀ n,
    sw a (fun j => cond (e j) (u j) (v j)) n = sw a (fun j => e j && u j) n + sw a (fun j => !e j && v j) n
  | 0 => rfl
  | n + 1 => by
    show sw a (fun j => cond (e j) (u j) (v j)) n + cond (cond (e n) (u n) (v n)) (a n) 0
      = sw a (fun j => e j && u j) n + cond (e n && u n) (a n) 0 + (sw a (fun j => !e j && v j) n + cond (!e n && v n) (a n) 0)
    rw [sw_cond a e u v n]
    generalize sw a (fun j => e j && u j) n = A
    generalize sw a (fun j => !e j && v j) n = B
    generalize a n = X
    cases e n <;> cases u n <;> cases v n <;> dsimp only [cond, and, not] <;> lib_nat

/-- cntF counts free positions: cntF + fixed hits in [L, n) = number of positions in [L, n). -/
theorem cnt_ble (K : List (Prod Nat Bool)) (L : Nat) : ∀ n,
    cntF K L n + sw (fun _ => 1) (fun j => Nat.ble L j && memK K j) n = sw (fun _ => 1) (fun j => Nat.ble L j) n
  | 0 => rfl
  | n + 1 => by
    show cntF K L n + cond (Nat.ble L n && !memK K n) 1 0
        + (sw (fun _ => 1) (fun j => Nat.ble L j && memK K j) n + cond (Nat.ble L n && memK K n) 1 0)
      = sw (fun _ => 1) (fun j => Nat.ble L j) n + cond (Nat.ble L n) 1 0
    rw [← cnt_ble K L n]
    generalize cntF K L n = A
    generalize sw (fun _ => 1) (fun j => Nat.ble L j && memK K j) n = B
    cases Nat.ble L n <;> cases memK K n <;> dsimp only [cond, and, not] <;> lib_nat

/-- **At least e − |K| free positions in [L, L + e): e ≤ cntF (L + e) + |K|.** -/
theorem free_ge (K : List (Prod Nat Bool)) (L e : Nat) : e ≤ cntF K L (L + e) + K.length := by
  have c1 := cnt_ble K L (L + e)
  have c2 : sw (fun _ => 1) (fun j => Nat.ble L j) (L + e) = e := by
    rw [sw_add]
    rw [sw_congr _ (fun j => Nat.ble L j) (fun _ => false) L (fun t ht => by
      cases q : Nat.ble L t
      · rfl
      · exact absurd (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true q) ht) (Nat.lt_irrefl _)),
      LibAccFormTab.sw_false, Nat.zero_add,
      sw_congr _ _ (fun _ => true) e (fun t _ => Nat.ble_eq_true_of_le (Nat.le_add_right L t))]
    exact LibAccMod2Affine.sw_ones e
  have c3 : sw (fun _ => 1) (fun j => Nat.ble L j && memK K j) (L + e) ≤ K.length :=
    Nat.le_trans (sw_mono _ _ (L + e) (fun j _ h => by
      cases q : memK K j
      · have z : (Nat.ble L j && false) = false := by cases Nat.ble L j <;> rfl
        rw [q, z] at h; exact absurd h (by decide)
      · rfl)) (hitK K (L + e))
  rw [c2] at c1
  exact Nat.le_trans (Nat.le_of_eq c1.symm) (Nat.add_le_add_left c3 _)

end LibAccSpare

#print axioms LibAccSpare.sw_mono
#print axioms LibAccSpare.sw_or_le
#print axioms LibAccSpare.one_pt
#print axioms LibAccSpare.hitK
#print axioms LibAccSpare.blt_false
#print axioms LibAccSpare.spare_inv
#print axioms LibAccSpare.spare_cnt
#print axioms LibAccSpare.sw_cond
#print axioms LibAccSpare.cnt_ble
#print axioms LibAccSpare.free_ge
