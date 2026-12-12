/-
  hodge/MailletSplit.lean — T41 cycle 1726 (goal G849e): from the count symmetry of MailletBridge (#x = #(m − x)
  for 1 ≤ x ≤ h, m = 2h + 1) to complementary pairs in the sense of PairsSplit.allPairs, hence (length 6) to a
  2 + 4 split (has24, G526b). Lean 4 core, hand proofs, no axioms.
    sym_of_all     the Boolean check over 1 ≤ x ≤ h gives #x = #y whenever x + y = m, 0 < x, 0 < y
    cnt_erase      a ∈ l ⇒ #z(l) = #z(l.erase a) + [z = a]
    sym_erase      the symmetry survives removing one complementary pair
    pairs_of_sym   symmetric lists with entries in (0, m), m odd, pass allPairs
    split24_of_sym a symmetric balanced 6-list has a 2 + 4 split
-/
import hodge.MailletBridge
import hodge.PairsSplit
import hodge.FermatPrime

namespace MailletSplit
open MailletBridge PairsSplit

/-- Count symmetry under x ↦ m − x (positive residues). -/
def Sym (m : Nat) (c : List Nat) : Prop := ∀ x y, 0 < x → 0 < y → x + y = m → cnt x c = cnt y c

theorem beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b := MailletLin.beq_eq a b h

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (beq_true e) h

theorem add_sub_left' : ∀ x y : Nat, (x + y) - x = y
  | 0, y => by rw [Nat.zero_add]; rfl
  | x + 1, y => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact add_sub_left' x y

theorem add_sub_of_le' : ∀ x m : Nat, x ≤ m → x + (m - x) = m
  | 0, m, _ => by rw [Nat.zero_add]; rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x + 1, m + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add, add_sub_of_le' x m (Nat.le_of_succ_le_succ h)]

theorem lt_irr : ∀ n : Nat, ¬ n < n := MailletBridge.lt_irrefl'

theorem sym_half (h : Nat) (c : List Nat)
    (hall : (rng 1 h).all (fun x => Nat.beq (cnt x c) (cnt (h + h + 1 - x) c)) = true)
    (x y : Nat) (hx : 0 < x) (hxh : x < h + 1) (hxy : x + y = h + h + 1) : cnt x c = cnt y c := by
  have hb := all_rng _ h 1 x hall hx (by rw [Nat.add_comm]; exact hxh)
  have e := beq_true hb
  rw [← hxy, add_sub_left'] at e
  exact e

theorem sym_of_all (h : Nat) (c : List Nat)
    (hall : (rng 1 h).all (fun x => Nat.beq (cnt x c) (cnt (h + h + 1 - x) c)) = true) : Sym (h + h + 1) c := by
  intro x y hx hy hxy
  cases Nat.lt_or_ge x (h + 1) with
  | inl hl => exact sym_half h c hall x y hx hl hxy
  | inr hg =>
    cases Nat.lt_or_ge y (h + 1) with
    | inl hl => exact (sym_half h c hall y x hy hl (by rw [Nat.add_comm]; exact hxy)).symm
    | inr hg' =>
      have s := Nat.add_le_add hg hg'
      rw [hxy] at s
      have e : h + 1 + (h + 1) = (h + h + 1) + 1 := by lib_nat
      rw [e] at s
      exact absurd s (lt_irr _)

theorem cnt_pos_contains (y : Nat) : ∀ l : List Nat, 0 < cnt y l → l.contains y = true
  | [], h => absurd h (lt_irr 0)
  | b :: l, h => by
    cases hyb : Nat.beq y b with
    | true =>
      have e : y = b := beq_true hyb
      rw [← e]
      show (match y == y with | true => true | false => l.contains y) = true
      rw [show (y == y) = true from FamBal.beq_refl' y]
    | false =>
      have h' : 0 < cond (Nat.beq y b) 1 0 + cnt y l := h
      rw [hyb] at h'
      have h2 : 0 < cnt y l := by
        rw [show (cond false 1 0 : Nat) + cnt y l = cnt y l from Nat.zero_add _] at h'
        exact h'
      have hb : (y == b) = false := hyb
      show (match y == b with | true => true | false => l.contains y) = true
      rw [hb]
      exact cnt_pos_contains y l h2

theorem cnt_erase (z a : Nat) : ∀ l : List Nat, l.contains a = true →
    cnt z l = cnt z (l.erase a) + cond (Nat.beq z a) 1 0
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    cases hab : (a == b) with
    | true =>
      have e : a = b := Nat.eq_of_beq_eq_true hab
      rw [← e, erase_head]
      show cond (Nat.beq z a) 1 0 + cnt z l = cnt z l + cond (Nat.beq z a) 1 0
      exact Nat.add_comm _ _
    | false =>
      rw [erase_tail a b l hab]
      show cond (Nat.beq z b) 1 0 + cnt z l = (cond (Nat.beq z b) 1 0 + cnt z (l.erase a)) + cond (Nat.beq z a) 1 0
      rw [cnt_erase z a l (contains_tail a b l hab h), Nat.add_assoc]

/-- z + w = x + y: z = x exactly when w = y. -/
theorem cond_match (x y z w : Nat) (e : z + w = x + y) : cond (Nat.beq z x) 1 0 = cond (Nat.beq w y) 1 0 := by
  cases hz : Nat.beq z x with
  | true =>
    have ez : z = x := beq_true hz
    rw [ez] at e
    rw [BalAppend.add_cancel x w y e, FamBal.beq_refl']
  | false =>
    cases hw : Nat.beq w y with
    | false => rfl
    | true =>
      have ew : w = y := beq_true hw
      rw [ew, Nat.add_comm z y, Nat.add_comm x y] at e
      have ez := BalAppend.add_cancel y z x e
      rw [ez, FamBal.beq_refl'] at hz
      exact Bool.noConfusion hz

theorem sym_erase (m x y : Nat) (l : List Nat) (hxy : x + y = m) (hs : Sym m (x :: l)) (hc : l.contains y = true) :
    Sym m (l.erase y) := by
  intro z w hz hw hzw
  have h1 := hs z w hz hw hzw
  have h1' : cond (Nat.beq z x) 1 0 + cnt z l = cond (Nat.beq w x) 1 0 + cnt w l := h1
  rw [cnt_erase z y l hc, cnt_erase w y l hc] at h1'
  have a1 : cond (Nat.beq z x) 1 0 = cond (Nat.beq w y) 1 0 := cond_match x y z w (by rw [hzw, hxy])
  have a2 : cond (Nat.beq z y) 1 0 = cond (Nat.beq w x) 1 0 :=
    cond_match y x z w (by rw [hzw, ← hxy, Nat.add_comm])
  rw [a1, a2] at h1'
  have e1 : cond (Nat.beq w y) 1 0 + (cnt z (l.erase y) + cond (Nat.beq w x) 1 0)
      = (cond (Nat.beq w y) 1 0 + cond (Nat.beq w x) 1 0) + cnt z (l.erase y) := by lib_nat
  have e2 : cond (Nat.beq w x) 1 0 + (cnt w (l.erase y) + cond (Nat.beq w y) 1 0)
      = (cond (Nat.beq w y) 1 0 + cond (Nat.beq w x) 1 0) + cnt w (l.erase y) := by lib_nat
  rw [e1, e2] at h1'
  exact BalAppend.add_cancel _ _ _ h1'

theorem inR_pos {m x : Nat} (h : inR m x = true) : 0 < x := Nat.le_of_ble_eq_true (andL h)

theorem inR_lt {m x : Nat} (h : inR m x = true) : x < m := Nat.le_of_ble_eq_true (andR h)

/-- Symmetric lists with entries in (0, m), m odd, are unions of complementary pairs. -/
theorem pairs_of_sym (m : Nat) (hodd : ∀ x, x + x ≠ m) : ∀ (f : Nat) (c : List Nat), c.length ≤ f →
    c.all (inR m) = true → Sym m c → allPairs m (f + 1) c = true
  | _, [], _, _, _ => rfl
  | 0, _ :: _, hl, _, _ => absurd hl (Nat.not_succ_le_zero _)
  | f + 1, x :: l, hl, hr, hs => by
    have hr' : (inR m x && l.all (inR m)) = true := hr
    have hx0 := inR_pos (andL hr')
    have hxm := inR_lt (andL hr')
    have hxy : x + (m - x) = m := add_sub_of_le' x m (Nat.le_of_lt hxm)
    have hy0 : 0 < m - x := by
      cases Nat.eq_zero_or_pos (m - x) with
      | inl e => rw [e, Nat.add_zero] at hxy; rw [hxy] at hxm; exact absurd hxm (lt_irr m)
      | inr p => exact p
    have hne : m - x ≠ x := fun e => hodd x (by rw [e] at hxy; exact hxy)
    have hc1 : cnt (m - x) (x :: l) = cnt x (x :: l) := (hs x (m - x) hx0 hy0 hxy).symm
    have hc2 : cnt x (x :: l) = 1 + cnt x l := by
      show cond (Nat.beq x x) 1 0 + cnt x l = 1 + cnt x l
      rw [FamBal.beq_refl']; rfl
    have hc3 : cnt (m - x) (x :: l) = cnt (m - x) l := by
      show cond (Nat.beq (m - x) x) 1 0 + cnt (m - x) l = cnt (m - x) l
      rw [beq_false hne]
      exact Nat.zero_add _
    have hpos : 0 < cnt (m - x) l := by
      rw [← hc3, hc1, hc2, Nat.add_comm]; exact Nat.succ_pos _
    have hcon := cnt_pos_contains (m - x) l hpos
    have hl' : (l.erase (m - x)).length ≤ f := by
      have e := len_erase (m - x) l hcon
      have hl2 : l.length ≤ f := Nat.le_of_succ_le_succ hl
      rw [← e] at hl2
      exact Nat.le_of_succ_le hl2
    have ih := pairs_of_sym m hodd f (l.erase (m - x)) hl' (all_erase _ _ l (andR hr'))
      (sym_erase m x (m - x) l hxy hs hcon)
    show (l.contains (m - x) && allPairs m (f + 1) (l.erase (m - x))) = true
    rw [hcon, ih]
    rfl

/-- **2 + 4 split from the symmetry.** -/
theorem split24_of_sym (m' : Nat) (hodd : ∀ x, x + x ≠ m' + 1) (c : List Nat) (h6 : c.length = 6)
    (hr : c.all (inR (m' + 1)) = true) (hs : Sym (m' + 1) c) : Split24.has24 (m' + 1) c = true := by
  have hp := pairs_of_sym (m' + 1) hodd 6 c (by rw [h6]; exact Nat.le_refl 6) hr hs
  cases c with
  | nil => exact Nat.noConfusion h6
  | cons x l => exact has24_of_pairs m' x l hr hp

theorem odd_ne : ∀ x h : Nat, x + x ≠ h + h + 1
  | 0, h, e => by
    have e' : 0 = (h + h) + 1 := e
    exact Nat.noConfusion e'
  | x + 1, 0, e => by
    have e' : (x + x + 1) + 1 = 0 + 1 := by rw [← e]; lib_nat
    have e2 := Nat.succ.inj e'
    exact Nat.noConfusion e2
  | x + 1, h + 1, e => by
    have e' : (x + x) + 2 = (h + h + 1) + 2 := by
      have a : (x + 1) + (x + 1) = (x + x) + 2 := by lib_nat
      have b : (h + 1) + (h + 1) + 1 = (h + h + 1) + 2 := by lib_nat
      rw [← a, ← b]; exact e
    exact odd_ne x h (Nat.succ.inj (Nat.succ.inj e'))

theorem all_mem (P : Nat → Bool) (y : Nat) : ∀ l : List Nat, l.all P = true → y ∈ l → P y = true
  | [], _, hm => nomatch hm
  | b :: l, h, hm => by
    have h' : (P b && l.all P) = true := h
    cases hm with
    | head => exact andL h'
    | tail _ hm' => exact all_mem P y l (andR h') hm'

theorem all_contains (P : Nat → Bool) (t : Nat) : ∀ l : List Nat, l.all P = true → l.contains t = true → P t = true
  | [], _, hc => Bool.noConfusion hc
  | b :: l, h, hc => by
    have h' : (P b && l.all P) = true := h
    cases htb : (t == b) with
    | true =>
      have e : t = b := Nat.eq_of_beq_eq_true htb
      rw [e]; exact andL h'
    | false => exact all_contains P t l (andR h') (contains_tail t b l htb hc)

theorem tsum_same (m t : Nat) : ∀ c : List Nat, Indecomp.tsum m t c = MailletBridge.tsum m t c
  | [] => rfl
  | a :: l => by
    show (t * a) % m + Indecomp.tsum m t l = (t * a) % m + MailletBridge.tsum m t l
    rw [tsum_same m t l]

/-- Balance over all units gives the balance for 1 ≤ t ≤ h, once those t are checked to be units. -/
theorem bal_half (m h : Nat) (hU : (rng 1 h).all (fun t => (FermatPrime.units m).contains t) = true)
    (c : List Nat) (hb : Indecomp.bal m c = true) :
    ∀ t, 1 ≤ t → t < 1 + h → MailletBridge.tsum m t c + MailletBridge.tsum m t c = c.length * m := by
  intro t h1 h2
  have hu := all_rng _ h 1 t hU h1 h2
  have hb' := all_contains _ t _ hb hu
  have e := beq_true hb'
  rw [tsum_same] at e
  exact e

theorem inR_all (m : Nat) (c : List Nat) (hr : c.all (inR m) = true) : ∀ y, y ∈ c → 0 < y ∧ y < m :=
  fun y hy => ⟨inR_pos (all_mem _ y c hr hy), inR_lt (all_mem _ y c hr hy)⟩

end MailletSplit

#print axioms MailletSplit.add_sub_left'
#print axioms MailletSplit.add_sub_of_le'
#print axioms MailletSplit.sym_of_all
#print axioms MailletSplit.cnt_pos_contains
#print axioms MailletSplit.cnt_erase
#print axioms MailletSplit.cond_match
#print axioms MailletSplit.sym_erase
#print axioms MailletSplit.pairs_of_sym
#print axioms MailletSplit.split24_of_sym
#print axioms MailletSplit.odd_ne
#print axioms MailletSplit.all_mem
#print axioms MailletSplit.all_contains
#print axioms MailletSplit.tsum_same
#print axioms MailletSplit.bal_half
#print axioms MailletSplit.inR_all
