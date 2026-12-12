/-
  hodge/LinCert33.lean — T41 cycle 1868 (goals G861, G769): F_33 (m = 462, the composite member of the 1 + 14k family)
  is indecomposable, by a linear certificate over all units instead of subgroup averages.
  A balanced part A satisfies 2·T_t(A) = |A|·m for every unit t. With integer weights λ_t = lp − ln on 31 units the
  combination Σ λ_t (2⟨t·x⟩ − m) equals L·[x = c_k] − α₁[x = s₁] − α₂[x = s₂] on every element x of c (checked by
  rfl as PT x + Em x = NT x + Ep x), so the counts n_x of A satisfy L·n_k + α₁⁻n₁ + α₂⁻n₂ = α₁⁺n₁ + α₂⁺n₂
  (row_eq). The kernel of the unit matrix is span(1, v) (rank 31 of 33): the counts of the two free elements s₁, s₂
  decide all others, the two mixed cases are impossible and the two pure ones give A = ∅ or B = ∅.
    lin          gs PT A = gs NT A for balanced A
    row_eq       the count relation of each certificate row
    lincert      indec 462 F33 = true
  The weights were found by exact Gaussian elimination (tools/g861_cert.py, computation only).
  Lean 4 core plus hodge/AvgIndec.
-/
import hodge.AvgIndec

namespace LinCert33
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamBal FamIndec3 Q4Conv QFamPrime AvgIndec

def F33 : List Nat := [1, 15, 29, 43, 57, 71, 85, 297, 113, 127, 141, 155, 169, 183, 197, 211, 225, 239, 253, 267, 281, 295, 309, 323, 337, 351, 365, 379, 393, 407, 421, 435, 449]

structure Row where
  ck : Nat
  L : Nat
  a1p : Nat
  a1n : Nat
  a2p : Nat
  a2n : Nat
  T : List (Nat × Nat × Nat)

def ind (s x : Nat) : Nat := if Nat.beq x s = true then 1 else 0

def cnt (s : Nat) (A : List Nat) : Nat := gs (ind s) A

def PT (m : Nat) : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (t, lp, ln) :: T, x => (lp * ((t * x) % m + (t * x) % m) + ln * m) + PT m T x

def NT (m : Nat) : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (t, lp, ln) :: T, x => (ln * ((t * x) % m + (t * x) % m) + lp * m) + NT m T x

def Em (s1 s2 : Nat) (r : Row) (x : Nat) : Nat := r.a1p * ind s1 x + r.a2p * ind s2 x

def Ep (s1 s2 : Nat) (r : Row) (x : Nat) : Nat := r.L * ind r.ck x + (r.a1n * ind s1 x + r.a2n * ind s2 x)

def rowOK (m s1 s2 : Nat) (c : List Nat) (r : Row) : Bool :=
  r.T.all (fun e => Nat.blt e.1 m && Nat.beq (Nat.gcd e.1 m) 1) &&
  c.all (fun x => Nat.beq (PT m r.T x + Em s1 s2 r x) (NT m r.T x + Ep s1 s2 r x))

def allows (r : Row) (n1 n2 nk : Nat) : Bool :=
  Nat.beq (r.a1p * n1 + r.a2p * n2) (r.L * nk + (r.a1n * n1 + r.a2n * n2))

theorem add_left_cancel' (n a b : Nat) (h : n + a = n + b) : a = b :=
  add_right_cancel' a b n (by rw [Nat.add_comm a n, Nat.add_comm b n]; exact h)

theorem and_tt {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact nomatch h
  | true => exact ⟨rfl, h⟩

theorem gs_lin (lp ln m : Nat) (g : Nat → Nat) : ∀ A : List Nat,
    gs (fun x => lp * (g x + g x) + ln * m) A = lp * (gs g A + gs g A) + ln * (m * A.length)
  | [] => rfl
  | x :: A => by
    show (lp * (g x + g x) + ln * m) + gs (fun x => lp * (g x + g x) + ln * m) A
      = lp * ((g x + gs g A) + (g x + gs g A)) + ln * (m * (A.length + 1))
    rw [gs_lin lp ln m g A]; lib_nat

theorem gs_mul (w : Nat) (g : Nat → Nat) : ∀ A : List Nat, gs (fun x => w * g x) A = w * gs g A
  | [] => rfl
  | x :: A => by
    show w * g x + gs (fun x => w * g x) A = w * (g x + gs g A)
    rw [gs_mul w g A]; lib_nat

theorem gs_congr (f g : Nat → Nat) : ∀ A : List Nat, (∀ x, x ∈ A → f x = g x) → gs f A = gs g A
  | [], _ => rfl
  | x :: A, h => by
    show f x + gs f A = g x + gs g A
    rw [h x (List.Mem.head _), gs_congr f g A (fun y hy => h y (List.Mem.tail _ hy))]

theorem lin (m : Nat) (A : List Nat) : ∀ T : List (Nat × Nat × Nat),
    (∀ e, e ∈ T → tsum m e.1 A + tsum m e.1 A = A.length * m) → gs (PT m T) A = gs (NT m T) A
  | [], _ => by
    show gs (fun _ => 0) A = gs (fun _ => 0) A; rfl
  | (t, lp, ln) :: T, h => by
    have e1 : gs (PT m ((t, lp, ln) :: T)) A
        = gs (fun x => lp * ((t * x) % m + (t * x) % m) + ln * m) A + gs (PT m T) A :=
      gs_addf (fun x => lp * ((t * x) % m + (t * x) % m) + ln * m) (PT m T) A
    have e2 : gs (NT m ((t, lp, ln) :: T)) A
        = gs (fun x => ln * ((t * x) % m + (t * x) % m) + lp * m) A + gs (NT m T) A :=
      gs_addf (fun x => ln * ((t * x) % m + (t * x) % m) + lp * m) (NT m T) A
    have h0 := h (t, lp, ln) (List.Mem.head _)
    have ih := lin m A T (fun e he => h e (List.Mem.tail _ he))
    rw [e1, e2, gs_lin lp ln m (fun x => (t * x) % m) A, gs_lin ln lp m (fun x => (t * x) % m) A, ih]
    rw [tsum_gs] at h0
    show lp * (gs (fun x => (t * x) % m) A + gs (fun x => (t * x) % m) A) + ln * (m * A.length) + gs (NT m T) A
      = ln * (gs (fun x => (t * x) % m) A + gs (fun x => (t * x) % m) A) + lp * (m * A.length) + gs (NT m T) A
    rw [h0]; lib_nat

theorem mem_of_cnt (x : Nat) : ∀ l : List Nat, 0 < cnt x l → x ∈ l
  | [], h => nomatch h
  | y :: l, h => by
    cases hb : Nat.beq y x with
    | true => rw [Nat.eq_of_beq_eq_true hb]; exact List.Mem.head _
    | false =>
      have e : cnt x (y :: l) = cnt x l := by
        show ind x y + cnt x l = cnt x l
        unfold ind; rw [hb]; show 0 + cnt x l = cnt x l; lib_nat
      rw [e] at h
      exact List.Mem.tail _ (mem_of_cnt x l h)

theorem cnt_pos (x : Nat) : ∀ l : List Nat, x ∈ l → 0 < cnt x l
  | [], h => nomatch h
  | y :: l, h => by
    show 0 < ind x y + cnt x l
    cases h with
    | head => unfold ind; rw [beq_refl' x]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_right 1 _)
    | tail _ h' => exact Nat.lt_of_lt_of_le (cnt_pos x l h') (Nat.le_add_left _ _)

theorem mem_split (c A B : List Nat) (hs : (A, B) ∈ splits c) (x : Nat) (hx : x ∈ A) : x ∈ c := by
  have e := FamIndec3.splits_gs (ind x) c A B hs
  exact mem_of_cnt x c (Nat.lt_of_lt_of_le (cnt_pos x A hx) (by rw [show cnt x c = gs (ind x) A + gs (ind x) B from e.symm]; exact Nat.le_add_right _ _))

theorem mem_split_r (c A B : List Nat) (hs : (A, B) ∈ splits c) (x : Nat) (hx : x ∈ B) : x ∈ c := by
  have e := FamIndec3.splits_gs (ind x) c A B hs
  exact mem_of_cnt x c (Nat.lt_of_lt_of_le (cnt_pos x B hx) (by rw [show cnt x c = gs (ind x) A + gs (ind x) B from e.symm]; exact Nat.le_add_left _ _))

theorem all_mem2 {α : Type} (P : α → Bool) (l : List α) (h : l.all P = true) (r : α) (hr : r ∈ l) : P r = true :=
  all_mem' P l h r hr

theorem row_eq (m s1 s2 : Nat) (c A B : List Nat) (hs : (A, B) ∈ splits c) (hb : bal m A = true) (r : Row)
    (hr : rowOK m s1 s2 c r = true) : allows r (cnt s1 A) (cnt s2 A) (cnt r.ck A) = true := by
  have h2 := and_tt hr
  have hT : ∀ e, e ∈ r.T → tsum m e.1 A + tsum m e.1 A = A.length * m := by
    intro e he
    have u := and_tt (all_mem2 _ r.T h2.1 e he)
    exact bal_unit m e.1 A hb (Nat.le_of_ble_eq_true u.1) (Nat.eq_of_beq_eq_true u.2)
  have hl := lin m A r.T hT
  have hc : ∀ x, x ∈ A → PT m r.T x + Em s1 s2 r x = NT m r.T x + Ep s1 s2 r x := fun x hx =>
    Nat.eq_of_beq_eq_true (all_mem2 _ c h2.2 x (mem_split c A B hs x hx))
  have g := gs_congr _ _ A hc
  rw [gs_addf, gs_addf, hl] at g
  have g2 := add_left_cancel' _ _ _ g
  have eEm : gs (Em s1 s2 r) A = r.a1p * cnt s1 A + r.a2p * cnt s2 A := by
    show gs (fun x => r.a1p * ind s1 x + r.a2p * ind s2 x) A = _
    rw [gs_addf, gs_mul, gs_mul]; rfl
  have eEp : gs (Ep s1 s2 r) A = r.L * cnt r.ck A + (r.a1n * cnt s1 A + r.a2n * cnt s2 A) := by
    show gs (fun x => r.L * ind r.ck x + (r.a1n * ind s1 x + r.a2n * ind s2 x)) A = _
    rw [gs_addf, gs_addf, gs_mul, gs_mul, gs_mul]; rfl
  rw [eEm, eEp] at g2
  unfold allows; rw [g2]; exact beq_refl' _

theorem zero_or_one : ∀ a b : Nat, a + b = 1 → a = 0 ∨ a = 1
  | 0, _, _ => Or.inl rfl
  | 1, _, _ => Or.inr rfl
  | a + 2, b, h => by
    have h' : a + b + 2 = 1 := by rw [← h]; lib_nat
    exact Nat.noConfusion (Nat.succ.inj h')

theorem cnt01 (c A B : List Nat) (hs : (A, B) ∈ splits c) (x : Nat) (h1 : cnt x c = 1) : cnt x A = 0 ∨ cnt x A = 1 :=
  zero_or_one _ (cnt x B) ((FamIndec3.splits_gs (ind x) c A B hs).trans h1)

theorem any_mem {α : Type} (P : α → Bool) : ∀ l : List α, l.any P = true → ∃ r, r ∈ l ∧ P r = true
  | [], h => nomatch h
  | x :: l, h => by
    cases e : P x with
    | true => exact ⟨x, List.Mem.head _, e⟩
    | false =>
      rw [show (x :: l).any P = (P x || l.any P) from rfl, e] at h
      cases any_mem P l h with
      | intro r hr => exact ⟨r, List.Mem.tail _ hr.1, hr.2⟩

theorem mem_app {α : Type} (x : α) : ∀ l l' : List α, x ∈ l ++ l' → x ∈ l ∨ x ∈ l'
  | [], _, h => Or.inr h
  | y :: l, l', h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app x l l' h' with
      | inl a => exact Or.inl (List.Mem.tail _ a)
      | inr b => exact Or.inr b

theorem mem_map' {α β : Type} (f : α → β) (y : β) : ∀ l : List α, y ∈ l.map f → ∃ r, r ∈ l ∧ f r = y
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h' =>
      cases mem_map' f y l h' with
      | intro r hr => exact ⟨r, List.Mem.tail _ hr.1, hr.2⟩

def rows : List Row := [
  ⟨1, 57288, 0, 0, 57288, 0, [(1, 0, 9), (5, 0, 67), (13, 0, 23), (17, 0, 40), (19, 34, 0), (23, 0, 35), (25, 10, 0), (29, 0, 8), (31, 0, 1), (37, 15, 0), (41, 0, 54), (43, 6, 0), (47, 15, 0), (53, 0, 1), (59, 30, 0), (61, 0, 27), (65, 0, 3), (67, 40, 0), (71, 30, 0), (73, 0, 19), (79, 5, 0), (83, 32, 0), (85, 0, 48), (89, 0, 23), (95, 14, 0), (97, 0, 23), (101, 15, 0), (103, 0, 10), (107, 6, 0), (109, 0, 12), (113, 27, 0)]⟩,
  ⟨15, 57288, 57288, 0, 0, 0, [(1, 0, 4), (5, 15, 0), (13, 69, 0), (17, 58, 0), (19, 22, 0), (23, 0, 50), (25, 0, 30), (29, 0, 7), (31, 3, 0), (37, 0, 76), (41, 38, 0), (43, 0, 80), (47, 17, 0), (53, 0, 59), (59, 3, 0), (61, 50, 0), (65, 9, 0), (67, 4, 0), (71, 0, 90), (73, 26, 0), (79, 47, 0), (83, 0, 3), (85, 0, 42), (89, 100, 0), (95, 0, 73), (97, 7, 0), (101, 17, 0), (103, 61, 0), (107, 13, 0), (109, 0, 57), (113, 12, 0)]⟩,
  ⟨29, 57288, 0, 0, 57288, 0, [(1, 12, 0), (5, 0, 45), (13, 41, 0), (17, 0, 50), (19, 58, 0), (23, 0, 36), (25, 0, 3), (29, 0, 10), (31, 22, 0), (37, 11, 0), (41, 0, 83), (43, 0, 39), (47, 73, 0), (53, 0, 9), (59, 53, 0), (61, 0, 26), (65, 4, 0), (67, 50, 0), (71, 0, 9), (73, 15, 0), (79, 14, 0), (83, 40, 0), (85, 0, 60), (89, 41, 0), (95, 2, 0), (97, 0, 52), (101, 42, 0), (103, 3, 0), (107, 23, 0), (109, 0, 46), (113, 0, 36)]⟩,
  ⟨43, 57288, 0, 0, 57288, 0, [(1, 0, 46), (5, 2, 0), (13, 34, 0), (17, 16, 0), (19, 0, 26), (23, 14, 0), (25, 0, 35), (29, 0, 3), (31, 19, 0), (37, 25, 0), (41, 3, 0), (43, 0, 21), (47, 0, 6), (53, 50, 0), (59, 0, 12), (61, 48, 0), (65, 0, 5), (67, 46, 0), (71, 19, 0), (73, 0, 11), (79, 0, 33), (83, 0, 19), (85, 0, 18), (89, 0, 59), (95, 0, 49), (97, 0, 59), (101, 25, 0), (103, 66, 0), (107, 10, 0), (109, 11, 0), (113, 14, 0)]⟩,
  ⟨57, 57288, 57288, 0, 0, 0, [(1, 0, 49), (5, 52, 0), (13, 16, 0), (17, 44, 0), (19, 0, 56), (23, 23, 0), (25, 0, 42), (29, 15, 0), (31, 0, 2), (37, 0, 1), (41, 16, 0), (43, 12, 0), (47, 0, 32), (53, 0, 2), (59, 0, 33), (61, 39, 0), (65, 0, 6), (67, 18, 0), (71, 0, 2), (73, 0, 7), (79, 10, 0), (83, 0, 29), (85, 28, 0), (89, 0, 15), (95, 0, 3), (97, 16, 0), (101, 0, 32), (103, 11, 0), (107, 0, 19), (109, 7, 0), (113, 23, 0)]⟩,
  ⟨71, 57288, 0, 0, 57288, 0, [(1, 0, 13), (5, 0, 21), (13, 77, 0), (17, 18, 0), (19, 56, 0), (23, 0, 23), (25, 0, 51), (29, 0, 15), (31, 2, 0), (37, 0, 30), (41, 0, 47), (43, 0, 43), (47, 63, 0), (53, 0, 29), (59, 2, 0), (61, 23, 0), (65, 6, 0), (67, 44, 0), (71, 0, 29), (73, 38, 0), (79, 0, 10), (83, 29, 0), (85, 0, 90), (89, 46, 0), (95, 0, 59), (97, 0, 16), (101, 32, 0), (103, 82, 0), (107, 50, 0), (109, 0, 69), (113, 0, 23)]⟩,
  ⟨85, 57288, 0, 0, 57288, 0, [(1, 0, 57), (5, 0, 11), (13, 0, 63), (17, 0, 26), (19, 0, 12), (23, 47, 0), (25, 53, 0), (29, 1, 0), (31, 4, 0), (37, 64, 0), (41, 0, 1), (43, 69, 0), (47, 0, 29), (53, 35, 0), (59, 4, 0), (61, 15, 0), (65, 12, 0), (67, 26, 0), (71, 35, 0), (73, 0, 48), (79, 0, 20), (83, 0, 35), (85, 6, 0), (89, 0, 94), (95, 37, 0), (97, 0, 32), (101, 2, 0), (103, 0, 22), (107, 0, 24), (109, 17, 0), (113, 47, 0)]⟩,
  ⟨297, 57288, 114576, 0, 0, 57288, [(1, 0, 5), (5, 42, 0), (13, 94, 0), (17, 88, 0), (19, 0, 50), (23, 0, 47), (25, 0, 53), (29, 0, 32), (31, 27, 0), (37, 0, 64), (41, 63, 0), (43, 0, 69), (47, 0, 2), (53, 0, 66), (59, 0, 35), (61, 47, 0), (65, 19, 0), (67, 0, 26), (71, 0, 97), (73, 48, 0), (79, 51, 0), (83, 4, 0), (85, 0, 6), (89, 94, 0), (95, 0, 68), (97, 1, 0), (101, 29, 0), (103, 53, 0), (107, 0, 7), (109, 0, 48), (113, 15, 0)]⟩,
  ⟨113, 28644, 0, 0, 28644, 0, [(1, 1, 0), (5, 4, 0), (13, 37, 0), (17, 1, 0), (19, 10, 0), (23, 0, 3), (25, 0, 39), (29, 0, 6), (31, 7, 0), (37, 0, 12), (41, 0, 25), (43, 0, 42), (47, 19, 0), (53, 7, 0), (59, 7, 0), (61, 34, 0), (65, 21, 0), (67, 30, 0), (71, 0, 24), (73, 9, 0), (79, 0, 4), (83, 0, 7), (85, 0, 36), (89, 6, 0), (95, 0, 36), (97, 0, 25), (101, 19, 0), (103, 39, 0), (107, 20, 0), (109, 0, 9), (113, 0, 3)]⟩,
  ⟨127, 28644, 0, 0, 28644, 0, [(1, 0, 13), (5, 0, 21), (13, 0, 16), (17, 0, 13), (19, 0, 6), (23, 8, 0), (25, 11, 0), (29, 16, 0), (31, 2, 0), (37, 32, 0), (41, 0, 16), (43, 19, 0), (47, 1, 0), (53, 33, 0), (59, 2, 0), (61, 0, 8), (65, 6, 0), (67, 13, 0), (71, 33, 0), (73, 0, 24), (79, 0, 10), (83, 0, 2), (85, 3, 0), (89, 0, 47), (95, 3, 0), (97, 0, 16), (101, 1, 0), (103, 0, 11), (107, 0, 12), (109, 24, 0), (113, 8, 0)]⟩,
  ⟨141, 57288, 57288, 0, 0, 0, [(1, 10, 0), (5, 9, 0), (13, 29, 0), (17, 10, 0), (19, 0, 24), (23, 0, 30), (25, 13, 0), (29, 2, 0), (31, 8, 0), (37, 0, 27), (41, 29, 0), (43, 0, 17), (47, 0, 27), (53, 0, 23), (59, 0, 23), (61, 30, 0), (65, 24, 0), (67, 0, 10), (71, 0, 23), (73, 0, 3), (79, 22, 0), (83, 0, 8), (85, 12, 0), (89, 29, 0), (95, 12, 0), (97, 0, 2), (101, 4, 0), (103, 0, 13), (107, 0, 17), (109, 0, 28), (113, 32, 0)]⟩,
  ⟨155, 57288, 0, 0, 57288, 0, [(1, 45, 0), (5, 0, 68), (13, 22, 0), (17, 0, 48), (19, 78, 0), (23, 0, 73), (25, 0, 19), (29, 0, 22), (31, 5, 0), (37, 0, 44), (41, 0, 71), (43, 0, 61), (47, 80, 0), (53, 0, 26), (59, 67, 0), (61, 0, 51), (65, 15, 0), (67, 48, 0), (71, 5, 0), (73, 2, 0), (79, 37, 0), (83, 88, 0), (85, 0, 70), (89, 84, 0), (95, 0, 8), (97, 0, 9), (101, 49, 0), (103, 19, 0), (107, 63, 0), (109, 0, 64), (113, 0, 11)]⟩,
  ⟨169, 57288, 0, 0, 57288, 0, [(1, 0, 46), (5, 33, 0), (13, 3, 0), (17, 16, 0), (19, 0, 26), (23, 14, 0), (25, 0, 35), (29, 28, 0), (31, 0, 12), (37, 25, 0), (41, 3, 0), (43, 0, 21), (47, 0, 37), (53, 19, 0), (59, 19, 0), (61, 48, 0), (65, 26, 0), (67, 46, 0), (71, 19, 0), (73, 0, 11), (79, 0, 2), (83, 0, 50), (85, 0, 18), (89, 0, 59), (95, 0, 18), (97, 0, 28), (101, 0, 6), (103, 35, 0), (107, 0, 21), (109, 42, 0), (113, 14, 0)]⟩,
  ⟨183, 57288, 57288, 0, 0, 0, [(1, 1, 0), (5, 4, 0), (13, 68, 0), (17, 32, 0), (19, 10, 0), (23, 0, 65), (25, 0, 39), (29, 0, 6), (31, 7, 0), (37, 0, 12), (41, 0, 25), (43, 0, 73), (47, 50, 0), (53, 0, 24), (59, 7, 0), (61, 3, 0), (65, 21, 0), (67, 30, 0), (71, 0, 55), (73, 40, 0), (79, 27, 0), (83, 24, 0), (85, 0, 36), (89, 68, 0), (95, 0, 36), (97, 0, 25), (101, 19, 0), (103, 39, 0), (107, 0, 11), (109, 0, 40), (113, 0, 3)]⟩,
  ⟨197, 57288, 0, 0, 57288, 0, [(1, 6, 0), (5, 0, 7), (13, 67, 0), (17, 6, 0), (19, 0, 2), (23, 0, 18), (25, 0, 48), (29, 0, 5), (31, 11, 0), (37, 0, 10), (41, 0, 26), (43, 0, 66), (47, 21, 0), (53, 11, 0), (59, 11, 0), (61, 18, 0), (65, 33, 0), (67, 56, 0), (71, 0, 20), (73, 0, 8), (79, 7, 0), (83, 0, 11), (85, 0, 30), (89, 36, 0), (95, 0, 61), (97, 0, 57), (101, 21, 0), (103, 79, 0), (107, 27, 0), (109, 0, 23), (113, 0, 18)]⟩,
  ⟨211, 57288, 0, 0, 57288, 0, [(1, 0, 51), (5, 0, 18), (13, 4, 0), (17, 0, 20), (19, 0, 14), (23, 29, 0), (25, 0, 26), (29, 27, 0), (31, 0, 16), (37, 85, 0), (41, 0, 58), (43, 34, 0), (47, 0, 8), (53, 46, 0), (59, 15, 0), (61, 33, 0), (65, 14, 0), (67, 82, 0), (71, 46, 0), (73, 0, 25), (79, 0, 44), (83, 0, 15), (85, 0, 24), (89, 0, 89), (95, 7, 0), (97, 0, 58), (101, 0, 8), (103, 0, 5), (107, 3, 0), (109, 25, 0), (113, 29, 0)]⟩,
  ⟨225, 57288, 57288, 0, 0, 0, [(1, 0, 8), (5, 0, 1), (13, 45, 0), (17, 54, 0), (19, 0, 18), (23, 0, 38), (25, 0, 29), (29, 0, 14), (31, 6, 0), (37, 0, 59), (41, 45, 0), (43, 0, 5), (47, 3, 0), (53, 0, 25), (59, 0, 25), (61, 38, 0), (65, 18, 0), (67, 8, 0), (71, 0, 25), (73, 21, 0), (79, 32, 0), (83, 0, 6), (85, 0, 22), (89, 45, 0), (95, 0, 22), (97, 14, 0), (101, 0, 28), (103, 29, 0), (107, 0, 5), (109, 0, 52), (113, 24, 0)]⟩,
  ⟨239, 57288, 0, 0, 57288, 0, [(1, 0, 9), (5, 0, 5), (13, 0, 23), (17, 0, 40), (19, 34, 0), (23, 27, 0), (25, 10, 0), (29, 0, 8), (31, 0, 1), (37, 15, 0), (41, 0, 54), (43, 6, 0), (47, 15, 0), (53, 0, 1), (59, 30, 0), (61, 0, 27), (65, 0, 3), (67, 40, 0), (71, 30, 0), (73, 0, 19), (79, 5, 0), (83, 32, 0), (85, 14, 0), (89, 0, 23), (95, 14, 0), (97, 0, 23), (101, 15, 0), (103, 0, 10), (107, 6, 0), (109, 0, 12), (113, 0, 35)]⟩,
  ⟨253, 57288, 0, 57288, 114576, 0, [(1, 0, 8), (5, 0, 63), (13, 0, 79), (17, 0, 70), (19, 44, 0), (23, 24, 0), (25, 33, 0), (29, 48, 0), (31, 6, 0), (37, 65, 0), (41, 0, 79), (43, 57, 0), (47, 3, 0), (53, 37, 0), (59, 37, 0), (61, 0, 24), (65, 18, 0), (67, 70, 0), (71, 99, 0), (73, 0, 41), (79, 0, 30), (83, 0, 6), (85, 0, 22), (89, 0, 79), (95, 40, 0), (97, 0, 48), (101, 0, 28), (103, 0, 33), (107, 0, 5), (109, 10, 0), (113, 24, 0)]⟩,
  ⟨267, 57288, 57288, 0, 0, 0, [(1, 13, 0), (5, 21, 0), (13, 47, 0), (17, 44, 0), (19, 6, 0), (23, 0, 39), (25, 0, 42), (29, 0, 16), (31, 29, 0), (37, 0, 63), (41, 16, 0), (43, 0, 50), (47, 0, 1), (53, 0, 33), (59, 0, 2), (61, 39, 0), (65, 25, 0), (67, 18, 0), (71, 0, 64), (73, 0, 7), (79, 41, 0), (83, 2, 0), (85, 0, 34), (89, 47, 0), (95, 0, 34), (97, 0, 15), (101, 0, 1), (103, 42, 0), (107, 12, 0), (109, 0, 24), (113, 23, 0)]⟩,
  ⟨281, 57288, 0, 0, 57288, 0, [(1, 30, 0), (5, 0, 35), (13, 25, 0), (17, 0, 32), (19, 52, 0), (23, 0, 28), (25, 0, 23), (29, 6, 0), (31, 24, 0), (37, 0, 19), (41, 0, 37), (43, 0, 51), (47, 43, 0), (53, 0, 7), (59, 55, 0), (61, 0, 34), (65, 10, 0), (67, 32, 0), (71, 0, 7), (73, 0, 9), (79, 4, 0), (83, 38, 0), (85, 0, 26), (89, 25, 0), (95, 0, 26), (97, 0, 6), (101, 12, 0), (103, 23, 0), (107, 11, 0), (109, 0, 22), (113, 0, 28)]⟩,
  ⟨295, 57288, 0, 0, 57288, 0, [(1, 0, 35), (5, 0, 16), (13, 0, 86), (17, 0, 4), (19, 0, 40), (23, 43, 0), (25, 63, 0), (29, 24, 0), (31, 3, 0), (37, 48, 0), (41, 7, 0), (43, 75, 0), (47, 0, 76), (53, 34, 0), (59, 3, 0), (61, 19, 0), (65, 9, 0), (67, 4, 0), (71, 65, 0), (73, 0, 36), (79, 0, 15), (83, 0, 34), (85, 20, 0), (89, 0, 86), (95, 82, 0), (97, 7, 0), (101, 0, 45), (103, 0, 63), (107, 0, 49), (109, 36, 0), (113, 43, 0)]⟩,
  ⟨309, 57288, 57288, 0, 0, 0, [(1, 43, 0), (5, 0, 45), (13, 103, 0), (17, 12, 0), (19, 58, 0), (23, 0, 129), (25, 0, 65), (29, 0, 41), (31, 22, 0), (37, 0, 82), (41, 0, 21), (43, 0, 101), (47, 73, 0), (53, 0, 71), (59, 22, 0), (61, 5, 0), (65, 4, 0), (67, 50, 0), (71, 0, 71), (73, 46, 0), (79, 76, 0), (83, 71, 0), (85, 0, 60), (89, 134, 0), (95, 0, 91), (97, 10, 0), (101, 42, 0), (103, 96, 0), (107, 54, 0), (109, 0, 77), (113, 0, 5)]⟩,
  ⟨323, 57288, 0, 0, 57288, 0, [(1, 10, 0), (5, 9, 0), (13, 29, 0), (17, 10, 0), (19, 38, 0), (23, 0, 30), (25, 0, 49), (29, 2, 0), (31, 8, 0), (37, 0, 27), (41, 0, 33), (43, 0, 79), (47, 35, 0), (53, 0, 23), (59, 39, 0), (61, 30, 0), (65, 24, 0), (67, 52, 0), (71, 0, 23), (73, 0, 3), (79, 22, 0), (83, 0, 8), (85, 0, 50), (89, 29, 0), (95, 0, 50), (97, 0, 2), (101, 4, 0), (103, 49, 0), (107, 45, 0), (109, 0, 28), (113, 0, 30)]⟩,
  ⟨337, 28644, 0, 0, 28644, 0, [(1, 6, 0), (5, 0, 38), (13, 5, 0), (17, 0, 25), (19, 29, 0), (23, 0, 18), (25, 14, 0), (29, 0, 5), (31, 11, 0), (37, 21, 0), (41, 0, 26), (43, 0, 4), (47, 21, 0), (53, 11, 0), (59, 11, 0), (61, 0, 13), (65, 2, 0), (67, 25, 0), (71, 11, 0), (73, 0, 8), (79, 7, 0), (83, 20, 0), (85, 0, 30), (89, 5, 0), (95, 1, 0), (97, 0, 26), (101, 21, 0), (103, 0, 14), (107, 0, 4), (109, 0, 23), (113, 13, 0)]⟩,
  ⟨351, 57288, 57288, 0, 0, 0, [(1, 0, 10), (5, 22, 0), (13, 64, 0), (17, 52, 0), (19, 0, 38), (23, 0, 32), (25, 0, 13), (29, 0, 33), (31, 23, 0), (37, 0, 35), (41, 33, 0), (43, 0, 45), (47, 0, 4), (53, 0, 8), (59, 0, 8), (61, 32, 0), (65, 7, 0), (67, 10, 0), (71, 0, 39), (73, 3, 0), (79, 9, 0), (83, 0, 23), (85, 0, 12), (89, 33, 0), (95, 0, 43), (97, 0, 29), (101, 27, 0), (103, 44, 0), (107, 0, 14), (109, 0, 3), (113, 30, 0)]⟩,
  ⟨365, 57288, 0, 0, 57288, 0, [(1, 9, 0), (5, 5, 0), (13, 85, 0), (17, 0, 22), (19, 28, 0), (23, 0, 27), (25, 0, 72), (29, 8, 0), (31, 1, 0), (37, 0, 15), (41, 0, 70), (43, 0, 68), (47, 47, 0), (53, 1, 0), (59, 32, 0), (61, 27, 0), (65, 3, 0), (67, 84, 0), (71, 0, 30), (73, 19, 0), (79, 0, 5), (83, 30, 0), (85, 0, 76), (89, 23, 0), (95, 0, 76), (97, 0, 39), (101, 47, 0), (103, 72, 0), (107, 56, 0), (109, 0, 50), (113, 0, 27)]⟩,
  ⟨379, 28644, 0, 0, 28644, 0, [(1, 0, 28), (5, 0, 19), (13, 0, 13), (17, 3, 0), (19, 0, 1), (23, 22, 0), (25, 7, 0), (29, 13, 0), (31, 0, 10), (37, 26, 0), (41, 0, 13), (43, 29, 0), (47, 0, 5), (53, 21, 0), (59, 0, 10), (61, 9, 0), (65, 1, 0), (67, 28, 0), (71, 21, 0), (73, 0, 4), (79, 0, 12), (83, 0, 21), (85, 0, 15), (89, 0, 44), (95, 16, 0), (97, 0, 13), (101, 0, 5), (103, 0, 7), (107, 0, 2), (109, 4, 0), (113, 22, 0)]⟩,
  ⟨393, 57288, 57288, 0, 0, 0, [(1, 0, 22), (5, 36, 0), (13, 54, 0), (17, 40, 0), (19, 0, 34), (23, 4, 0), (25, 0, 41), (29, 0, 23), (31, 1, 0), (37, 0, 15), (41, 23, 0), (43, 0, 37), (47, 16, 0), (53, 0, 30), (59, 0, 30), (61, 58, 0), (65, 3, 0), (67, 22, 0), (71, 0, 61), (73, 19, 0), (79, 0, 5), (83, 0, 1), (85, 0, 14), (89, 23, 0), (95, 0, 45), (97, 0, 39), (101, 47, 0), (103, 72, 0), (107, 0, 6), (109, 0, 19), (113, 4, 0)]⟩,
  ⟨407, 57288, 0, 57288, 114576, 0, [(1, 27, 0), (5, 0, 78), (13, 0, 24), (17, 0, 66), (19, 84, 0), (23, 0, 19), (25, 1, 0), (29, 24, 0), (31, 3, 0), (37, 48, 0), (41, 0, 117), (43, 13, 0), (47, 48, 0), (53, 34, 0), (59, 65, 0), (61, 0, 43), (65, 9, 0), (67, 66, 0), (71, 65, 0), (73, 0, 36), (79, 0, 15), (83, 28, 0), (85, 0, 42), (89, 0, 24), (95, 20, 0), (97, 0, 55), (101, 17, 0), (103, 0, 1), (107, 13, 0), (109, 0, 26), (113, 0, 19)]⟩,
  ⟨421, 57288, 0, 0, 57288, 0, [(1, 6, 0), (5, 0, 7), (13, 67, 0), (17, 6, 0), (19, 0, 2), (23, 0, 18), (25, 0, 48), (29, 0, 5), (31, 11, 0), (37, 0, 10), (41, 0, 26), (43, 0, 66), (47, 21, 0), (53, 11, 0), (59, 11, 0), (61, 80, 0), (65, 33, 0), (67, 56, 0), (71, 0, 20), (73, 0, 8), (79, 7, 0), (83, 0, 11), (85, 0, 92), (89, 0, 26), (95, 0, 61), (97, 0, 57), (101, 21, 0), (103, 79, 0), (107, 27, 0), (109, 0, 23), (113, 44, 0)]⟩]

def S1 : Nat := 435
def S2 : Nat := 449

theorem rows_ok : rows.all (rowOK 462 S1 S2 F33) = true := rfl
theorem c_split : F33 = rows.map (fun r => r.ck) ++ [S1, S2] := rfl
theorem c_once : F33.all (fun x => Nat.beq (cnt x F33) 1) = true := rfl
theorem mixed10 : rows.any (fun r => !allows r 1 0 0 && !allows r 1 0 1) = true := rfl
theorem mixed01 : rows.any (fun r => !allows r 0 1 0 && !allows r 0 1 1) = true := rfl
theorem pure00 : rows.all (fun r => !allows r 0 0 1) = true := rfl
theorem pure11 : rows.all (fun r => !allows r 1 1 0) = true := rfl

theorem not_tt {b : Bool} (h : (!b) = true) (h' : b = true) : False := by
  rw [h'] at h; exact nomatch h

theorem mem_app_r {α : Type} (x : α) (l' : List α) (h : x ∈ l') : ∀ l : List α, x ∈ l ++ l'
  | [] => h
  | _ :: l => List.Mem.tail _ (mem_app_r x l' h l)

theorem mem_app_l {α : Type} (x : α) (l' : List α) : ∀ l : List α, x ∈ l → x ∈ l ++ l'
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l x l' l h')

theorem map_mem {α β : Type} (f : α → β) (r : α) : ∀ l : List α, r ∈ l → f r ∈ l.map f
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (map_mem f r l h')

theorem ne_nil {α : Type} : ∀ l : List α, l.isEmpty = false → ∃ x, x ∈ l
  | [], h => nomatch h
  | x :: _, _ => ⟨x, List.Mem.head _⟩

theorem memS1 : S1 ∈ F33 := by rw [c_split]; exact mem_app_r S1 [S1, S2] (List.Mem.head _) _
theorem memS2 : S2 ∈ F33 := by rw [c_split]; exact mem_app_r S2 [S1, S2] (List.Mem.tail _ (List.Mem.head _)) _
theorem mem_ck (r : Row) (hr : r ∈ rows) : r.ck ∈ F33 := by
  rw [c_split]; exact mem_app_l r.ck [S1, S2] _ (map_mem (fun r => r.ck) r rows hr)

theorem key (x : Nat) (hx : x ∈ F33) : (∃ r, r ∈ rows ∧ r.ck = x) ∨ x = S1 ∨ x = S2 := by
  rw [c_split] at hx
  cases mem_app x _ _ hx with
  | inl h => exact Or.inl (mem_map' _ x rows h)
  | inr h =>
    cases h with
    | head => exact Or.inr (Or.inl rfl)
    | tail _ h' =>
      cases h' with
      | head => exact Or.inr (Or.inr rfl)
      | tail _ h'' => exact nomatch h''

theorem no_split (A B : List Nat) (hs : (A, B) ∈ splits F33) (hA : bal 462 A = true)
    (hAne : A.isEmpty = false) (hBne : B.isEmpty = false) : False := by
  have R : ∀ r, r ∈ rows → allows r (cnt S1 A) (cnt S2 A) (cnt r.ck A) = true := fun r hr =>
    row_eq 462 S1 S2 F33 A B hs hA r (all_mem2 _ rows rows_ok r hr)
  have once : ∀ x, x ∈ F33 → cnt x F33 = 1 := fun x hx => Nat.eq_of_beq_eq_true (all_mem2 _ F33 c_once x hx)
  have c01 : ∀ x, x ∈ F33 → cnt x A = 0 ∨ cnt x A = 1 := fun x hx => cnt01 F33 A B hs x (once x hx)
  cases c01 S1 memS1 with
  | inl a1 =>
    cases c01 S2 memS2 with
    | inl a2 =>
      cases ne_nil A hAne with
      | intro x hxA =>
        have hxF := mem_split F33 A B hs x hxA
        have pos := cnt_pos x A hxA
        cases key x hxF with
        | inl hr =>
          cases hr with
          | intro r hr =>
            have q := R r hr.1
            rw [a1, a2, hr.2] at q
            have p00 := all_mem2 _ rows pure00 r hr.1
            cases c01 x hxF with
            | inl z => rw [z] at pos; exact Nat.lt_irrefl 0 pos
            | inr o => rw [o] at q; exact not_tt p00 q
        | inr h =>
          cases h with
          | inl e => rw [e, a1] at pos; exact Nat.lt_irrefl 0 pos
          | inr e => rw [e, a2] at pos; exact Nat.lt_irrefl 0 pos
    | inr b2 =>
      cases any_mem _ rows mixed01 with
      | intro r hr =>
        have q := R r hr.1
        rw [a1, b2] at q
        have hb := and_tt hr.2
        cases c01 r.ck (mem_ck r hr.1) with
        | inl z => rw [z] at q; exact not_tt hb.1 q
        | inr o => rw [o] at q; exact not_tt hb.2 q
  | inr b1 =>
    cases c01 S2 memS2 with
    | inl a2 =>
      cases any_mem _ rows mixed10 with
      | intro r hr =>
        have q := R r hr.1
        rw [b1, a2] at q
        have hb := and_tt hr.2
        cases c01 r.ck (mem_ck r hr.1) with
        | inl z => rw [z] at q; exact not_tt hb.1 q
        | inr o => rw [o] at q; exact not_tt hb.2 q
    | inr b2 =>
      cases ne_nil B hBne with
      | intro y hyB =>
        have hyF := mem_split_r F33 A B hs y hyB
        have posB := cnt_pos y B hyB
        have sum : cnt y A + cnt y B = 1 := (FamIndec3.splits_gs (ind y) F33 A B hs).trans (once y hyF)
        have hyA1 : cnt y A = 1 := by
          cases key y hyF with
          | inl hr =>
            cases hr with
            | intro r hr =>
              have q := R r hr.1
              rw [b1, b2, hr.2] at q
              cases c01 y hyF with
              | inl z => rw [z] at q; exact (not_tt (all_mem2 _ rows pure11 r hr.1) q).elim
              | inr o => exact o
          | inr h =>
            cases h with
            | inl e => rw [e]; exact b1
            | inr e => rw [e]; exact b2
        rw [hyA1] at sum
        have z : cnt y B = 0 := add_left_cancel' 1 _ 0 (sum.trans rfl : 1 + cnt y B = 1 + 0)
        rw [z] at posB
        exact Nat.lt_irrefl 0 posB

theorem lincert : indec 462 F33 = true := by
  cases hind : indec 462 F33 with
  | true => rfl
  | false =>
    exfalso
    cases all_false _ (splits F33) hind with
    | intro sp hsp =>
      have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal 462 sp.1 && bal 462 sp.2)) = false := hsp.2
      cases h1 : sp.1.isEmpty with
      | true => rw [h1] at hf; exact nomatch hf
      | false => cases h2 : sp.2.isEmpty with
        | true => rw [h1, h2] at hf; exact nomatch hf
        | false => cases hA : bal 462 sp.1 with
          | false => rw [h1, h2, hA] at hf; exact nomatch hf
          | true => exact no_split sp.1 sp.2 hsp.1 hA h1 h2

end LinCert33

#print axioms LinCert33.gs_lin
#print axioms LinCert33.lin
#print axioms LinCert33.row_eq
#print axioms LinCert33.rows_ok
#print axioms LinCert33.no_split
#print axioms LinCert33.lincert
