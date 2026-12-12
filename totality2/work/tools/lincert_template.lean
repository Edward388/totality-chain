/-
  hodge/LinCert@P@.lean — T41 cycle 1868 (goals G861, G769): F_@P@ (m = @M@, the composite member of the 1 + 14k family)
  is indecomposable, by a linear certificate over all units instead of subgroup averages.
  A balanced part A satisfies 2·T_t(A) = |A|·m for every unit t. With integer weights λ_t = lp − ln on 31 units the
  combination Σ λ_t (2⟨t·x⟩ − m) equals L·[x = c_k] − α₁[x = s₁] − α₂[x = s₂] on every element x of c (checked by
  rfl as PT x + Em x = NT x + Ep x), so the counts n_x of A satisfy L·n_k + α₁⁻n₁ + α₂⁻n₂ = α₁⁺n₁ + α₂⁺n₂
  (row_eq). The kernel of the unit matrix is span(1, v) (rank 31 of 33): the counts of the two free elements s₁, s₂
  decide all others, the two mixed cases are impossible and the two pure ones give A = ∅ or B = ∅.
    lin          gs PT A = gs NT A for balanced A
    row_eq       the count relation of each certificate row
    lincert      indec @M@ F@P@ = true
  The weights were found by exact Gaussian elimination (tools/g861_cert.py, computation only).
  Lean 4 core plus hodge/AvgIndec.
-/
import hodge.AvgIndec

namespace LinCert@P@
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamBal FamIndec3 Q4Conv QFamPrime AvgIndec

def F@P@ : List Nat := [@C@]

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
@ROWS@]

def S1 : Nat := @S1@
def S2 : Nat := @S2@

theorem rows_ok : rows.all (rowOK @M@ S1 S2 F@P@) = true := rfl
theorem c_split : F@P@ = rows.map (fun r => r.ck) ++ [S1, S2] := rfl
theorem c_once : F@P@.all (fun x => Nat.beq (cnt x F@P@) 1) = true := rfl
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

theorem memS1 : S1 ∈ F@P@ := by rw [c_split]; exact mem_app_r S1 [S1, S2] (List.Mem.head _) _
theorem memS2 : S2 ∈ F@P@ := by rw [c_split]; exact mem_app_r S2 [S1, S2] (List.Mem.tail _ (List.Mem.head _)) _
theorem mem_ck (r : Row) (hr : r ∈ rows) : r.ck ∈ F@P@ := by
  rw [c_split]; exact mem_app_l r.ck [S1, S2] _ (map_mem (fun r => r.ck) r rows hr)

theorem key (x : Nat) (hx : x ∈ F@P@) : (∃ r, r ∈ rows ∧ r.ck = x) ∨ x = S1 ∨ x = S2 := by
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

theorem no_split (A B : List Nat) (hs : (A, B) ∈ splits F@P@) (hA : bal @M@ A = true)
    (hAne : A.isEmpty = false) (hBne : B.isEmpty = false) : False := by
  have R : ∀ r, r ∈ rows → allows r (cnt S1 A) (cnt S2 A) (cnt r.ck A) = true := fun r hr =>
    row_eq @M@ S1 S2 F@P@ A B hs hA r (all_mem2 _ rows rows_ok r hr)
  have once : ∀ x, x ∈ F@P@ → cnt x F@P@ = 1 := fun x hx => Nat.eq_of_beq_eq_true (all_mem2 _ F@P@ c_once x hx)
  have c01 : ∀ x, x ∈ F@P@ → cnt x A = 0 ∨ cnt x A = 1 := fun x hx => cnt01 F@P@ A B hs x (once x hx)
  cases c01 S1 memS1 with
  | inl a1 =>
    cases c01 S2 memS2 with
    | inl a2 =>
      cases ne_nil A hAne with
      | intro x hxA =>
        have hxF := mem_split F@P@ A B hs x hxA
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
        have hyF := mem_split_r F@P@ A B hs y hyB
        have posB := cnt_pos y B hyB
        have sum : cnt y A + cnt y B = 1 := (FamIndec3.splits_gs (ind y) F@P@ A B hs).trans (once y hyF)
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

theorem lincert : indec @M@ F@P@ = true := by
  cases hind : indec @M@ F@P@ with
  | true => rfl
  | false =>
    exfalso
    cases all_false _ (splits F@P@) hind with
    | intro sp hsp =>
      have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal @M@ sp.1 && bal @M@ sp.2)) = false := hsp.2
      cases h1 : sp.1.isEmpty with
      | true => rw [h1] at hf; exact nomatch hf
      | false => cases h2 : sp.2.isEmpty with
        | true => rw [h1, h2] at hf; exact nomatch hf
        | false => cases hA : bal @M@ sp.1 with
          | false => rw [h1, h2, hA] at hf; exact nomatch hf
          | true => exact no_split sp.1 sp.2 hsp.1 hA h1 h2

end LinCert@P@

#print axioms LinCert@P@.gs_lin
#print axioms LinCert@P@.lin
#print axioms LinCert@P@.row_eq
#print axioms LinCert@P@.rows_ok
#print axioms LinCert@P@.no_split
#print axioms LinCert@P@.lincert
