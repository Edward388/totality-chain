/-
  lib/acc/AccKhrap.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 181 (wall W35, attack W35b):
  Khrapchenko's bound for De Morgan formulas, in abstract integer form. Inputs are points of any type V with values
  val v : Nat → Bool and an edge relation e. If every point of A is accepted by F and every point of B rejected, and
  each point has at most one e-neighbour on the other side differing from it at any given variable (HA, HB), then the
  number of edges E(A,B) satisfies E(A,B)^2 ≤ L(F)·|A|·|B| (khrap). The step is Cauchy-Schwarz in integers (cs, via
  amgm), the leaf case counts both ways (swap).
    b2n, cnt, sz, sm, fl, flF, allL, EE, HA, HB, cnt_split, sm_split, sm_add, sm_congr, sm_le, cnt_congr, cnt_le,
    cnt_sm, swap, allL_fl, allL_flF, cnt_fl_le, cnt_flF_le, allL_mono, lit_diff, and_t, allT, sz_sm, ha_fl, hb_fl, sq_lt, sq_sum, amgm, cs, leaf, khrap
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubbotDepth

namespace LibAccKhrap
open LibAccSubbot LibAccSubbotDepth

def b2n : Bool → Nat
  | true => 1
  | false => 0

section
variable {V : Type}

def cnt (p : V → Bool) : List V → Nat
  | [] => 0
  | y :: B => b2n (p y) + cnt p B

def sz (B : List V) : Nat := cnt (fun _ => true) B

def sm (h : V → Nat) : List V → Nat
  | [] => 0
  | x :: A => h x + sm h A

def fl (q : V → Bool) : List V → List V
  | [] => []
  | y :: B => match q y with
    | true => y :: fl q B
    | false => fl q B

def flF (q : V → Bool) : List V → List V
  | [] => []
  | y :: B => match q y with
    | true => flF q B
    | false => y :: flF q B

def allL (P : V → Prop) : List V → Prop
  | [] => True
  | y :: B => P y ∧ allL P B

theorem fl_t (q : V → Bool) (y : V) (B : List V) (h : q y = true) : fl q (y :: B) = y :: fl q B := by
  show (match q y with | true => y :: fl q B | false => fl q B) = _
  rw [h]

theorem fl_f (q : V → Bool) (y : V) (B : List V) (h : q y = false) : fl q (y :: B) = fl q B := by
  show (match q y with | true => y :: fl q B | false => fl q B) = _
  rw [h]

theorem flF_t (q : V → Bool) (y : V) (B : List V) (h : q y = true) : flF q (y :: B) = flF q B := by
  show (match q y with | true => flF q B | false => y :: flF q B) = _
  rw [h]

theorem flF_f (q : V → Bool) (y : V) (B : List V) (h : q y = false) : flF q (y :: B) = y :: flF q B := by
  show (match q y with | true => flF q B | false => y :: flF q B) = _
  rw [h]

theorem cnt_split (p q : V → Bool) : ∀ B : List V, cnt p B = cnt p (fl q B) + cnt p (flF q B)
  | [] => rfl
  | y :: B => by
    have ih := cnt_split p q B
    match hq : q y with
    | true =>
      rw [fl_t q y B hq, flF_t q y B hq]
      show b2n (p y) + cnt p B = b2n (p y) + cnt p (fl q B) + cnt p (flF q B)
      rw [ih, Nat.add_assoc]
    | false =>
      rw [fl_f q y B hq, flF_f q y B hq]
      show b2n (p y) + cnt p B = cnt p (fl q B) + (b2n (p y) + cnt p (flF q B))
      rw [ih]
      generalize b2n (p y) = a
      generalize cnt p (fl q B) = c
      generalize cnt p (flF q B) = d
      lib_nat

theorem sm_split (h : V → Nat) (q : V → Bool) : ∀ A : List V, sm h A = sm h (fl q A) + sm h (flF q A)
  | [] => rfl
  | x :: A => by
    have ih := sm_split h q A
    match hq : q x with
    | true =>
      rw [fl_t q x A hq, flF_t q x A hq]
      show h x + sm h A = h x + sm h (fl q A) + sm h (flF q A)
      rw [ih, Nat.add_assoc]
    | false =>
      rw [fl_f q x A hq, flF_f q x A hq]
      show h x + sm h A = sm h (fl q A) + (h x + sm h (flF q A))
      rw [ih]
      generalize h x = a
      generalize sm h (fl q A) = c
      generalize sm h (flF q A) = d
      lib_nat

theorem sm_add (f g : V → Nat) : ∀ A : List V, sm (fun x => f x + g x) A = sm f A + sm g A
  | [] => rfl
  | x :: A => by
    show f x + g x + sm (fun x => f x + g x) A = f x + sm f A + (g x + sm g A)
    rw [sm_add f g A]
    generalize f x = a
    generalize g x = b
    generalize sm f A = c
    generalize sm g A = d
    lib_nat

theorem sm_congr (P : V → Prop) (f g : V → Nat) (hfg : ∀ x, P x → f x = g x) : ∀ A : List V, allL P A → sm f A = sm g A
  | [] => fun _ => rfl
  | x :: A => fun h => by
    show f x + sm f A = g x + sm g A
    rw [hfg x h.1, sm_congr P f g hfg A h.2]

theorem sm_le (P : V → Prop) (f g : V → Nat) (hfg : ∀ x, P x → f x ≤ g x) : ∀ A : List V, allL P A → sm f A ≤ sm g A
  | [] => fun _ => Nat.le_refl 0
  | x :: A => fun h => Nat.add_le_add (hfg x h.1) (sm_le P f g hfg A h.2)

theorem cnt_congr (P : V → Prop) (p q : V → Bool) (hpq : ∀ y, P y → p y = q y) : ∀ B : List V, allL P B → cnt p B = cnt q B
  | [] => fun _ => rfl
  | y :: B => fun h => by
    show b2n (p y) + cnt p B = b2n (q y) + cnt q B
    rw [hpq y h.1, cnt_congr P p q hpq B h.2]

theorem cnt_le (P : V → Prop) (p q : V → Bool) (hpq : ∀ y, P y → b2n (p y) ≤ b2n (q y)) : ∀ B : List V, allL P B → cnt p B ≤ cnt q B
  | [] => fun _ => Nat.le_refl 0
  | y :: B => fun h => Nat.add_le_add (hpq y h.1) (cnt_le P p q hpq B h.2)

theorem cnt_sm (p : V → Bool) : ∀ B : List V, cnt p B = sm (fun y => b2n (p y)) B
  | [] => rfl
  | y :: B => by
    show b2n (p y) + cnt p B = b2n (p y) + sm (fun y => b2n (p y)) B
    rw [cnt_sm p B]

theorem swap (e : V → V → Bool) (B : List V) : ∀ A : List V,
    sm (fun x => cnt (e x) B) A = sm (fun y => cnt (fun x => e x y) A) B
  | [] => by
    show 0 = sm (fun y => cnt (fun x => e x y) []) B
    rw [sm_congr (fun _ => True) (fun y => cnt (fun x => e x y) []) (fun _ => 0) (fun _ _ => rfl) B (allT B)]
    exact (sm_zero B).symm
  | x :: A => by
    show cnt (e x) B + sm (fun x => cnt (e x) B) A = sm (fun y => b2n (e x y) + cnt (fun x => e x y) A) B
    rw [swap e B A, sm_add, cnt_sm]
where
  allT : ∀ B : List V, allL (fun _ => True) B
    | [] => trivial
    | _ :: B => ⟨trivial, allT B⟩
  sm_zero : ∀ B : List V, sm (fun _ => 0) B = 0
    | [] => rfl
    | _ :: B => by
      show 0 + sm (fun _ => 0) B = 0
      rw [sm_zero B]

theorem allL_fl (P : V → Prop) (q : V → Bool) : ∀ B : List V, allL P B → allL (fun y => P y ∧ q y = true) (fl q B)
  | [] => fun _ => trivial
  | y :: B => fun h => by
    match hq : q y with
    | true =>
      rw [fl_t q y B hq]
      exact ⟨⟨h.1, hq⟩, allL_fl P q B h.2⟩
    | false =>
      rw [fl_f q y B hq]
      exact allL_fl P q B h.2

theorem allL_flF (P : V → Prop) (q : V → Bool) : ∀ B : List V, allL P B → allL (fun y => P y ∧ q y = false) (flF q B)
  | [] => fun _ => trivial
  | y :: B => fun h => by
    match hq : q y with
    | true =>
      rw [flF_t q y B hq]
      exact allL_flF P q B h.2
    | false =>
      rw [flF_f q y B hq]
      exact ⟨⟨h.1, hq⟩, allL_flF P q B h.2⟩

theorem cnt_fl_le (p q : V → Bool) (B : List V) : cnt p (fl q B) ≤ cnt p B :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (cnt_split p q B).symm)

theorem cnt_flF_le (p q : V → Bool) (B : List V) : cnt p (flF q B) ≤ cnt p B :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (cnt_split p q B).symm)

theorem allL_mono (P Q : V → Prop) (h : ∀ y, P y → Q y) : ∀ B : List V, allL P B → allL Q B
  | [] => fun _ => trivial
  | y :: B => fun hb => ⟨h y hb.1, allL_mono P Q h B hb.2⟩

end

theorem lit_diff (u w : Nat → Bool) (j : Nat) : ∀ b : Bool, ev u (.lit j b) = true → ev w (.lit j b) = false → bne (u j) (w j) = true
  | true, h1, h2 => by
    have a : u j = true := h1
    have c : w j = false := h2
    rw [a, c]
    rfl
  | false, h1, h2 => by
    have a : (!u j) = true := h1
    have c : (!w j) = false := h2
    revert a c
    match u j, w j with
    | true, true => exact fun a _ => Bool.noConfusion a
    | true, false => exact fun a _ => Bool.noConfusion a
    | false, true => exact fun _ _ => rfl
    | false, false => exact fun _ c => Bool.noConfusion c

theorem sq_lt (a b : Nat) (h : a < b) : a * a < b * b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_lt_of_le h (Nat.le_refl b) (Nat.lt_of_le_of_lt (Nat.zero_le a) h))

theorem sq_sum (u v : Nat) : 4 * (u * v) ≤ (u + v) * (u + v) :=
  match Nat.lt_or_ge u v with
  | Or.inl h => match Nat.le.dest (Nat.le_of_lt h) with
    | ⟨t, ht⟩ => by
      rw [← ht]
      exact Nat.le_trans (Nat.le_add_right _ (t * t)) (Nat.le_of_eq (by lib_nat))
  | Or.inr h => match Nat.le.dest h with
    | ⟨t, ht⟩ => by
      rw [← ht]
      exact Nat.le_trans (Nat.le_add_right _ (t * t)) (Nat.le_of_eq (by lib_nat))

theorem amgm (u v w : Nat) (h : w * w ≤ u * v) : 2 * w ≤ u + v :=
  match Nat.lt_or_ge (u + v) (2 * w) with
  | Or.inr hge => hge
  | Or.inl hlt => absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans
      (Nat.mul_le_mul_left 4 h) (sq_sum u v))) (sq_lt _ _ hlt)) (Nat.lt_irrefl _)

/-- Cauchy-Schwarz step. -/
theorem cs (L1 L2 s p q E1 E2 : Nat) (h1 : E1 * E1 ≤ L1 * (s * p)) (h2 : E2 * E2 ≤ L2 * (s * q)) :
    (E1 + E2) * (E1 + E2) ≤ (L1 + L2) * (s * (p + q)) := by
  have hm : (E1 * E2) * (E1 * E2) ≤ (L1 * s * q) * (L2 * s * p) := by
    have := Nat.mul_le_mul h1 h2
    refine Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans this (Nat.le_of_eq (by lib_nat)))
  have ha := amgm _ _ _ hm
  have e1 : (E1 + E2) * (E1 + E2) = E1 * E1 + E2 * E2 + 2 * (E1 * E2) := by lib_nat
  have e2 : (L1 + L2) * (s * (p + q)) = L1 * (s * p) + L2 * (s * q) + (L1 * s * q + L2 * s * p) := by lib_nat
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) ha

section
variable {V : Type} (val : V → Nat → Bool) (e : V → V → Bool)

def EE (A B : List V) : Nat := sm (fun x => cnt (e x) B) A

def HA (A : List V) : Prop := ∀ y j, cnt (fun x => e x y && bne (val x j) (val y j)) A ≤ 1

def HB (B : List V) : Prop := ∀ x j, cnt (fun y => e x y && bne (val x j) (val y j)) B ≤ 1

theorem and_t (b : Bool) : (b && true) = b := by
  cases b
  · rfl
  · rfl

theorem allT {V : Type} : ∀ B : List V, allL (fun _ => True) B
  | [] => trivial
  | _ :: B => ⟨trivial, allT B⟩

theorem sz_sm {V : Type} (A : List V) : sz A = sm (fun _ => 1) A := cnt_sm (fun _ => true) A

theorem leaf (j : Nat) (b : Bool) (A B : List V) (hA : allL (fun x => ev (val x) (.lit j b) = true) A)
    (hB : allL (fun y => ev (val y) (.lit j b) = false) B) (ha : HA val e A) (hb : HB val e B) :
    EE e A B * EE e A B ≤ 1 * (sz A * sz B) := by
  have h1 : EE e A B ≤ sz A := by
    show sm (fun x => cnt (e x) B) A ≤ sz A
    rw [sz_sm]
    refine sm_le _ _ _ (fun x hx => ?_) A hA
    have hc : cnt (e x) B = cnt (fun y => e x y && bne (val x j) (val y j)) B :=
      cnt_congr _ _ _ (fun y hy => by
        show e x y = (e x y && bne (val x j) (val y j))
        rw [lit_diff (val x) (val y) j b hx hy, and_t]) B hB
    rw [hc]
    exact hb x j
  have h2 : EE e A B ≤ sz B := by
    show sm (fun x => cnt (e x) B) A ≤ sz B
    rw [swap, sz_sm]
    refine sm_le _ _ _ (fun y hy => ?_) B hB
    have hc : cnt (fun x => e x y) A = cnt (fun x => e x y && bne (val x j) (val y j)) A :=
      cnt_congr _ _ _ (fun x hx => by
        show e x y = (e x y && bne (val x j) (val y j))
        rw [lit_diff (val x) (val y) j b hx hy, and_t]) A hA
    rw [hc]
    exact ha y j
  rw [Nat.one_mul]
  exact Nat.mul_le_mul h1 h2

theorem ha_fl (q : V → Bool) (A : List V) (h : HA val e A) : HA val e (fl q A) :=
  fun y j => Nat.le_trans (cnt_fl_le _ q A) (h y j)

theorem ha_flF (q : V → Bool) (A : List V) (h : HA val e A) : HA val e (flF q A) :=
  fun y j => Nat.le_trans (cnt_flF_le _ q A) (h y j)

theorem hb_fl (q : V → Bool) (B : List V) (h : HB val e B) : HB val e (fl q B) :=
  fun x j => Nat.le_trans (cnt_fl_le _ q B) (h x j)

theorem hb_flF (q : V → Bool) (B : List V) (h : HB val e B) : HB val e (flF q B) :=
  fun x j => Nat.le_trans (cnt_flF_le _ q B) (h x j)

/-- **Khrapchenko's bound.** -/
theorem khrap : ∀ (F : BF) (A B : List V), allL (fun x => ev (val x) F = true) A → allL (fun y => ev (val y) F = false) B →
    HA val e A → HB val e B → EE e A B * EE e A B ≤ lv F * (sz A * sz B)
  | .lit j b, A, B, hA, hB, ha, hb => leaf val e j b A B hA hB ha hb
  | .and f g, A, B, hA, hB, ha, hb => by
    let q : V → Bool := fun y => ev (val y) f
    have hAf : allL (fun x => ev (val x) f = true) A :=
      allL_mono _ _ (fun x h => and_l (ev (val x) f) (ev (val x) g) h) A hA
    have hAg : allL (fun x => ev (val x) g = true) A :=
      allL_mono _ _ (fun x h => and_r (ev (val x) f) (ev (val x) g) h) A hA
    have hBf : allL (fun y => ev (val y) f = false) (flF q B) :=
      allL_mono _ _ (fun y h => h.2) _ (allL_flF _ q B hB)
    have hBg : allL (fun y => ev (val y) g = false) (fl q B) :=
      allL_mono _ _ (fun y h => by
        have h1 : (ev (val y) f && ev (val y) g) = false := h.1
        have h2 : ev (val y) f = true := h.2
        rw [h2] at h1
        exact h1) _ (allL_fl _ q B hB)
    have IHf := khrap f A (flF q B) hAf hBf ha (hb_flF val e q B hb)
    have IHg := khrap g A (fl q B) hAg hBg ha (hb_fl val e q B hb)
    have hE : EE e A B = EE e A (flF q B) + EE e A (fl q B) := by
      show sm (fun x => cnt (e x) B) A = sm (fun x => cnt (e x) (flF q B)) A + sm (fun x => cnt (e x) (fl q B)) A
      rw [← sm_add]
      refine sm_congr (fun _ => True) _ _ (fun x _ => ?_) A (allT A)
      show cnt (e x) B = cnt (e x) (flF q B) + cnt (e x) (fl q B)
      rw [cnt_split (e x) q B, Nat.add_comm]
    have hS : sz B = sz (flF q B) + sz (fl q B) := by
      show cnt (fun _ => true) B = _
      rw [cnt_split (fun _ => true) q B, Nat.add_comm]
      rfl
    show EE e A B * EE e A B ≤ (lv f + lv g) * (sz A * sz B)
    rw [hE, hS]
    exact cs _ _ _ _ _ _ _ IHf IHg
  | .or f g, A, B, hA, hB, ha, hb => by
    let q : V → Bool := fun y => ev (val y) f
    have hBf : allL (fun y => ev (val y) f = false) B :=
      allL_mono _ _ (fun y h => or_l (ev (val y) f) (ev (val y) g) h) B hB
    have hBg : allL (fun y => ev (val y) g = false) B :=
      allL_mono _ _ (fun y h => or_r (ev (val y) f) (ev (val y) g) h) B hB
    have hAf : allL (fun x => ev (val x) f = true) (fl q A) :=
      allL_mono _ _ (fun x h => h.2) _ (allL_fl _ q A hA)
    have hAg : allL (fun x => ev (val x) g = true) (flF q A) :=
      allL_mono _ _ (fun x h => by
        have h1 : (ev (val x) f || ev (val x) g) = true := h.1
        have h2 : ev (val x) f = false := h.2
        rw [h2] at h1
        exact h1) _ (allL_flF _ q A hA)
    have IHf := khrap f (fl q A) B hAf hBf (ha_fl val e q A ha) hb
    have IHg := khrap g (flF q A) B hAg hBg (ha_flF val e q A ha) hb
    have hE : EE e A B = EE e (fl q A) B + EE e (flF q A) B := sm_split _ q A
    have hS : sz A = sz (fl q A) + sz (flF q A) := cnt_split (fun _ => true) q A
    rw [Nat.mul_comm (sz (fl q A))] at IHf
    rw [Nat.mul_comm (sz (flF q A))] at IHg
    show EE e A B * EE e A B ≤ (lv f + lv g) * (sz A * sz B)
    rw [hE, hS, Nat.mul_comm _ (sz B)]
    exact cs _ _ _ _ _ _ _ IHf IHg

end

end LibAccKhrap

#print axioms LibAccKhrap.fl_t
#print axioms LibAccKhrap.fl_f
#print axioms LibAccKhrap.flF_t
#print axioms LibAccKhrap.flF_f
#print axioms LibAccKhrap.cnt_split
#print axioms LibAccKhrap.sm_split
#print axioms LibAccKhrap.sm_add
#print axioms LibAccKhrap.sm_congr
#print axioms LibAccKhrap.sm_le
#print axioms LibAccKhrap.cnt_congr
#print axioms LibAccKhrap.cnt_le
#print axioms LibAccKhrap.cnt_sm
#print axioms LibAccKhrap.swap
#print axioms LibAccKhrap.allL_fl
#print axioms LibAccKhrap.allL_flF
#print axioms LibAccKhrap.cnt_fl_le
#print axioms LibAccKhrap.cnt_flF_le
#print axioms LibAccKhrap.allL_mono
#print axioms LibAccKhrap.lit_diff
#print axioms LibAccKhrap.sq_lt
#print axioms LibAccKhrap.sq_sum
#print axioms LibAccKhrap.amgm
#print axioms LibAccKhrap.cs
#print axioms LibAccKhrap.and_t
#print axioms LibAccKhrap.allT
#print axioms LibAccKhrap.sz_sm
#print axioms LibAccKhrap.leaf
#print axioms LibAccKhrap.ha_fl
#print axioms LibAccKhrap.ha_flF
#print axioms LibAccKhrap.hb_fl
#print axioms LibAccKhrap.hb_flF
#print axioms LibAccKhrap.khrap
