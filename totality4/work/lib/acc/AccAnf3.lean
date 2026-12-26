/-
  lib/acc/AccAnf3.lean — T46 shared library (round 1450): uniqueness of the multilinear normal form over F_3 for
  functions on 0/1 vectors. Z3 is the field with three elements (addition and multiplication by table). A
  coefficient function c on monomials (their supports) defines ev3 c x = sum of c S over all S <= x. If ev3 c
  vanishes on every vector of length n then c vanishes on every monomial of length n (anf3_zero); so two normal forms
  with the same values agree (anf3_unique). Base for the MOD_3 analogue of AccAnfGates (Razborov-Smolensky side).
    Z3, add3, neg3            the field F_3
    sum3, ev3, ev3_false, ev3_true
    anf3_zero, anf3_unique
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnf

namespace LibAccAnf3
open LibAccAnf

inductive Z3 where
  | z0 : Z3
  | z1 : Z3
  | z2 : Z3

def add3 : Z3 → Z3 → Z3
  | .z0, b => b
  | .z1, .z0 => .z1
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z0 => .z2
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

def neg3 : Z3 → Z3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

theorem add3_assoc (a b c : Z3) : add3 (add3 a b) c = add3 a (add3 b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add3_neg (a : Z3) : add3 a (neg3 a) = .z0 := by cases a <;> rfl

theorem add3_cancel (a b : Z3) (h : add3 a b = .z0) (ha : a = .z0) : b = .z0 := by
  rw [ha] at h; exact h

def vals3 (c : List Bool → Z3) : List (List Bool) → List Z3
  | [] => []
  | s :: l => c s :: vals3 c l

def sum3 : List Z3 → Z3
  | [] => .z0
  | a :: l => add3 a (sum3 l)

def ev3 (c : List Bool → Z3) (x : List Bool) : Z3 := sum3 (vals3 c (subs x))

theorem vals3_app (c : List Bool → Z3) : ∀ A B : List (List Bool), vals3 c (A ++ B) = vals3 c A ++ vals3 c B
  | [], _ => rfl
  | s :: A, B => by show c s :: vals3 c (A ++ B) = c s :: (vals3 c A ++ vals3 c B); rw [vals3_app c A B]

theorem sum3_app : ∀ A B : List Z3, sum3 (A ++ B) = add3 (sum3 A) (sum3 B)
  | [], B => rfl
  | a :: A, B => by
    show add3 a (sum3 (A ++ B)) = add3 (add3 a (sum3 A)) (sum3 B)
    rw [sum3_app A B, add3_assoc]

theorem vals3_map (c : List Bool → Z3) (h : Bool) : ∀ A : List (List Bool),
    vals3 c (mapF (List.cons h) A) = vals3 (fun S => c (h :: S)) A
  | [] => rfl
  | s :: A => by
    show c (h :: s) :: vals3 c (mapF (List.cons h) A) = c (h :: s) :: vals3 (fun S => c (h :: S)) A
    rw [vals3_map c h A]

theorem ev3_false (c : List Bool → Z3) (x : List Bool) : ev3 c (false :: x) = ev3 (fun S => c (false :: S)) x := by
  show sum3 (vals3 c (mapF (List.cons false) (subs x))) = sum3 (vals3 (fun S => c (false :: S)) (subs x))
  rw [vals3_map]

theorem ev3_true (c : List Bool → Z3) (x : List Bool) :
    ev3 c (true :: x) = add3 (ev3 (fun S => c (false :: S)) x) (ev3 (fun S => c (true :: S)) x) := by
  show sum3 (vals3 c (mapF (List.cons false) (subs x) ++ mapF (List.cons true) (subs x))) = _
  rw [vals3_app, sum3_app, vals3_map, vals3_map]
  rfl

/-- **uniqueness over F_3**: vanishing values force vanishing coefficients. -/
theorem anf3_zero : ∀ (n : Nat) (c : List Bool → Z3), (∀ x : List Bool, x.length = n → ev3 c x = .z0) →
    ∀ S : List Bool, S.length = n → c S = .z0
  | 0, c, h, S, hS => by
    match S, hS with
    | [], _ =>
      have e : add3 (c []) .z0 = .z0 := h [] rfl
      revert e
      cases c [] <;> intro e
      · rfl
      · exact Z3.noConfusion e
      · exact Z3.noConfusion e
  | n + 1, c, h, S, hS => by
    have h0 : ∀ x : List Bool, x.length = n → ev3 (fun S => c (false :: S)) x = .z0 := fun x hx => by
      rw [← ev3_false]; exact h (false :: x) (by show x.length + 1 = n + 1; rw [hx])
    have h1 : ∀ x : List Bool, x.length = n → ev3 (fun S => c (true :: S)) x = .z0 := fun x hx => by
      have e := h (true :: x) (by show x.length + 1 = n + 1; rw [hx])
      rw [ev3_true] at e
      exact add3_cancel _ _ e (h0 x hx)
    match S, hS with
    | false :: S', hS' => exact anf3_zero n (fun S => c (false :: S)) h0 S' (Nat.succ.inj hS')
    | true :: S', hS' => exact anf3_zero n (fun S => c (true :: S)) h1 S' (Nat.succ.inj hS')

theorem vals3_sub (c d : List Bool → Z3) : ∀ A : List (List Bool),
    sum3 (vals3 (fun S => add3 (c S) (neg3 (d S))) A) = add3 (sum3 (vals3 c A)) (neg3 (sum3 (vals3 d A)))
  | [] => rfl
  | s :: A => by
    show add3 (add3 (c s) (neg3 (d s))) (sum3 (vals3 (fun S => add3 (c S) (neg3 (d S))) A)) =
      add3 (add3 (c s) (sum3 (vals3 c A))) (neg3 (add3 (d s) (sum3 (vals3 d A))))
    rw [vals3_sub c d A]
    cases c s <;> cases d s <;> cases sum3 (vals3 c A) <;> cases sum3 (vals3 d A) <;> rfl

theorem sub_zero_eq (a b : Z3) (h : add3 a (neg3 b) = .z0) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Z3.noConfusion h

/-- **two F_3 normal forms with the same values agree on length-n monomials.** -/
theorem anf3_unique (n : Nat) (c d : List Bool → Z3) (h : ∀ x : List Bool, x.length = n → ev3 c x = ev3 d x)
    (S : List Bool) (hS : S.length = n) : c S = d S := by
  have z := anf3_zero n (fun S => add3 (c S) (neg3 (d S))) (fun x hx => by
    show sum3 (vals3 (fun S => add3 (c S) (neg3 (d S))) (subs x)) = .z0
    rw [vals3_sub]
    show add3 (ev3 c x) (neg3 (ev3 d x)) = .z0
    rw [h x hx]; exact add3_neg _) S hS
  exact sub_zero_eq _ _ z

end LibAccAnf3

#print axioms LibAccAnf3.add3_assoc
#print axioms LibAccAnf3.add3_neg
#print axioms LibAccAnf3.add3_cancel
#print axioms LibAccAnf3.vals3_app
#print axioms LibAccAnf3.sum3_app
#print axioms LibAccAnf3.vals3_map
#print axioms LibAccAnf3.ev3_false
#print axioms LibAccAnf3.ev3_true
#print axioms LibAccAnf3.anf3_zero
#print axioms LibAccAnf3.vals3_sub
#print axioms LibAccAnf3.sub_zero_eq
#print axioms LibAccAnf3.anf3_unique
