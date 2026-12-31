/-
  lib/acc/AccAnf.lean — T46 shared library (round 1443): uniqueness of the algebraic normal form over F_2.
  A coefficient function c on 0/1 vectors (monomials = their supports) defines ev c x = XOR of c S over all S <= x.
  If ev c vanishes on every vector of length n then c vanishes on every vector of length n; so two coefficient
  functions with the same values are equal (anf_unique). Used for leaf counts of MOD_2 of AND formulas (KH-b, m = 2).
    subs, ev                  the sub-vectors of x and the F_2 evaluation
    xorL_app, ev_false, ev_true   splitting on the first coordinate
    anf_zero, anf_unique      uniqueness
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibAccAnf

def xb : Bool → Bool → Bool
  | true, b => !b
  | false, b => b

def xorL : List Bool → Bool
  | [] => false
  | b :: l => xb b (xorL l)

def mapF (f : List Bool → List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | s :: l => f s :: mapF f l

/-- all 0/1 vectors S <= x (same length). -/
def subs : List Bool → List (List Bool)
  | [] => [[]]
  | false :: x => mapF (List.cons false) (subs x)
  | true :: x => mapF (List.cons false) (subs x) ++ mapF (List.cons true) (subs x)

def vals (c : List Bool → Bool) : List (List Bool) → List Bool
  | [] => []
  | s :: l => c s :: vals c l

def ev (c : List Bool → Bool) (x : List Bool) : Bool := xorL (vals c (subs x))

theorem xb_assoc (a b c : Bool) : xb (xb a b) c = xb a (xb b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem vals_app (c : List Bool → Bool) : ∀ A B : List (List Bool), vals c (A ++ B) = vals c A ++ vals c B
  | [], _ => rfl
  | s :: A, B => by show c s :: vals c (A ++ B) = c s :: (vals c A ++ vals c B); rw [vals_app c A B]

theorem xorL_app : ∀ A B : List Bool, xorL (A ++ B) = xb (xorL A) (xorL B)
  | [], B => by show xorL B = xb false (xorL B); rfl
  | b :: A, B => by
    show xb b (xorL (A ++ B)) = xb (xb b (xorL A)) (xorL B)
    rw [xorL_app A B, xb_assoc]

theorem vals_map (c : List Bool → Bool) (h : Bool) : ∀ A : List (List Bool),
    vals c (mapF (List.cons h) A) = vals (fun S => c (h :: S)) A
  | [] => rfl
  | s :: A => by
    show c (h :: s) :: vals c (mapF (List.cons h) A) = c (h :: s) :: vals (fun S => c (h :: S)) A
    rw [vals_map c h A]

theorem ev_false (c : List Bool → Bool) (x : List Bool) : ev c (false :: x) = ev (fun S => c (false :: S)) x := by
  show xorL (vals c (mapF (List.cons false) (subs x))) = xorL (vals (fun S => c (false :: S)) (subs x))
  rw [vals_map]

theorem ev_true (c : List Bool → Bool) (x : List Bool) :
    ev c (true :: x) = xb (ev (fun S => c (false :: S)) x) (ev (fun S => c (true :: S)) x) := by
  show xorL (vals c (mapF (List.cons false) (subs x) ++ mapF (List.cons true) (subs x))) = _
  rw [vals_app, xorL_app, vals_map, vals_map]
  rfl

theorem xb_ff (a b : Bool) (h : xb a b = false) (ha : a = false) : b = false := by
  rw [ha] at h; exact h

/-- **uniqueness of the F_2 normal form**: vanishing values force vanishing coefficients. -/
theorem anf_zero : ∀ (n : Nat) (c : List Bool → Bool), (∀ x : List Bool, x.length = n → ev c x = false) →
    ∀ S : List Bool, S.length = n → c S = false
  | 0, c, h, S, hS => by
    match S, hS with
    | [], _ =>
      have e : xb (c []) false = false := h [] rfl
      revert e
      cases c [] <;> intro e
      · rfl
      · exact Bool.noConfusion e
  | n + 1, c, h, S, hS => by
    have h0 : ∀ x : List Bool, x.length = n → ev (fun S => c (false :: S)) x = false := fun x hx => by
      rw [← ev_false]; exact h (false :: x) (by show x.length + 1 = n + 1; rw [hx])
    have h1 : ∀ x : List Bool, x.length = n → ev (fun S => c (true :: S)) x = false := fun x hx => by
      have e := h (true :: x) (by show x.length + 1 = n + 1; rw [hx])
      rw [ev_true] at e
      exact xb_ff _ _ e (h0 x hx)
    match S, hS with
    | false :: S', hS' => exact anf_zero n (fun S => c (false :: S)) h0 S' (Nat.succ.inj hS')
    | true :: S', hS' => exact anf_zero n (fun S => c (true :: S)) h1 S' (Nat.succ.inj hS')

theorem xb_self (a : Bool) : xb a a = false := by cases a <;> rfl

theorem xb_eq (a b : Bool) (h : xb a b = false) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem vals_xb (c d : List Bool → Bool) : ∀ A : List (List Bool),
    xorL (vals (fun S => xb (c S) (d S)) A) = xb (xorL (vals c A)) (xorL (vals d A))
  | [] => rfl
  | s :: A => by
    show xb (xb (c s) (d s)) (xorL (vals (fun S => xb (c S) (d S)) A)) = xb (xb (c s) (xorL (vals c A))) (xb (d s) (xorL (vals d A)))
    rw [vals_xb c d A]
    cases c s <;> cases d s <;> cases xorL (vals c A) <;> cases xorL (vals d A) <;> rfl

/-- **two normal forms with the same values on length-n vectors agree on length-n monomials.** -/
theorem anf_unique (n : Nat) (c d : List Bool → Bool) (h : ∀ x : List Bool, x.length = n → ev c x = ev d x)
    (S : List Bool) (hS : S.length = n) : c S = d S := by
  have z := anf_zero n (fun S => xb (c S) (d S)) (fun x hx => by
    show xorL (vals (fun S => xb (c S) (d S)) (subs x)) = false
    rw [vals_xb]
    show xb (ev c x) (ev d x) = false
    rw [h x hx]; exact xb_self _) S hS
  exact xb_eq _ _ z

end LibAccAnf

#print axioms LibAccAnf.xb_assoc
#print axioms LibAccAnf.vals_app
#print axioms LibAccAnf.xorL_app
#print axioms LibAccAnf.vals_map
#print axioms LibAccAnf.ev_false
#print axioms LibAccAnf.ev_true
#print axioms LibAccAnf.xb_ff
#print axioms LibAccAnf.anf_zero
#print axioms LibAccAnf.xb_self
#print axioms LibAccAnf.xb_eq
#print axioms LibAccAnf.vals_xb
#print axioms LibAccAnf.anf_unique
