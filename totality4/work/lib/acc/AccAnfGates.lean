/-
  lib/acc/AccAnfGates.lean — T46 shared library (round 1444, KH-b for m = 2): a MOD_2 gate of monotone AND gates
  (a list G of supports) computes the F_2 polynomial whose normal form has coefficient (number of copies of S in G)
  mod 2 at S. With the uniqueness of the normal form (AccAnf.anf_unique): if such a formula computes ev c on all
  length-n vectors, then every monomial S with c S = true is one of the AND gates. So the formula has at least as
  many AND gates as the normal form of its function has monomials.
    beqL, leL, ind_one        the indicator of one monomial g evaluates to [g <= x]
    fG, cG, ev_cG             the formula value is the F_2 evaluation of the gate-count coefficients
    mono_in_gates             every monomial of the computed function is a gate
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnf

namespace LibAccAnfGates
open LibAccAnf

def beqL : List Bool → List Bool → Bool
  | [], [] => true
  | a :: s, b :: t => (match a, b with | true, true => true | false, false => true | true, false => false | false, true => false) && beqL s t
  | [], _ :: _ => false
  | _ :: _, [] => false

def leL : List Bool → List Bool → Bool
  | [], [] => true
  | a :: g, b :: x => (match a, b with | true, false => false | true, true => true | false, false => true | false, true => true) && leL g x
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem vals_congr (c d : List Bool → Bool) (h : ∀ S, c S = d S) : ∀ A, vals c A = vals d A
  | [] => rfl
  | s :: A => by show c s :: vals c A = d s :: vals d A; rw [h s, vals_congr c d h A]

theorem vals_zero : ∀ A : List (List Bool), xorL (vals (fun _ => false) A) = false
  | [] => rfl
  | _ :: A => by show xb false (xorL (vals (fun _ => false) A)) = false; rw [vals_zero A]; rfl

theorem xb_f (a : Bool) : xb a false = a := by cases a <;> rfl

/-- **one monomial**: the F_2 evaluation of the indicator of g at x is [g <= x]. -/
theorem ind_one : ∀ (x g : List Bool), g.length = x.length → xorL (vals (fun S => beqL S g) (subs x)) = leL g x
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | false :: x, a :: g, h => by
    have hl : g.length = x.length := Nat.succ.inj h
    show xorL (vals (fun S => beqL S (a :: g)) (mapF (List.cons false) (subs x))) = leL (a :: g) (false :: x)
    rw [vals_map]
    cases a with
    | false =>
      rw [vals_congr (fun S => beqL (false :: S) (false :: g)) (fun S => beqL S g) (fun S => rfl), ind_one x g hl]
      rfl
    | true =>
      rw [vals_congr (fun S => beqL (false :: S) (true :: g)) (fun _ => false) (fun S => rfl), vals_zero]
      rfl
  | true :: x, a :: g, h => by
    have hl : g.length = x.length := Nat.succ.inj h
    show xorL (vals (fun S => beqL S (a :: g)) (mapF (List.cons false) (subs x) ++ mapF (List.cons true) (subs x))) =
      leL (a :: g) (true :: x)
    rw [vals_app, xorL_app, vals_map, vals_map]
    cases a with
    | false =>
      rw [vals_congr (fun S => beqL (false :: S) (false :: g)) (fun S => beqL S g) (fun S => rfl), ind_one x g hl,
        vals_congr (fun S => beqL (true :: S) (false :: g)) (fun _ => false) (fun S => rfl), vals_zero, xb_f]
      rfl
    | true =>
      rw [vals_congr (fun S => beqL (false :: S) (true :: g)) (fun _ => false) (fun S => rfl), vals_zero,
        vals_congr (fun S => beqL (true :: S) (true :: g)) (fun S => beqL S g) (fun S => rfl), ind_one x g hl]
      rfl

/-- the value of the MOD_2 gate over the AND gates G (monotone: gate g fires iff g <= x). -/
def fG (x : List Bool) : List (List Bool) → Bool
  | [] => false
  | g :: G => xb (leL g x) (fG x G)

/-- the gate-count coefficient: parity of the number of gates equal to S. -/
def cG (G : List (List Bool)) (S : List Bool) : Bool :=
  match G with
  | [] => false
  | g :: G' => xb (beqL S g) (cG G' S)

theorem ev_cG (x : List Bool) : ∀ G : List (List Bool), (∀ g, g ∈ G → g.length = x.length) → ev (cG G) x = fG x G
  | [], _ => vals_zero (subs x)
  | g :: G, hG => by
    show xorL (vals (fun S => xb (beqL S g) (cG G S)) (subs x)) = xb (leL g x) (fG x G)
    rw [vals_xb, ind_one x g (hG g (List.Mem.head G))]
    show xb (leL g x) (ev (cG G) x) = _
    rw [ev_cG x G (fun g' h' => hG g' (List.Mem.tail g h'))]

theorem beqL_eq : ∀ S g : List Bool, beqL S g = true → S = g
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | true :: S, true :: g, h => by rw [beqL_eq S g h]
  | false :: S, false :: g, h => by rw [beqL_eq S g h]
  | true :: _, false :: _, h => Bool.noConfusion h
  | false :: _, true :: _, h => Bool.noConfusion h

theorem cG_mem (S : List Bool) : ∀ G : List (List Bool), cG G S = true → S ∈ G
  | [], h => Bool.noConfusion h
  | g :: G, h => by
    cases e : beqL S g with
    | true => rw [beqL_eq S g e]; exact List.Mem.head G
    | false =>
      have h' : xb false (cG G S) = true := by rw [← e]; exact h
      exact List.Mem.tail g (cG_mem S G h')

/-- **every monomial of the computed function is an AND gate.** -/
theorem mono_in_gates (n : Nat) (G : List (List Bool)) (hG : ∀ g, g ∈ G → g.length = n) (c : List Bool → Bool)
    (hc : ∀ x : List Bool, x.length = n → fG x G = ev c x) (S : List Bool) (hS : S.length = n) (h1 : c S = true) :
    S ∈ G := by
  have e := anf_unique n (cG G) c (fun x hx => by
    rw [ev_cG x G (fun g hg => (hG g hg).trans hx.symm)]; exact hc x hx) S hS
  rw [h1] at e
  exact cG_mem S G e

end LibAccAnfGates

#print axioms LibAccAnfGates.vals_congr
#print axioms LibAccAnfGates.vals_zero
#print axioms LibAccAnfGates.xb_f
#print axioms LibAccAnfGates.ind_one
#print axioms LibAccAnfGates.ev_cG
#print axioms LibAccAnfGates.beqL_eq
#print axioms LibAccAnfGates.cG_mem
#print axioms LibAccAnfGates.mono_in_gates
