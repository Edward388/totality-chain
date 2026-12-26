/-
  lib/acc/AccAnfLit.lean — T46 shared library (round 1446): MOD_2 of AND gates with negated literals. A gate is a
  list of codes (o: variable absent, p: positive literal, n: negated literal); it fires at x when every p-coordinate
  is 1 and every n-coordinate is 0. Over F_2 the gate is the sum of the monomials S lying between its positive set
  and its positive-or-negated set (btw). So if a MOD_2 gate over such AND gates computes ev c on all length-n
  vectors, every monomial S with c S = true lies between the two sets of one of the gates (mono_in_gate3).
    L3, gv, btw, ind_gate     one gate: the F_2 evaluation of its interval of monomials is its value
    fG3, cG3, ev_cG3          the whole formula
    mono_in_gate3             every monomial of the computed function is covered by one gate's interval
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnfCount

namespace LibAccAnfLit
open LibAccAnf LibAccAnfGates

inductive L3 where
  | o : L3
  | p : L3
  | n : L3

/-- value of the AND gate g at x. -/
def gv : List L3 → List Bool → Bool
  | [], [] => true
  | .o :: g, _ :: x => gv g x
  | .p :: g, b :: x => b && gv g x
  | .n :: g, b :: x => (!b) && gv g x
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- S lies between the positive set and the positive-or-negated set of g. -/
def btw : List L3 → List Bool → Bool
  | [], [] => true
  | .o :: g, false :: S => btw g S
  | .o :: _, true :: _ => false
  | .p :: _, false :: _ => false
  | .p :: g, true :: S => btw g S
  | .n :: g, false :: S => btw g S
  | .n :: g, true :: S => btw g S
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem xb_self3 (a : Bool) : xb a a = false := by cases a <;> rfl
theorem xb_f3 (a : Bool) : xb a false = a := by cases a <;> rfl

/-- **one gate**: the F_2 evaluation of its monomial interval is its value. -/
theorem ind_gate : ∀ (x : List Bool) (g : List L3), g.length = x.length → xorL (vals (btw g) (subs x)) = gv g x
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | false :: x, a :: g, h => by
    have hl : g.length = x.length := Nat.succ.inj h
    show xorL (vals (btw (a :: g)) (mapF (List.cons false) (subs x))) = gv (a :: g) (false :: x)
    rw [vals_map]
    cases a with
    | o => rw [vals_congr (fun S => btw (.o :: g) (false :: S)) (btw g) (fun S => rfl), ind_gate x g hl]; rfl
    | p => rw [vals_congr (fun S => btw (.p :: g) (false :: S)) (fun _ => false) (fun S => rfl), vals_zero]; rfl
    | n => rw [vals_congr (fun S => btw (.n :: g) (false :: S)) (btw g) (fun S => rfl), ind_gate x g hl]; rfl
  | true :: x, a :: g, h => by
    have hl : g.length = x.length := Nat.succ.inj h
    show xorL (vals (btw (a :: g)) (mapF (List.cons false) (subs x) ++ mapF (List.cons true) (subs x))) =
      gv (a :: g) (true :: x)
    rw [vals_app, xorL_app, vals_map, vals_map]
    cases a with
    | o =>
      rw [vals_congr (fun S => btw (.o :: g) (false :: S)) (btw g) (fun S => rfl), ind_gate x g hl,
        vals_congr (fun S => btw (.o :: g) (true :: S)) (fun _ => false) (fun S => rfl), vals_zero, xb_f3]
      rfl
    | p =>
      rw [vals_congr (fun S => btw (.p :: g) (false :: S)) (fun _ => false) (fun S => rfl), vals_zero,
        vals_congr (fun S => btw (.p :: g) (true :: S)) (btw g) (fun S => rfl), ind_gate x g hl]
      rfl
    | n =>
      rw [vals_congr (fun S => btw (.n :: g) (false :: S)) (btw g) (fun S => rfl),
        vals_congr (fun S => btw (.n :: g) (true :: S)) (btw g) (fun S => rfl), ind_gate x g hl, xb_self3]
      rfl

/-- the formula: MOD_2 over the AND gates G. -/
def fG3 (x : List Bool) : List (List L3) → Bool
  | [] => false
  | g :: G => xb (gv g x) (fG3 x G)

def cG3 (G : List (List L3)) (S : List Bool) : Bool :=
  match G with
  | [] => false
  | g :: G' => xb (btw g S) (cG3 G' S)

theorem ev_cG3 (x : List Bool) : ∀ G : List (List L3), (∀ g, g ∈ G → g.length = x.length) → ev (cG3 G) x = fG3 x G
  | [], _ => vals_zero (subs x)
  | g :: G, hG => by
    show xorL (vals (fun S => xb (btw g S) (cG3 G S)) (subs x)) = xb (gv g x) (fG3 x G)
    rw [vals_xb, ind_gate x g (hG g (List.Mem.head G))]
    show xb (gv g x) (ev (cG3 G) x) = _
    rw [ev_cG3 x G (fun g' h' => hG g' (List.Mem.tail g h'))]

theorem cG3_cover (S : List Bool) : ∀ G : List (List L3), cG3 G S = true → Exists fun g => g ∈ G ∧ btw g S = true
  | [], h => Bool.noConfusion h
  | g :: G, h => by
    cases e : btw g S with
    | true => exact ⟨g, List.Mem.head G, e⟩
    | false =>
      have h' : xb false (cG3 G S) = true := by rw [← e]; exact h
      obtain ⟨g', hg', hb⟩ := cG3_cover S G h'
      exact ⟨g', List.Mem.tail g hg', hb⟩

/-- **every monomial of the computed function lies in one gate's interval.** -/
theorem mono_in_gate3 (n : Nat) (G : List (List L3)) (hG : ∀ g, g ∈ G → g.length = n) (c : List Bool → Bool)
    (hc : ∀ x : List Bool, x.length = n → fG3 x G = ev c x) (S : List Bool) (hS : S.length = n) (h1 : c S = true) :
    Exists fun g => g ∈ G ∧ btw g S = true := by
  have e := anf_unique n (cG3 G) c (fun x hx => by
    rw [ev_cG3 x G (fun g hg => (hG g hg).trans hx.symm)]; exact hc x hx) S hS
  rw [h1] at e
  exact cG3_cover S G e

end LibAccAnfLit

#print axioms LibAccAnfLit.xb_self3
#print axioms LibAccAnfLit.xb_f3
#print axioms LibAccAnfLit.ind_gate
#print axioms LibAccAnfLit.ev_cG3
#print axioms LibAccAnfLit.cG3_cover
#print axioms LibAccAnfLit.mono_in_gate3
