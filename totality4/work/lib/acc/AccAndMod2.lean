/-
  lib/acc/AccAndMod2.lean — T46 shared library, P vs NP cell 5' (round 1440, piece KH-c of round 1439 for m = 2):
  depth-2 formulas AND of MOD_2 gates of literals accept an affine set. If such a formula accepts x, y and z then it
  accepts x + y + z (coordinatewise XOR). So a function whose accepted set is not closed under this, such as OR of two
  variables (accepts 10, 01, 11 but not 00), has no such formula at all, and any leaf bound for it over this class
  holds vacuously.
    par, cnt2, ev_mod2    the MOD_2 gate is the parity of its inputs (any inputs)
    Lit, Lits, Gates      literals, lists of literals, lists of MOD_2 gates of literals
    lit3, par3            literals and parities commute with x + y + z
    and_mod2_affine       AND of MOD_2 gates of literals: accepted set closed under x + y + z
    or2_not_and_mod2      no AND of MOD_2 gates of literals computes x0 OR x1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOracleConst

namespace LibAccAndMod2
open Found.Pnp815

def xb : Bool → Bool → Bool
  | true, b => !b
  | false, b => b

def bn : Bool → Nat
  | true => 1
  | false => 0

/-- parity of the values of the formulas in a list. -/
def par (x : Nat → Bool) : AFL → Bool
  | .nil => false
  | .cons f l => xb (evA x f) (par x l)

theorem cnt2 (x : Nat → Bool) : ∀ l : AFL, cntM x 2 l = bn (par x l)
  | .nil => rfl
  | .cons f l => by
    show (match evA x f with | true => wrapM 2 (cntM x 2 l + 1) | false => cntM x 2 l) = bn (xb (evA x f) (par x l))
    rw [cnt2 x l]
    cases evA x f <;> cases par x l <;> rfl

theorem ev_mod2 (x : Nat → Bool) (l : AFL) : evA x (.modG 2 l) = par x l := by
  show (match cntM x 2 l with | 0 => false | _ + 1 => true) = par x l
  rw [cnt2 x l]
  cases par x l <;> rfl

def x3 (x y z : Nat → Bool) : Nat → Bool := fun i => xb (x i) (xb (y i) (z i))

inductive Lit : AF → Prop
  | v (i : Nat) : Lit (.var i)
  | n (i : Nat) : Lit (.neg (.var i))

inductive Lits : AFL → Prop
  | nil : Lits .nil
  | cons {f : AF} {l : AFL} : Lit f → Lits l → Lits (.cons f l)

inductive Gates : AFL → Prop
  | nil : Gates .nil
  | cons {l g : AFL} : Lits l → Gates g → Gates (.cons (.modG 2 l) g)

theorem xb_not3 (a b c : Bool) : (!xb a (xb b c)) = xb (!a) (xb (!b) (!c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem lit3 (x y z : Nat → Bool) (f : AF) (h : Lit f) :
    evA (x3 x y z) f = xb (evA x f) (xb (evA y f) (evA z f)) := by
  cases h with
  | v i => rfl
  | n i => exact xb_not3 (x i) (y i) (z i)

theorem xb_swap (a b c d e g : Bool) :
    xb (xb a (xb b c)) (xb d (xb e g)) = xb (xb a d) (xb (xb b e) (xb c g)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> rfl

theorem par3 (x y z : Nat → Bool) : ∀ l : AFL, Lits l → par (x3 x y z) l = xb (par x l) (xb (par y l) (par z l))
  | .nil, _ => rfl
  | .cons f l, h => by
    cases h with
    | cons hf hl =>
      show xb (evA (x3 x y z) f) (par (x3 x y z) l) = xb (xb (evA x f) (par x l)) (xb (xb (evA y f) (par y l)) (xb (evA z f) (par z l)))
      rw [lit3 x y z f hf, par3 x y z l hl]
      exact xb_swap _ _ _ _ _ _

theorem gates3 (x y z : Nat → Bool) : ∀ g : AFL, Gates g → allA x g = true → allA y g = true → allA z g = true →
    allA (x3 x y z) g = true
  | .nil, _, _, _, _ => rfl
  | .cons _ g, h, hx, hy, hz => by
    cases h with
    | cons hl hg =>
      rename_i l
      have ex : (evA x (.modG 2 l) && allA x g) = true := hx
      have ey : (evA y (.modG 2 l) && allA y g) = true := hy
      have ez : (evA z (.modG 2 l) && allA z g) = true := hz
      show (evA (x3 x y z) (.modG 2 l) && allA (x3 x y z) g) = true
      rw [ev_mod2] at ex ey ez ⊢
      rw [par3 x y z l hl]
      cases px : par x l with
      | false => rw [px] at ex; exact Bool.noConfusion ex
      | true =>
        cases py : par y l with
        | false => rw [py] at ey; exact Bool.noConfusion ey
        | true =>
          cases pz : par z l with
          | false => rw [pz] at ez; exact Bool.noConfusion ez
          | true =>
            rw [px] at ex; rw [py] at ey; rw [pz] at ez
            exact gates3 x y z g hg ex ey ez

/-- **AND of MOD_2 gates of literals accepts an affine set.** -/
theorem and_mod2_affine (g : AFL) (hg : Gates g) (x y z : Nat → Bool) (hx : evA x (.andG g) = true)
    (hy : evA y (.andG g) = true) (hz : evA z (.andG g) = true) : evA (x3 x y z) (.andG g) = true :=
  gates3 x y z g hg hx hy hz

def e10 : Nat → Bool := fun i => match i with | 0 => true | _ + 1 => false
def e01 : Nat → Bool := fun i => match i with | 0 => false | 1 => true | _ + 2 => false
def e11 : Nat → Bool := fun i => match i with | 0 => true | 1 => true | _ + 2 => false

/-- **x0 OR x1 has no AND-of-MOD_2 formula.** -/
theorem or2_not_and_mod2 (g : AFL) (hg : Gates g) (hc : ∀ x, evA x (.andG g) = (x 0 || x 1)) : False := by
  have h := and_mod2_affine g hg e10 e01 e11 ((hc e10).trans rfl) ((hc e01).trans rfl) ((hc e11).trans rfl)
  rw [hc] at h
  exact Bool.noConfusion h

end LibAccAndMod2

#print axioms LibAccAndMod2.cnt2
#print axioms LibAccAndMod2.ev_mod2
#print axioms LibAccAndMod2.xb_not3
#print axioms LibAccAndMod2.lit3
#print axioms LibAccAndMod2.xb_swap
#print axioms LibAccAndMod2.par3
#print axioms LibAccAndMod2.gates3
#print axioms LibAccAndMod2.and_mod2_affine
#print axioms LibAccAndMod2.or2_not_and_mod2
