/-
  lib/acc/AccMagFix.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md): why restriction-based lower bounds
  localize (CHOPRS Section 5.1.5, Prop 50 (E3)). OV: formulas whose oracle gates read input variables directly
  (orcV is: the oracle at the values of the variables is). oV g lists the oracle input positions, wiV g = |oV g| the
  oracle wires. Fixing the oracle inputs to z turns every oracle gate into a constant: elim O z g is an ordinary
  formula of the same size (sz_elim) with the same value at every x that agrees with z on oV g (ev_elim).
    LBfix L s w     for every w positions and values z, no formula of size ≤ s computes L on the inputs that agree
                    with z there (a lower bound that survives fixing w variables)
    LBlocV L s w    no oracle formula of OV with size ≤ s and ≤ w oracle wires computes L, for any oracle
    loc_of_fix      LBfix L s w → LBlocV L s w
  So a lower bound that survives fixing as many variables as there are oracle wires localizes; magnification targets
  whose local upper bounds have few oracle wires (frontier E: (log n)^(O(C))) are out of reach of such bounds.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLocal

namespace LibAccMagFix
open Found.Pnp815 LibAccMagLocal

mutual
inductive OV where
  | var : Nat → OV
  | neg : OV → OV
  | andG : OVL → OV
  | orG : OVL → OV
  | modG : Nat → OVL → OV
  | orcV : List Nat → OV
inductive OVL where
  | nil : OVL
  | cons : OV → OVL → OVL
end

mutual
def evV (O : List Bool → Bool) (x : Nat → Bool) : OV → Bool
  | .var i => x i
  | .neg f => !(evV O x f)
  | .andG l => allV O x l
  | .orG l => anyV O x l
  | .modG m l => match cntV O x m l with
    | 0 => false
    | _ + 1 => true
  | .orcV is => O (is.map x)
def allV (O : List Bool → Bool) (x : Nat → Bool) : OVL → Bool
  | .nil => true
  | .cons f l => evV O x f && allV O x l
def anyV (O : List Bool → Bool) (x : Nat → Bool) : OVL → Bool
  | .nil => false
  | .cons f l => evV O x f || anyV O x l
def cntV (O : List Bool → Bool) (x : Nat → Bool) (m : Nat) : OVL → Nat
  | .nil => 0
  | .cons f l => match evV O x f with
    | true => wrapM m (cntV O x m l + 1)
    | false => cntV O x m l
end

mutual
def szV : OV → Nat
  | .var _ => 0
  | .neg f => szV f + 1
  | .andG l => szVL l + 1
  | .orG l => szVL l + 1
  | .modG _ l => szVL l + 1
  | .orcV _ => 1
def szVL : OVL → Nat
  | .nil => 0
  | .cons f l => szV f + szVL l
end

mutual
/-- the oracle input positions. -/
def oV : OV → List Nat
  | .var _ => []
  | .neg f => oV f
  | .andG l => oVL l
  | .orG l => oVL l
  | .modG _ l => oVL l
  | .orcV is => is
def oVL : OVL → List Nat
  | .nil => []
  | .cons f l => oV f ++ oVL l
end

/-- the number of oracle wires. -/
def wiV (g : OV) : Nat := (oV g).length

/-- x agrees with z on the positions ps. -/
def agreeOn (x z : Nat → Bool) : List Nat → Prop
  | [] => True
  | i :: ps => x i = z i ∧ agreeOn x z ps

theorem agree_app (x z : Nat → Bool) : ∀ a b : List Nat, agreeOn x z (a ++ b) → agreeOn x z a ∧ agreeOn x z b
  | [], _, h => ⟨True.intro, h⟩
  | _ :: a, b, h => ⟨⟨h.1, (agree_app x z a b h.2).1⟩, (agree_app x z a b h.2).2⟩

theorem map_agree (x z : Nat → Bool) : ∀ is : List Nat, agreeOn x z is → is.map x = is.map z
  | [], _ => rfl
  | i :: is, h => by show x i :: is.map x = z i :: is.map z; rw [h.1, map_agree x z is h.2]

mutual
/-- fix the oracle inputs to z: every oracle gate becomes a constant. -/
def elim (O : List Bool → Bool) (z : Nat → Bool) : OV → AF
  | .var i => .var i
  | .neg f => .neg (elim O z f)
  | .andG l => .andG (elimL O z l)
  | .orG l => .orG (elimL O z l)
  | .modG m l => .modG m (elimL O z l)
  | .orcV is => cond (O (is.map z)) (.andG .nil) (.orG .nil)
def elimL (O : List Bool → Bool) (z : Nat → Bool) : OVL → AFL
  | .nil => .nil
  | .cons f l => .cons (elim O z f) (elimL O z l)
end

mutual
theorem ev_elim (O : List Bool → Bool) (x z : Nat → Bool) : ∀ g : OV, agreeOn x z (oV g) → evA x (elim O z g) = evV O x g
  | .var _, _ => rfl
  | .neg f, h => by show (!evA x (elim O z f)) = !evV O x f; rw [ev_elim O x z f h]
  | .andG l, h => (evL_elim O x z l h).1
  | .orG l, h => (evL_elim O x z l h).2.1
  | .modG m l, h => by
    show (match cntM x m (elimL O z l) with | 0 => false | _ + 1 => true) =
      (match cntV O x m l with | 0 => false | _ + 1 => true)
    rw [(evL_elim O x z l h).2.2 m]
  | .orcV is, h => by
    show evA x (cond (O (is.map z)) (.andG .nil) (.orG .nil)) = O (is.map x)
    rw [map_agree x z is h]
    cases O (is.map z) <;> rfl
theorem evL_elim (O : List Bool → Bool) (x z : Nat → Bool) : ∀ l : OVL, agreeOn x z (oVL l) →
    allA x (elimL O z l) = allV O x l ∧ anyA x (elimL O z l) = anyV O x l ∧ ∀ m, cntM x m (elimL O z l) = cntV O x m l
  | .nil, _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l, h => by
    have hs := agree_app x z (oV f) (oVL l) h
    have ih := evL_elim O x z l hs.2
    have hf := ev_elim O x z f hs.1
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evA x (elim O z f) && allA x (elimL O z l)) = (evV O x f && allV O x l); rw [hf, ih.1]
    · show (evA x (elim O z f) || anyA x (elimL O z l)) = (evV O x f || anyV O x l); rw [hf, ih.2.1]
    · show (match evA x (elim O z f) with | true => wrapM m (cntM x m (elimL O z l) + 1) | false => cntM x m (elimL O z l)) =
        (match evV O x f with | true => wrapM m (cntV O x m l + 1) | false => cntV O x m l)
      rw [hf, ih.2.2 m]
end

mutual
theorem sz_elim (O : List Bool → Bool) (z : Nat → Bool) : ∀ g : OV, szA (elim O z g) = szV g
  | .var _ => rfl
  | .neg f => congrArg (· + 1) (sz_elim O z f)
  | .andG l => congrArg (· + 1) (szL_elim O z l)
  | .orG l => congrArg (· + 1) (szL_elim O z l)
  | .modG _ l => congrArg (· + 1) (szL_elim O z l)
  | .orcV is => by show szA (cond (O (is.map z)) (.andG .nil) (.orG .nil)) = 1; cases O (is.map z) <;> rfl
theorem szL_elim (O : List Bool → Bool) (z : Nat → Bool) : ∀ l : OVL, szL (elimL O z l) = szVL l
  | .nil => rfl
  | .cons f l => by
    show szA (elim O z f) + szL (elimL O z l) = szV f + szVL l
    rw [sz_elim O z f, szL_elim O z l]
end

def LBfix (L : (Nat → Bool) → Bool) (s w : Nat) : Prop :=
  ∀ ps : List Nat, ps.length ≤ w → ∀ z : Nat → Bool, ∀ f : AF, szA f ≤ s → ∃ x, agreeOn x z ps ∧ evA x f ≠ L x

def LBlocV (L : (Nat → Bool) → Bool) (s w : Nat) : Prop :=
  ∀ O : List Bool → Bool, ∀ g : OV, szV g ≤ s → wiV g ≤ w → ∃ x, evV O x g ≠ L x

/-- **A lower bound that survives fixing w variables localizes to w oracle wires.** -/
theorem loc_of_fix (L : (Nat → Bool) → Bool) (s w : Nat) (h : LBfix L s w) : LBlocV L s w := fun O g hs hw =>
  match h (oV g) hw (fun _ => false) (elim O (fun _ => false) g) (by rw [sz_elim]; exact hs) with
  | ⟨x, hx, hne⟩ => ⟨x, fun e => hne ((ev_elim O x _ g hx).trans e)⟩

end LibAccMagFix

#print axioms LibAccMagFix.agree_app
#print axioms LibAccMagFix.map_agree
#print axioms LibAccMagFix.ev_elim
#print axioms LibAccMagFix.evL_elim
#print axioms LibAccMagFix.sz_elim
#print axioms LibAccMagFix.szL_elim
#print axioms LibAccMagFix.loc_of_fix
