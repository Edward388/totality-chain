/-
  lib/acc/AccOrbPar.lean — T46 shared library, P vs NP cell 5' (round 620). The orbit parity lemma for second
  differences of periodic gates: for F with F (c + 6) = F c (MOD_6 gates, and MOD_3 gates since period 3 implies
  period 6), the second difference D c = F c xor F (c + 2) satisfies D c xor D (c + 2) xor D (c + 4) = false
  (dif_orb). Hence for any family of such gates with offsets c_g, the XOR over the family of D_g (c_g + 2k) is false
  for some k in {0, 1, 2} (orb_zero): moving along a class of inputs that every gate of the family reads, two inputs
  at a time, reaches a point where the family's total second difference vanishes, without switching gates off one by
  one. Also for period-3 gate functions ev t (AccSubXor): kil t c xor kil t (c + 2) xor kil t (c + 4) = false.
    xorL, dif, xor_cancel, dif_orb, xorL_orb, orb_zero, ev_per6, kil_orb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYuBig
namespace LibAccOrbPar
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev)
open LibAccLiveSum (kil)
open LibAccGatesOff (ev_add3)

/-- XOR of a list of booleans. -/
def xorL : List Bool → Bool
  | [] => false
  | b :: L => xor b (xorL L)

def dif (F : Nat → Bool) (c : Nat) : Bool := xor (F c) (F (c + 2))

theorem xor_cancel (a b c : Bool) : xor (xor a b) (xor b c) = xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem dif_orb (F : Nat → Bool) (hF : ∀ c, F (c + 6) = F c) (c : Nat) :
    xor (xor (dif F c) (dif F (c + 2))) (dif F (c + 4)) = false := by
  show xor (xor (xor (F c) (F (c + 2))) (xor (F (c + 2)) (F (c + 2 + 2)))) (xor (F (c + 4)) (F (c + 4 + 2))) = false
  rw [xor_cancel, show c + 2 + 2 = c + 4 from rfl, xor_cancel, show c + 4 + 2 = c + 6 from rfl, hF c]
  cases F c <;> rfl

/-- The three XORs along an orbit cancel, gate by gate. -/
theorem xorL_orb (D : Nat → Nat → Bool) (hD : ∀ g c, xor (xor (D g c) (D g (c + 2))) (D g (c + 4)) = false)
    (cs : List (Nat × Nat)) :
    xor (xor (xorL (cs.map (fun p => D p.1 p.2))) (xorL (cs.map (fun p => D p.1 (p.2 + 2)))))
      (xorL (cs.map (fun p => D p.1 (p.2 + 4)))) = false := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    show xor (xor (xor (D p.1 p.2) (xorL (cs.map (fun p => D p.1 p.2))))
      (xor (D p.1 (p.2 + 2)) (xorL (cs.map (fun p => D p.1 (p.2 + 2))))))
      (xor (D p.1 (p.2 + 4)) (xorL (cs.map (fun p => D p.1 (p.2 + 4))))) = false
    have h := hD p.1 p.2
    revert h ih
    cases D p.1 p.2 <;> cases D p.1 (p.2 + 2) <;> cases D p.1 (p.2 + 4) <;>
      cases xorL (cs.map (fun p => D p.1 p.2)) <;> cases xorL (cs.map (fun p => D p.1 (p.2 + 2))) <;>
      cases xorL (cs.map (fun p => D p.1 (p.2 + 4))) <;> intro h1 h2 <;> first | rfl | exact h1 | exact h2 | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

/-- **Some point of the orbit is a zero of the family's second difference.** Here cs lists (gate, count) pairs. -/
theorem orb_zero (D : Nat → Nat → Bool) (hD : ∀ g c, xor (xor (D g c) (D g (c + 2))) (D g (c + 4)) = false)
    (cs : List (Nat × Nat)) :
    xorL (cs.map (fun p => D p.1 p.2)) = false ∨ xorL (cs.map (fun p => D p.1 (p.2 + 2))) = false ∨
      xorL (cs.map (fun p => D p.1 (p.2 + 4))) = false := by
  have h := xorL_orb D hD cs
  revert h
  cases xorL (cs.map (fun p => D p.1 p.2)) <;> cases xorL (cs.map (fun p => D p.1 (p.2 + 2))) <;>
    cases xorL (cs.map (fun p => D p.1 (p.2 + 4))) <;> intro h
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Bool.noConfusion h

theorem ev_per6 (t : T3) (c : Nat) : ev t (c + 6) = ev t c := by
  rw [show c + 6 = c + 3 + 3 from rfl, ev_add3, ev_add3]

/-- The period-3 gate case: kil is a second difference with the orbit property. -/
theorem kil_orb (t : T3) (c : Nat) : xor (xor (kil t c) (kil t (c + 2))) (kil t (c + 4)) = false :=
  dif_orb (ev t) (ev_per6 t) c

end LibAccOrbPar

#print axioms LibAccOrbPar.xorL
#print axioms LibAccOrbPar.dif
#print axioms LibAccOrbPar.xor_cancel
#print axioms LibAccOrbPar.dif_orb
#print axioms LibAccOrbPar.xorL_orb
#print axioms LibAccOrbPar.orb_zero
#print axioms LibAccOrbPar.ev_per6
#print axioms LibAccOrbPar.kil_orb
