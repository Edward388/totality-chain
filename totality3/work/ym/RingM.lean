/-
  ym/RingM — T45, e8b L2 -> L3: kernel comparison of sums of sorted monomial lists.  The checker ym/RingS normalises a
  ring expression and recomputes the length of the rest at every addition, which is quadratic for a long list of
  monomials.  Here the lists (c, a, b, e), sorted by the exponents, are merged directly with a given fuel, so adding
  two lists costs about the sum of their lengths.
    toT s, evL_toT      a list of monomials with sign s as a list of ym/RingS.T, and its value
    tot, evL_tot        the merged sum of a list of signed lists
    chk, chk_sound      **if the merged difference has zero coefficients, the signed sum vanishes**
  Lean 4 core only, no axioms.
-/
import ym.RingS
import ym.VL2Gen

namespace RingM

open DetChain LibRing SU2Char

abbrev ML := List (Nat × Nat × Nat × Nat)

/-- the list with the sign + (true) or − (false) -/
def toT : Bool → ML → List RingS.T
  | _, [] => []
  | true, t :: r => ⟨t.1, 0, t.2.1, t.2.2.1, t.2.2.2⟩ :: toT true r
  | false, t :: r => ⟨0, t.1, t.2.1, t.2.2.1, t.2.2.2⟩ :: toT false r

/-- the merged sum of signed lists (balanced by the caller: one list is merged into the sum of the rest) -/
def tot (n : Nat) : List (Bool × ML) → List RingS.T
  | [] => []
  | p :: r => RingS.mg n (toT p.1 p.2) (tot n r)

def chk (n : Nat) (l : List (Bool × ML)) : Bool := RingS.allZ (tot n l)

variable {R : Type} (K : CRing R)

/-- the value of a signed list -/
def sg (A X x : R) (p : Bool × ML) : R := cond p.1 (VL2Gen.sM K A X x p.2) (K.neg (VL2Gen.sM K A X x p.2))

def sgs (A X x : R) : List (Bool × ML) → R
  | [] => K.zero
  | p :: r => K.add (sg K A X x p) (sgs A X x r)

theorem evL_pos (A X x : R) : ∀ l, RingS.evL K A X x (toT true l) = VL2Gen.sM K A X x l
  | [] => rfl
  | t :: r => by
    show K.add (K.mul (sub K (castN K t.1) (castN K 0)) (K.mul (K.mul (pw K A t.2.1) (pw K X t.2.2.1)) (pw K x t.2.2.2)))
        (RingS.evL K A X x (toT true r)) =
      K.add (K.mul (K.mul (K.mul (castN K t.1) (pw K A t.2.1)) (pw K X t.2.2.1)) (pw K x t.2.2.2)) (VL2Gen.sM K A X x r)
    rw [evL_pos A X x r, show castN K 0 = K.zero from rfl]
    generalize castN K t.1 = c
    generalize pw K A t.2.1 = p
    generalize pw K X t.2.2.1 = q
    generalize pw K x t.2.2.2 = s
    generalize VL2Gen.sM K A X x r = m
    unfold sub
    lib_ring

theorem evL_negs (A X x : R) : ∀ l, RingS.evL K A X x (toT false l) = K.neg (VL2Gen.sM K A X x l)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | t :: r => by
    show K.add (K.mul (sub K (castN K 0) (castN K t.1)) (K.mul (K.mul (pw K A t.2.1) (pw K X t.2.2.1)) (pw K x t.2.2.2)))
        (RingS.evL K A X x (toT false r)) =
      K.neg (K.add (K.mul (K.mul (K.mul (castN K t.1) (pw K A t.2.1)) (pw K X t.2.2.1)) (pw K x t.2.2.2)) (VL2Gen.sM K A X x r))
    rw [evL_negs A X x r, show castN K 0 = K.zero from rfl]
    generalize castN K t.1 = c
    generalize pw K A t.2.1 = p
    generalize pw K X t.2.2.1 = q
    generalize pw K x t.2.2.2 = s
    generalize VL2Gen.sM K A X x r = m
    unfold sub
    lib_ring

theorem evL_toT (A X x : R) : ∀ p : Bool × ML, RingS.evL K A X x (toT p.1 p.2) = sg K A X x p
  | (true, l) => evL_pos K A X x l
  | (false, l) => evL_negs K A X x l

theorem evL_tot (A X x : R) (n : Nat) : ∀ l, RingS.evL K A X x (tot n l) = sgs K A X x l
  | [] => rfl
  | p :: r => by
    show RingS.evL K A X x (RingS.mg n (toT p.1 p.2) (tot n r)) = K.add (sg K A X x p) (sgs K A X x r)
    rw [RingS.evL_mg, evL_toT, evL_tot A X x n r]

/-- **soundness** -/
theorem chk_sound (n : Nat) (l : List (Bool × ML)) (h : chk n l = true) (A X x : R) : sgs K A X x l = K.zero := by
  rw [← evL_tot K A X x n l]
  exact RingS.evL_allZ K A X x _ h

/-- a small test: (1 + 2A) + (3A) = 1 + 5A -/
theorem test : chk 10 [(true, [(1, 0, 0, 0), (2, 1, 0, 0)]), (true, [(3, 1, 0, 0)]), (false, [(1, 0, 0, 0), (5, 1, 0, 0)])] = true := by
  decide +kernel

end RingM

#print axioms RingM.evL_pos
#print axioms RingM.evL_negs
#print axioms RingM.evL_tot
#print axioms RingM.chk_sound
#print axioms RingM.test
