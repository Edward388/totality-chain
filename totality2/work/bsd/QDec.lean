/-
  bsd/QDec.lean — T39 (goal G289e-7b4): a Boolean equality test on ℚ (lib/RatBase.Q) with hand proofs, for case
  splits in the point addition without decidability instances.
    nbeq, ibeq, qbeq        structural tests on Nat, Int, Q (numerator and denominator)
    nbeq_true/false/self    nbeq a b = true ⇒ a = b; = false ⇒ a ≠ b; nbeq a a = true
    ibeq_true/false/self    the same on Int
    q_ext                   equal numerators and denominators ⇒ equal rationals
    qbeq_true/false/self    the same on Q
  Lean 4 core plus lib/RatBase.
-/
import lib.RatBase

namespace QDec
open LibRat

def nbeq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => nbeq a b

theorem nbeq_true : ∀ a b : Nat, nbeq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (nbeq_true a b h)

theorem nbeq_false : ∀ a b : Nat, nbeq a b = false → a ≠ b
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, _ => fun e => Nat.noConfusion e
  | _ + 1, 0, _ => fun e => Nat.noConfusion e
  | a + 1, b + 1, h => fun e => nbeq_false a b h (Nat.succ.inj e)

theorem nbeq_self : ∀ a : Nat, nbeq a a = true
  | 0 => rfl
  | a + 1 => nbeq_self a

def ibeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => nbeq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false
  | Int.negSucc a, Int.negSucc b => nbeq a b

theorem ibeq_true : ∀ a b : Int, ibeq a b = true → a = b
  | Int.ofNat a, Int.ofNat b, h => congrArg Int.ofNat (nbeq_true a b h)
  | Int.ofNat _, Int.negSucc _, h => Bool.noConfusion h
  | Int.negSucc _, Int.ofNat _, h => Bool.noConfusion h
  | Int.negSucc a, Int.negSucc b, h => congrArg Int.negSucc (nbeq_true a b h)

theorem ibeq_false : ∀ a b : Int, ibeq a b = false → a ≠ b
  | Int.ofNat a, Int.ofNat b, h => fun e => nbeq_false a b h (Int.ofNat.inj e)
  | Int.ofNat _, Int.negSucc _, _ => fun e => Int.noConfusion e
  | Int.negSucc _, Int.ofNat _, _ => fun e => Int.noConfusion e
  | Int.negSucc a, Int.negSucc b, h => fun e => nbeq_false a b h (Int.negSucc.inj e)

theorem ibeq_self : ∀ a : Int, ibeq a a = true
  | Int.ofNat a => nbeq_self a
  | Int.negSucc a => nbeq_self a

theorem q_ext : ∀ a b : Q, a.num = b.num → a.den = b.den → a = b
  | ⟨n1, d1, p1, r1⟩, ⟨n2, d2, p2, r2⟩, hn, hd => by
    cases hn; cases hd; rfl

def qbeq (a b : Q) : Bool := ibeq a.num b.num && nbeq a.den b.den

theorem and_l : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_r : ∀ {a b : Bool}, (a && b) = true → b = true
  | _, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, false, h => Bool.noConfusion h

theorem and_tt : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, h, _ => Bool.noConfusion h
  | true, false, _, h => Bool.noConfusion h

theorem qbeq_self (a : Q) : qbeq a a = true := and_tt (ibeq_self _) (nbeq_self _)

theorem qbeq_true (a b : Q) (h : qbeq a b = true) : a = b :=
  q_ext a b (ibeq_true _ _ (and_l h)) (nbeq_true _ _ (and_r h))

theorem qbeq_false (a b : Q) (h : qbeq a b = false) : a ≠ b := fun e => by
  cases e
  exact Bool.noConfusion ((qbeq_self a).symm.trans h)

end QDec

#print axioms QDec.nbeq_true
#print axioms QDec.nbeq_false
#print axioms QDec.nbeq_self
#print axioms QDec.ibeq_true
#print axioms QDec.ibeq_false
#print axioms QDec.ibeq_self
#print axioms QDec.q_ext
#print axioms QDec.and_l
#print axioms QDec.and_r
#print axioms QDec.and_tt
#print axioms QDec.qbeq_true
#print axioms QDec.qbeq_false
#print axioms QDec.qbeq_self
