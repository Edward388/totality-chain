/-
  lang/SigmaMult — T51 / G4 (b1) at all n, glue for σ = R * C: **the divisor sum σ is multiplicative**, as the
  convolution of the constant 1 with the identity (lang/ConvMult conv_mult):
    sig n = cv one idn n = Σ_{(d, e) ∈ dp n} [d e = n] · e,
    one_mult, idn_mult   1 and n ↦ n are multiplicative (definitional),
    sig_mult             m, n > 0 coprime ⇒ sig (m n) = sig m · sig n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ConvMult

namespace SigmaMult

open DivSplit ConvMult

local notation "Z" => LibInt.intR

def one (_ : Nat) : Int := 1
def idn (n : Nat) : Int := Int.ofNat n

theorem one_mult : Mult one := fun _ _ _ _ _ => rfl
theorem idn_mult : Mult idn := fun _ _ _ _ _ => rfl

def sig (n : Nat) : Int := cv one idn n

theorem sig_mult (m n : Nat) (hm : 0 < m) (hn : 0 < n) (hc : Cop m n) : sig (m * n) = (Z).mul (sig m) (sig n) :=
  conv_mult one idn one_mult idn_mult m n hm hn hc

end SigmaMult

#print axioms SigmaMult.one_mult
#print axioms SigmaMult.idn_mult
#print axioms SigmaMult.sig_mult
