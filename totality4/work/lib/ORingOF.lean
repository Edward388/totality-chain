/-
  lib/ORingOF.lean — T46 shared library, cycle 167: ordered-field inequalities stated with the ORing order (Bernoulli, Young, discriminant).

    bernoulli_O       0 ≤ 1 + x ⇒ 1 + n x ≤ (1 + x)ⁿ
    young_O           ε > 0 ⇒ 2ab ≤ ε a² + b² ε⁻¹                (inverse inv)
    discriminant_O    a > 0, ∀ t, 0 ≤ a t² + 2 b t + c ⇒ b² ≤ a c
  Lean 4 core only, no axioms.
-/
import lib.ORingField

namespace LibOROF
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem bernoulli_O (x : R) (hx : O.le K.zero (K.add K.one x)) (n : Nat) :
    O.le (K.add K.one (K.mul (castN K n) x)) (LibRing.pw K (K.add K.one x) n) :=
  LibORB.toO K O (LibOF.bernoulli K (LibORB.posOf K O) x hx n)

variable (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

include hinv in
theorem young_O (ε a b : R) (hε : O.le K.zero ε) (h0 : ε ≠ K.zero) :
    O.le (K.mul (castZ K 2) (K.mul a b)) (K.add (K.mul ε (K.mul a a)) (K.mul (K.mul b b) (inv ε))) :=
  LibORB.toO K O (LibOF.young K (LibORB.posOf K O) (LibORF.ofORing K O inv hinv) ε a b hε h0)

include hinv in
theorem discriminant_O (a b c : R) (ha : O.le K.zero a) (h0 : a ≠ K.zero)
    (h : ∀ t, O.le K.zero (K.add (K.add (K.mul a (K.mul t t)) (K.mul (castZ K 2) (K.mul b t))) c)) :
    O.le (K.mul b b) (K.mul a c) :=
  LibORB.toO K O (LibOF.discriminant K (LibORB.posOf K O) (LibORF.ofORing K O inv hinv) a b c ha h0 h)

end LibOROF

#print axioms LibOROF.bernoulli_O
#print axioms LibOROF.young_O
#print axioms LibOROF.discriminant_O
