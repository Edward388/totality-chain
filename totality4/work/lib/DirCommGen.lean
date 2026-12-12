/-
  lib/DirCommGen.lean — T46 shared library, cycle 841 (G846, G847): general commutativity and small values of Dirichlet convolution.

    dconv_comm_gen   f ⋆ g = g ⋆ f   (any f, g, n > 0; no DecidableEq needed)
    dconv_at_one     (f ⋆ g)(1) = f(1)g(1)
    dconv_at_prime   p prime ⇒ (f ⋆ g)(p) = f(1)g(p) + f(p)g(1)
  Lean 4 core only, no axioms.
-/
import lib.DirInvGen

namespace LibDirCommGen
open DetChain LibRing LibSum LibDirConv LibDirRange

variable {R : Type} (K : CRing R)

/-- **General commutativity.** -/
theorem dconv_comm_gen (f g : Nat → R) (n : Nat) (hn : 0 < n) : dconv K f g n = dconv K g f n := by
  rw [dconv_D2n K f g n hn, dconv_D2n K g f n hn, sum_swap (toSemi K)]
  apply sum_ext (toSemi K); intro b
  apply sum_ext (toSemi K); intro a
  show ind K (Nat.beq (a * b) n) (K.mul (f a) (g b)) = ind K (Nat.beq (b * a) n) (K.mul (g b) (f a))
  rw [Nat.mul_comm a b, K.mul_comm]

theorem dconv_at_one (f g : Nat → R) : dconv K f g 1 = K.mul (f 1) (g 1) := by
  show sum (toSemi K) (fun d => K.mul (f d) (g (LibDivSum.cof 1 d))) (LibDivs.divs 1) = _
  rw [show LibDivs.divs 1 = [1] from by decide]
  show K.add (K.mul (f 1) (g (LibDivSum.cof 1 1))) K.zero = _
  rw [show LibDivSum.cof 1 1 = 1 from by decide]
  generalize f 1 = a; generalize g 1 = b; lib_ring

theorem dconv_at_prime (f g : Nat → R) {p : Nat} (hp : LibPrimePow.Prime p) :
    dconv K f g p = K.add (K.mul (f 1) (g p)) (K.mul (f p) (g 1)) := by
  have e := LibDirConvPow.dconv_pow K hp f g 1
  rw [LibDirMobius.pow1] at e
  rw [e]
  show K.add (K.mul (f (p ^ 0)) (g (p ^ 1))) (K.mul (f (p ^ (0 + 1))) (g (p ^ 0))) = _
  rw [show p ^ 0 = 1 from rfl, show (0 + 1 : Nat) = 1 from rfl, LibDirMobius.pow1]

end LibDirCommGen

#print axioms LibDirCommGen.dconv_comm_gen
#print axioms LibDirCommGen.dconv_at_one
#print axioms LibDirCommGen.dconv_at_prime
