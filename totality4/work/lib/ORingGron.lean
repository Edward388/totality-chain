/-
  lib/ORingGron.lean — T46 shared library, cycle 166: discrete Grönwall stated with the ORing order.

    gronwall_O       u(n+1) ≤ c u(n) + b, 0 ≤ c ⇒ u n ≤ cⁿ u₀ + b (1 + c + … + c^(n−1))
    gronwall_hom_O   the b = 0 version
  (directly in O.le for agent3 YM's iterated estimates (Lad5Cauchy style).)
  Lean 4 core only, no axioms.
-/
import lib.ORingBridge

namespace LibORGron
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem gronwall_O (u : Nat → R) (c b : R) (hc : O.le K.zero c)
    (hu : ∀ n, O.le (u (n + 1)) (K.add (K.mul c (u n)) b)) (n : Nat) :
    O.le (u n) (K.add (K.mul (LibRing.pw K c n) (u 0)) (K.mul b (gs K c n))) :=
  LibORB.toO K O (gronwall K (LibORB.posOf K O) u c b hc (fun n => LibORB.ofO K O (hu n)) n)

theorem gronwall_hom_O (u : Nat → R) (c : R) (hc : O.le K.zero c)
    (hu : ∀ n, O.le (u (n + 1)) (K.mul c (u n))) (n : Nat) : O.le (u n) (K.mul (LibRing.pw K c n) (u 0)) :=
  LibORB.toO K O (gronwall_hom K (LibORB.posOf K O) u c hc (fun n => LibORB.ofO K O (hu n)) n)

end LibORGron

#print axioms LibORGron.gronwall_O
#print axioms LibORGron.gronwall_hom_O
