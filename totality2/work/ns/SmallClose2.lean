/-
  ns/SmallClose2.lean — T37 goal G795-C3 (small data): the window closeness of two runs with the two rate inputs taken
  from different runs, as in ForcedDiffStep (Z′ the enstrophy of one run, A₂ the H² norm of the other): EZ bounds the
  enstrophy time sum of the first run (e.g. DissipEZ.ez_run), the second run has small data (SmallClose.small_ea).
    small_close2   Q_n·(1 − c′) ≤ Q_0 + n·h·Sb,  c′ = iν(p·EZ + q·(hA₂(0) + iν²(νZ₂(0) + Q₂(0)))),  whenever 1 − c′ ≥ 0
  Lean 4 core plus ns/SmallClose.
-/
import ns.SmallClose

namespace SmallClose2
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall EnstGlobal GronwallSrc GoodGron GoodSum
  RateSum H2Small SmallClose

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **Small-data closeness, two runs**: the enstrophy input from one run, the H² input from a small-data run. -/
theorem small_close2 (ν iν h Sb p q c EZ : R) (Z A Z' Z₂ A₂ β S : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero)
    (hνi : K.mul ν iν = K.one) (hiν : O.nn iν) (hh : O.nn h) (hp : O.nn p) (hq : O.nn q) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hZ' : ∀ t, O.nn (Z' t))
    (hZ₂ : ∀ t, O.nn (Z₂ t)) (hA₂ : ∀ t, O.nn (A₂ t))
    (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (hS : ∀ t, Le K O.toCone (S t) Sb) (hSb : O.nn Sb)
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (K.add (K.mul p (Z' t)) (K.mul q (A₂ t))) (Z t))
        (K.mul (β t) (A t))))) (K.mul h (S t))))
    (step₂ : ∀ t, Le K O.toCone (Q K ν h Z₂ A₂ (t + 1))
      (K.add (K.mul ν (Z₂ t)) (K.mul (K.mul h c) (K.mul (A₂ t) (Z₂ t)))))
    (small2 : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z₂ A₂ 0)) (K.mul ν (K.mul ν ν)))
    (n : Nat) (hEZ : Le K O.toCone (xs K (fun t => K.mul h (Z' t)) n) EZ)
    (hc' : O.nn (K.add K.one (K.neg (K.mul iν (K.add (K.mul p EZ) (K.mul q
      (K.add (K.mul h (A₂ 0)) (K.mul (K.mul iν iν) (K.add (K.mul ν (Z₂ 0)) (Q K ν h Z₂ A₂ 0)))))))))) :
    Le K O.toCone (K.mul (Q K ν h Z A n) (K.add K.one (K.neg (K.mul iν (K.add (K.mul p EZ) (K.mul q
      (K.add (K.mul h (A₂ 0)) (K.mul (K.mul iν iν) (K.add (K.mul ν (Z₂ 0)) (Q K ν h Z₂ A₂ 0))))))))))
      (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb))) :=
  gron_window K O ν iν h Sb p q EZ _ Z A Z' A₂ β S hν hν0 hνi hiν hh hp hq hZ hA hZ' hA₂ hβ hS hSb step n hEZ
    (small_ea K O ν iν h c Z₂ A₂ hν hν0 hνi hiν hh hc hZ₂ hA₂ step₂ small2 n) hc'

end Gen
end SmallClose2

#print axioms SmallClose2.small_close2
