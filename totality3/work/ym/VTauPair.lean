/-
  ym/VTauPair — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e1): the truncated alternating tail
      τ_a = 2·Alt_{N+1}(k ↦ f(a + k)) − f(a)     (= f(a) − 2f(a+1) + 2f(a+2) − … ± 2f(a+N))
  satisfies the neighbour identity
      tau_pair   τ_a + τ_{a+1} = f(a) − f(a+1) + 2(−1)^N f(a + N + 1).
      alt_ext    pointwise equal sequences have equal alternating sums (no funext)
      alt_shift  Alt_{n+1}(g) = g 0 − Alt_n(k ↦ g(k+1))
  Lean 4 core only, no axioms.
-/
import ym.BooleAlt
import ym.VSum

namespace VTauPair

open YMChain LinkIntegral QBinom

variable {R : Type} (K : DetChain.CRing R)

theorem alt_shift (g : Nat → R) (n : Nat) :
    BooleAlt.alt K g (n + 1) = K.add (g 0) (K.neg (BooleAlt.alt K (fun k => g (k + 1)) n)) := by
  unfold BooleAlt.alt
  rw [QBinom.sumN_shift K _ n]
  have e : sumN K (fun k => K.mul (AltSplit.sgn K (k + 1)) (g (k + 1))) n
      = sumN K (fun k => K.neg (K.mul (AltSplit.sgn K k) (g (k + 1)))) n :=
    QBinom.sumN_ext K _ _ (fun k => by rw [AltSplit.sgn_succ]; generalize AltSplit.sgn K k = t; lib_ring) n
  rw [e, VSum.neg_sum K _ n]
  show K.add (K.mul K.one (g 0)) _ = _
  generalize sumN K (fun k => K.mul (AltSplit.sgn K k) (g (k + 1))) n = A
  lib_ring

theorem alt_ext (g h : Nat → R) (hgh : ∀ k, g k = h k) (n : Nat) : BooleAlt.alt K g n = BooleAlt.alt K h n :=
  QBinom.sumN_ext K _ _ (fun k => by show K.mul (AltSplit.sgn K k) (g k) = K.mul (AltSplit.sgn K k) (h k); rw [hgh k]) n

/-- the truncated tail τ_a -/
def tau (f : Nat → R) (a N : Nat) : R :=
  K.add (K.add (BooleAlt.alt K (fun k => f (a + k)) (N + 1)) (BooleAlt.alt K (fun k => f (a + k)) (N + 1))) (K.neg (f a))

theorem tau_pair (f : Nat → R) (a N : Nat) :
    K.add (tau K f a N) (tau K f (a + 1) N)
      = K.add (K.add (f a) (K.neg (f (a + 1)))) (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K N) (f (a + (N + 1))))) := by
  have s1 := alt_shift K (fun k => f (a + k)) (N + 1)
  have s2 : BooleAlt.alt K (fun k => f (a + k)) (N + 1 + 1)
      = K.add (BooleAlt.alt K (fun k => f (a + k)) (N + 1)) (K.mul (AltSplit.sgn K (N + 1)) (f (a + (N + 1)))) := rfl
  have e1 : BooleAlt.alt K (fun k => f (a + (k + 1))) (N + 1) = BooleAlt.alt K (fun k => f (a + 1 + k)) (N + 1) :=
    alt_ext K _ _ (fun k => by show f (a + (k + 1)) = f (a + 1 + k); rw [show a + (k + 1) = a + 1 + k by lib_nat]) (N + 1)
  have g0 : f (a + 0) = f a := rfl
  have s : K.add (BooleAlt.alt K (fun k => f (a + k)) (N + 1)) (K.mul (K.neg (AltSplit.sgn K N)) (f (a + (N + 1))))
      = K.add (f a) (K.neg (BooleAlt.alt K (fun k => f (a + 1 + k)) (N + 1))) := by
    rw [← AltSplit.sgn_succ, ← s2, ← e1, ← g0]
    exact s1
  unfold tau
  have key : K.add (K.add (K.add (BooleAlt.alt K (fun k => f (a + k)) (N + 1)) (BooleAlt.alt K (fun k => f (a + k)) (N + 1))) (K.neg (f a)))
        (K.add (K.add (BooleAlt.alt K (fun k => f (a + 1 + k)) (N + 1)) (BooleAlt.alt K (fun k => f (a + 1 + k)) (N + 1))) (K.neg (f (a + 1))))
      = K.add (K.add (K.add (f a) (K.neg (f (a + 1)))) (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K N) (f (a + (N + 1))))))
          (K.mul (K.add K.one K.one)
            (K.add (K.add (BooleAlt.alt K (fun k => f (a + k)) (N + 1)) (K.mul (K.neg (AltSplit.sgn K N)) (f (a + (N + 1)))))
              (K.neg (K.add (f a) (K.neg (BooleAlt.alt K (fun k => f (a + 1 + k)) (N + 1))))))) := by
    lib_ring
  rw [key, s]
  lib_ring

end VTauPair

#print axioms VTauPair.alt_shift
#print axioms VTauPair.alt_ext
#print axioms VTauPair.tau_pair
