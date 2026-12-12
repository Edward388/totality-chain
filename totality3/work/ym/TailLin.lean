/-
  ym/TailLin — T45, G56e-4b5 (b′): the alternating tail T_σ,n(f) of AltSplit is linear in f, so with
  φ_M(d) = (M² − d²)h(d) and S = σ+1,
      tail_split   T_σ,n(φ_M) = (M² − S²)·T_σ,n(h) + T_σ,n(φ_S)
  (the M-dependence of the tail is one nonnegative multiple of the tail of h, plus the j = 0 tail).
  Lean 4 core only, no axioms.
-/
import ym.AltSplit

namespace TailLin

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R)

/-- φ_m(d) = (m² − d²)·h(d) -/
def phi (h : Nat → R) (m : R) (d : Nat) : R := K.mul (K.add (K.mul m m) (K.neg (K.mul (cN K d) (cN K d)))) (h d)

theorem Tl_lin (f g : Nat → R) (a : R) (σ : Nat) : ∀ n,
    AltSplit.Tl K (fun d => K.add (K.mul a (f d)) (g d)) σ n = K.add (K.mul a (AltSplit.Tl K f σ n)) (AltSplit.Tl K g σ n)
  | 0 => by
    show K.zero = K.add (K.mul a K.zero) K.zero
    lib_ring
  | n + 1 => by
    have ih := Tl_lin f g a σ n
    show K.add (AltSplit.Tl K (fun d => K.add (K.mul a (f d)) (g d)) σ n)
        (K.mul (AltSplit.sgn K n) (K.add (K.add (K.mul a (f (σ + n + 1))) (g (σ + n + 1)))
          (K.neg (K.add (K.mul a (f (σ + n + 2))) (g (σ + n + 2))))))
      = K.add (K.mul a (K.add (AltSplit.Tl K f σ n) (K.mul (AltSplit.sgn K n) (K.add (f (σ + n + 1)) (K.neg (f (σ + n + 2)))))))
          (K.add (AltSplit.Tl K g σ n) (K.mul (AltSplit.sgn K n) (K.add (g (σ + n + 1)) (K.neg (g (σ + n + 2))))))
    rw [ih]
    generalize AltSplit.Tl K f σ n = A
    generalize AltSplit.Tl K g σ n = B
    generalize AltSplit.sgn K n = t
    lib_ring

theorem Tl_ext (f g : Nat → R) (hfg : ∀ d, f d = g d) (σ : Nat) : ∀ n, AltSplit.Tl K f σ n = AltSplit.Tl K g σ n
  | 0 => rfl
  | n + 1 => by
    show K.add (AltSplit.Tl K f σ n) (K.mul (AltSplit.sgn K n) (K.add (f (σ + n + 1)) (K.neg (f (σ + n + 2)))))
      = K.add (AltSplit.Tl K g σ n) (K.mul (AltSplit.sgn K n) (K.add (g (σ + n + 1)) (K.neg (g (σ + n + 2)))))
    rw [Tl_ext f g hfg σ n, hfg, hfg]

theorem tail_split (h : Nat → R) (m s : R) (σ n : Nat) :
    AltSplit.Tl K (phi K h m) σ n
      = K.add (K.mul (K.add (K.mul m m) (K.neg (K.mul s s))) (AltSplit.Tl K h σ n)) (AltSplit.Tl K (phi K h s) σ n) := by
  rw [← Tl_lin]
  exact Tl_ext K _ _ (fun d => by unfold phi; lib_ring) σ n

end TailLin

#print axioms TailLin.Tl_lin
#print axioms TailLin.Tl_ext
#print axioms TailLin.tail_split
