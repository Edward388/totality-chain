/-
  ns/DyadicScaling.lean — T37 cycle 26: the exact scaling symmetry of the critical dyadic model.

  Lean 4 core plus NSChain (CRing, dyN). For c_{n+1} = 2c_n (c_n = 2ⁿ) and k_{n+1} = 2k_n
  (dissipation degree α = 1/2: k_n = 2ⁿ), the vector field of shell n+1,
      F_n(a) = −ν k_{n+1} a_{n+1} + c_n a_n² − c_{n+1} a_{n+1} a_{n+2},
  satisfies F_{n+1}(a) = 2 F_n(a ∘ succ): the shifted sequence b_n = a_{n+1} solves the same model with
  time dilated by 2, b_n(t) = a_{n+1}(t/2). Consequences (text): the amplitude sup_n |a_n| is the
  scale-invariant (critical) quantity, exactly the quantity of the small-data theorems
  (ns/DyadicHs.small_data, ns/DyadicSmallGlobal: every shell ≤ ν/3 resp. energy ≤ (ν/6)²); and the
  energy Σ a_n² is not invariant (it drops the first shell), i.e. supercritical, as in 3D NS.
    dyN_shift      dyN c a (n+1) = 2 · dyN c (a ∘ succ) n
    visc_shift     ν k_{n+2} a_{n+2} = 2 · ν k_{n+1} (a ∘ succ)_{n+1}
    field_shift    F_{n+1}(a) = 2 · F_n(a ∘ succ)
-/
import NSChain

namespace DyadicScaling
open DetChain NSChain

section Ring
variable {R : Type} (K : CRing R)

theorem dyN_shift (two : R) (c a : Nat → R) (hc : ∀ n, c (n + 1) = K.mul two (c n)) (n : Nat) :
    dyN K c a (n + 1) = K.mul two (dyN K c (fun i => a (i + 1)) n) := by
  unfold dyN
  rw [hc (n + 1), hc n, K.distrib, mul_neg' K, K.mul_assoc two, K.mul_assoc two]

def field (c k a : Nat → R) (nu : R) (n : Nat) : R :=
  K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (a (n + 1))))) (dyN K c a n)

theorem field_shift (two : R) (c k a : Nat → R) (nu : R)
    (hc : ∀ n, c (n + 1) = K.mul two (c n)) (hk : ∀ n, k (n + 1) = K.mul two (k n)) (n : Nat) :
    field K c k a nu (n + 1) = K.mul two (field K c k (fun i => a (i + 1)) nu n) := by
  unfold field
  rw [dyN_shift K two c a hc n, K.distrib, mul_neg' K, hk (n + 1)]
  show K.add (K.neg (K.mul nu (K.mul (K.mul two (k (n + 1))) (a (n + 1 + 1)))))
      (K.mul two (dyN K c (fun i => a (i + 1)) n)) =
    K.add (K.neg (K.mul two (K.mul nu (K.mul (k (n + 1)) (a (n + 1 + 1))))))
      (K.mul two (dyN K c (fun i => a (i + 1)) n))
  rw [K.mul_assoc two (k (n + 1)), ← K.mul_assoc nu two, K.mul_comm nu two, K.mul_assoc two nu]

end Ring

end DyadicScaling

#print axioms DyadicScaling.dyN_shift
#print axioms DyadicScaling.field_shift
