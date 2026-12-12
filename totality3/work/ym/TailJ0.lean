/-
  ym/TailJ0 — T45, G56e-4b5 (b′): the j = 0 tail (M = S = σ+1) as a Boole alternating sum.
  With G_e = −φ_S(σ+1+e) = (2Se + e²)h(σ+1+e)  (G_0 = 0):
      tl_dlt     T_σ,n(φ_S) = Alt_n(ΔG)
      tail_j0    T_σ,n(φ_S) = −(−1)^n G_n − 2·Alt_n(G)      (BooleAlt.two_alt with G_0 = 0)
  Lean 4 core only, no axioms.
-/
import ym.TailLin
import ym.BooleAlt

namespace TailJ0

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R)

/-- G_e = −φ_S(σ+1+e), S = σ+1 -/
def Gj (h : Nat → R) (σ e : Nat) : R := K.neg (TailLin.phi K h (cN K (σ + 1)) (σ + 1 + e))

theorem G0 (h : Nat → R) (σ : Nat) : Gj K h σ 0 = K.zero := by
  unfold Gj TailLin.phi
  show K.neg (K.mul (K.add (K.mul (cN K (σ + 1)) (cN K (σ + 1))) (K.neg (K.mul (cN K (σ + 1)) (cN K (σ + 1)))))
    (h (σ + 1))) = K.zero
  lib_ring

theorem tl_dlt (h : Nat → R) (σ : Nat) : ∀ n,
    AltSplit.Tl K (TailLin.phi K h (cN K (σ + 1))) σ n = BooleAlt.alt K (BooleAlt.dlt K (Gj K h σ)) n
  | 0 => rfl
  | n + 1 => by
    have ih := tl_dlt h σ n
    have e1 : σ + 1 + n = σ + n + 1 := Nat.add_right_comm σ 1 n
    have e2 : σ + 1 + (n + 1) = σ + n + 2 := by
      show σ + 1 + n + 1 = σ + n + 1 + 1
      rw [e1]
    show K.add (AltSplit.Tl K (TailLin.phi K h (cN K (σ + 1))) σ n)
        (K.mul (AltSplit.sgn K n) (K.add (TailLin.phi K h (cN K (σ + 1)) (σ + n + 1))
          (K.neg (TailLin.phi K h (cN K (σ + 1)) (σ + n + 2)))))
      = K.add (BooleAlt.alt K (BooleAlt.dlt K (Gj K h σ)) n)
          (K.mul (AltSplit.sgn K n) (K.add (K.neg (TailLin.phi K h (cN K (σ + 1)) (σ + 1 + (n + 1))))
            (K.neg (K.neg (TailLin.phi K h (cN K (σ + 1)) (σ + 1 + n))))))
    rw [ih, e1, e2]
    generalize TailLin.phi K h (cN K (σ + 1)) (σ + n + 1) = a
    generalize TailLin.phi K h (cN K (σ + 1)) (σ + n + 2) = b
    lib_ring

theorem tail_j0 (h : Nat → R) (σ n : Nat) :
    AltSplit.Tl K (TailLin.phi K h (cN K (σ + 1))) σ n
      = K.add (K.neg (K.mul (AltSplit.sgn K n) (Gj K h σ n)))
          (K.neg (K.mul (K.add K.one K.one) (BooleAlt.alt K (Gj K h σ) n))) := by
  rw [tl_dlt]
  have st := BooleAlt.two_alt K (Gj K h σ) n
  rw [G0] at st
  generalize BooleAlt.alt K (BooleAlt.dlt K (Gj K h σ)) n = A at st ⊢
  generalize BooleAlt.alt K (Gj K h σ) n = B at st ⊢
  generalize K.mul (AltSplit.sgn K n) (Gj K h σ n) = c at st ⊢
  have hz : K.add (K.mul (K.add K.one K.one) B) (K.neg (K.add (K.add K.zero (K.neg c)) (K.neg A))) = K.zero := by
    rw [st]; lib_ring
  have e : A = K.add (K.add (K.neg c) (K.neg (K.mul (K.add K.one K.one) B)))
      (K.add (K.mul (K.add K.one K.one) B) (K.neg (K.add (K.add K.zero (K.neg c)) (K.neg A)))) := by
    lib_ring
  rw [e, hz]
  lib_ring

end TailJ0

#print axioms TailJ0.G0
#print axioms TailJ0.tl_dlt
#print axioms TailJ0.tail_j0
