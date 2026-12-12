/-
  ym/TailNN — T45, G56e-4b5 (b′): the tail of h is nonnegative once the differences of h are nonnegative and
  nonincreasing past σ+1 (h = q^{d²} for d ≥ 0.5/√s), and so the M-tail dominates the j = 0 tail:
      tl_bnd     c_d = h(d) − h(d+1) ≥ 0 nonincreasing for d ≥ σ+1  ⇒  0 ≤ T_σ,n(h) ≤ h(σ+1) − h(σ+2)
      tl_low     same hypotheses ⇒ T_σ,n+2(h) ≥ c_{σ+1} − c_{σ+2}
      tail_ge    S² ≤ M² (S = σ+1)  ⇒  T_σ,n(φ_S) ≤ T_σ,n(φ_M)
  Lean 4 core only, no axioms.
-/
import ym.TailLin
import ym.BooleBnd
import ym.BTail3

namespace TailNN

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem tl_bnd (h : Nat → R) (σ : Nat)
    (hdec : ∀ i, O.le (K.add (h (σ + (i + 1) + 1)) (K.neg (h (σ + (i + 1) + 2))))
      (K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2)))))
    (hnn : ∀ i, O.le K.zero (K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2))))) (n : Nat) :
    O.le K.zero (AltSplit.Tl K h σ n)
      ∧ O.le (AltSplit.Tl K h σ n) (K.add (h (σ + 0 + 1)) (K.neg (h (σ + 0 + 2)))) :=
  BooleBnd.alt_bnd K O (fun i => K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2)))) hdec hnn n

/-- two-term lower bound: T_σ,n+2(h) ≥ c_0 − c_1 -/
theorem tl_low (h : Nat → R) (σ : Nat)
    (hdec : ∀ i, O.le (K.add (h (σ + (i + 1) + 1)) (K.neg (h (σ + (i + 1) + 2))))
      (K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2)))))
    (hnn : ∀ i, O.le K.zero (K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2))))) (n : Nat) :
    O.le (K.add (K.add (h (σ + 0 + 1)) (K.neg (h (σ + 0 + 2))))
        (K.neg (K.add (h (σ + 1 + 1)) (K.neg (h (σ + 1 + 2))))))
      (AltSplit.Tl K h σ (n + 2)) := by
  have e : AltSplit.Tl K h σ (n + 2)
      = ThetaDup3.altT K (fun i => K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2)))) 0 (n + 2) :=
    BooleBnd.alt_eq K (fun i => K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2)))) (n + 2)
  rw [e]
  have b := (ThetaDup3.altT_bnd K O (fun i => K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2)))) hdec hnn n 2).1
  refine BTail3.le_add_nn K O _ _ _ ?_ b
  show K.add (K.add (K.add (h (σ + 0 + 1)) (K.neg (h (σ + 0 + 2))))
      (K.neg (K.add (h (σ + 1 + 1)) (K.neg (h (σ + 1 + 2))))))
      (ThetaDup3.altT K (fun i => K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2)))) 2 n)
    = K.add (K.add (h (σ + 0 + 1)) (K.neg (h (σ + 0 + 2))))
      (K.neg (K.add (K.add (h (σ + 1 + 1)) (K.neg (h (σ + 1 + 2))))
        (K.neg (ThetaDup3.altT K (fun i => K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2)))) 2 n))))
  generalize ThetaDup3.altT K (fun i => K.add (h (σ + i + 1)) (K.neg (h (σ + i + 2)))) 2 n = T
  lib_ring

theorem tail_ge (h : Nat → R) (m s : R) (σ n : Nat)
    (hms : O.le (K.mul s s) (K.mul m m)) (hT : O.le K.zero (AltSplit.Tl K h σ n)) :
    O.le (AltSplit.Tl K (TailLin.phi K h s) σ n) (AltSplit.Tl K (TailLin.phi K h m) σ n) := by
  have hd : O.le K.zero (K.add (K.mul m m) (K.neg (K.mul s s))) := BDom.subNN K O _ _ hms
  exact BTail3.le_add_nn K O _ _ _ (by rw [TailLin.tail_split K h m s σ n]; lib_ring) (O.mul_nonneg _ _ hd hT)

end TailNN

#print axioms TailNN.tl_bnd
#print axioms TailNN.tl_low
#print axioms TailNN.tail_ge
