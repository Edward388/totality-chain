/-
  ym/ConjComp — T45, G35b-2 (step D2f, generic): if p₂ is invertible (p₂ w = 1), A = P·Cm(t, d)·P⁻¹ with
  P = (1, p₁; 0, p₂), P⁻¹ = (1, −p₁w; 0, w), t = p₁ + q₂, d = p₁q₂ − q₁p₂; hence (domain with n + 1 distinct points)
  T_n(A) = S_n(t, −d), the Chebyshev sum. Lean 4 core only, no axioms.
-/
import ym.ChebSum

namespace ConjComp

open DetChain LibRing LibSum Homog HomogId MatId MatTrace ChebSum

variable {R : Type} (K : CRing R)

def Pm (A : M2 R) : M2 R := ⟨K.one, A.p1, K.zero, A.p2⟩
def Qm (A : M2 R) (w : R) : M2 R := ⟨K.one, K.neg (K.mul A.p1 w), K.zero, w⟩
def tr (A : M2 R) : R := K.add A.p1 A.q2
def det (A : M2 R) : R := K.add (K.mul A.p1 A.q2) (K.neg (K.mul A.q1 A.p2))

theorem QP (A : M2 R) (w : R) (hw : K.mul A.p2 w = K.one) : comp K (Qm K A w) (Pm K A) = I2 K := by
  unfold comp Qm Pm I2; dsimp only
  have e1 : K.add (K.mul K.one A.p1) (K.mul (K.neg (K.mul A.p1 w)) A.p2) = K.add A.p1 (K.neg (K.mul A.p1 (K.mul A.p2 w))) := by lib_ring
  have e2 : K.add (K.mul K.zero A.p1) (K.mul w A.p2) = K.mul A.p2 w := by lib_ring
  rw [e1, e2, hw]
  congr 1 <;> lib_ring

theorem PCQ (A : M2 R) (w : R) (hw : K.mul A.p2 w = K.one) :
    comp K (comp K (Pm K A) (Cm K (tr K A) (det K A))) (Qm K A w) = A := by
  unfold comp Pm Cm Qm tr det; dsimp only
  cases A with
  | mk p1 q1 p2 q2 =>
    dsimp only at hw ⊢
    have e2 : ∀ X : R, X = K.add X (K.mul (K.add (K.mul p2 w) (K.neg K.one)) K.zero) := fun X => by lib_ring
    -- each entry: rewrite as (polynomial) + (p2 w − 1)·(…) and use hw
    have z : K.add (K.mul p2 w) (K.neg K.one) = K.zero := by rw [hw]; lib_ring
    congr 1
    · lib_ring
    · have : K.add (K.mul (K.add (K.mul K.one K.zero) (K.mul p1 K.one)) (K.neg (K.mul p1 w)))
          (K.mul (K.add (K.mul K.one (K.neg (K.add (K.mul p1 q2) (K.neg (K.mul q1 p2))))) (K.mul p1 (K.add p1 q2))) w)
          = K.add q1 (K.mul (K.add (K.mul p2 w) (K.neg K.one)) q1) := by lib_ring
      rw [this, z]; lib_ring
    · lib_ring
    · have : K.add (K.mul (K.add (K.mul K.zero K.zero) (K.mul p2 K.one)) (K.neg (K.mul p1 w)))
          (K.mul (K.add (K.mul K.zero (K.neg (K.add (K.mul p1 q2) (K.neg (K.mul q1 p2))))) (K.mul p2 (K.add p1 q2))) w)
          = K.add q2 (K.mul (K.add (K.mul p2 w) (K.neg K.one)) q2) := by lib_ring
      rw [this, z]; lib_ring

/-- **trace of A = Chebyshev sum** (p₂ invertible) -/
theorem T_cheb (n : Nat) (pts : List R) (hI : HomogId.IdThm K n pts)
    (A : M2 R) (w : R) (hw : K.mul A.p2 w = K.one) :
    T K A n = S K (tr K A) (K.neg (det K A)) n := by
  rw [← T_Cm K (tr K A) (det K A) n, ← T_conj K n pts hI (Cm K (tr K A) (det K A)) (Pm K A) (Qm K A w) (QP K A w hw),
    PCQ K A w hw]

end ConjComp

#print axioms ConjComp.QP
#print axioms ConjComp.PCQ
#print axioms ConjComp.T_cheb
