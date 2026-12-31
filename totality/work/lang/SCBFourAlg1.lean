/-
  lang/SCBFourAlg1 — SC_MAP step S11-B6, Fourier route, statement FourAlg of work/open/SCBFourExp.lean for g = 1
  (route 1 of the FourAlg attack plan: θ = c_1 of the Poincare divisor). On the exterior model of E × E (digit pairs
  [b, c], lang/SCBFourExp1), with the polarisation identification ι of the second factor (ι x' = y', ι y' = −x', on the
  coefficient tables: iotT), the class exp θ = e_[0,0] + e_[1,1] + e_[2,2] − e_[3,3] (lang/SCBFourExp1.expT) is
      exp θ = ι ( [E × E] + [Δ] − [O × E] − [E × O] − [O × O] )                                 (fouralg1)
  with [Δ] the diagonal class of lang/SCBExtDiag1 (θ = ι([Δ] − [O × E] − [E × O]) is the class of the Poincare
  divisor). Hence for any class Alg of coefficient tables closed under sums, negatives, pointwise equality and ι, and
  containing the five classes of the subvarieties E × E, Δ, O × E, E × O, O × O, exp θ lies in Alg (exp_alg1). This is
  a conditional statement (the generators in Alg are hypotheses, to be discharged by the cycle class map of S4) for
  g = 1 only; B6 stays open.
    fundT, pt1T, pt2T, ppT, iotT, fouralg1, exp_alg1
  Lean 4 core plus lang/SCBExtDiag1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtDiag1

namespace SCBFourAlg1

open DetChain LibRing SCBExtMul SCBFourExp1 SCBExtDiag1

section
variable {R : Type} (K : CRing R)

/-- the fundamental class [E × E] = e_[0,0]. -/
def fundT : Nat → Nat → R
  | 0, 0 => K.one
  | 0, 1 => K.zero
  | 0, 2 => K.zero
  | 0, 3 => K.zero
  | 0, _ + 4 => K.zero
  | 1, 0 => K.zero
  | 1, 1 => K.zero
  | 1, 2 => K.zero
  | 1, 3 => K.zero
  | 1, _ + 4 => K.zero
  | 2, 0 => K.zero
  | 2, 1 => K.zero
  | 2, 2 => K.zero
  | 2, 3 => K.zero
  | 2, _ + 4 => K.zero
  | 3, 0 => K.zero
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => K.zero
  | 3, _ + 4 => K.zero
  | _ + 4, _ => K.zero

/-- the class [O × E] = e_[3,0]. -/
def pt1T : Nat → Nat → R
  | 0, 0 => K.zero
  | 0, 1 => K.zero
  | 0, 2 => K.zero
  | 0, 3 => K.zero
  | 0, _ + 4 => K.zero
  | 1, 0 => K.zero
  | 1, 1 => K.zero
  | 1, 2 => K.zero
  | 1, 3 => K.zero
  | 1, _ + 4 => K.zero
  | 2, 0 => K.zero
  | 2, 1 => K.zero
  | 2, 2 => K.zero
  | 2, 3 => K.zero
  | 2, _ + 4 => K.zero
  | 3, 0 => K.one
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => K.zero
  | 3, _ + 4 => K.zero
  | _ + 4, _ => K.zero

/-- the class [E × O] = e_[0,3]. -/
def pt2T : Nat → Nat → R
  | 0, 0 => K.zero
  | 0, 1 => K.zero
  | 0, 2 => K.zero
  | 0, 3 => K.one
  | 0, _ + 4 => K.zero
  | 1, 0 => K.zero
  | 1, 1 => K.zero
  | 1, 2 => K.zero
  | 1, 3 => K.zero
  | 1, _ + 4 => K.zero
  | 2, 0 => K.zero
  | 2, 1 => K.zero
  | 2, 2 => K.zero
  | 2, 3 => K.zero
  | 2, _ + 4 => K.zero
  | 3, 0 => K.zero
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => K.zero
  | 3, _ + 4 => K.zero
  | _ + 4, _ => K.zero

/-- the class [O × O] = e_[3,3]. -/
def ppT : Nat → Nat → R
  | 0, 0 => K.zero
  | 0, 1 => K.zero
  | 0, 2 => K.zero
  | 0, 3 => K.zero
  | 0, _ + 4 => K.zero
  | 1, 0 => K.zero
  | 1, 1 => K.zero
  | 1, 2 => K.zero
  | 1, 3 => K.zero
  | 1, _ + 4 => K.zero
  | 2, 0 => K.zero
  | 2, 1 => K.zero
  | 2, 2 => K.zero
  | 2, 3 => K.zero
  | 2, _ + 4 => K.zero
  | 3, 0 => K.zero
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => K.one
  | 3, _ + 4 => K.zero
  | _ + 4, _ => K.zero

/-- the polarisation identification on the second factor: ι x' = y', ι y' = −x'. -/
def iotT (Z : Nat → Nat → R) (b : Nat) : Nat → R
  | 0 => Z b 0
  | 1 => K.neg (Z b 2)
  | 2 => Z b 1
  | 3 => Z b 3
  | n + 4 => Z b (n + 4)

/-- the combination [E × E] + [Δ] − [O × E] − [E × O] − [O × O]. -/
def combT (b c : Nat) : R :=
  K.add (K.add (K.add (K.add (fundT K b c) (dT K b c)) (K.neg (pt1T K b c))) (K.neg (pt2T K b c))) (K.neg (ppT K b c))

/-- **exp θ = ι([E × E] + [Δ] − [O × E] − [E × O] − [O × O]).** -/
theorem fouralg1 : ∀ b c, expT K b c = iotT K (combT K) b c
  | 0, 0 => by
    show K.one = (K.add (K.add (K.add (K.add K.one K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 0, 1 => by
    show K.zero = (K.neg (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero)))
    lib_ring
  | 0, 2 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 0, 3 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.one) (K.neg K.zero)) (K.neg K.one)) (K.neg K.zero))
    lib_ring
  | 0, _ + 4 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 1, 0 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 1, 1 => by
    show K.one = (K.neg (K.add (K.add (K.add (K.add K.zero (K.neg K.one)) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero)))
    lib_ring
  | 1, 2 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 1, 3 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 1, _ + 4 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 2, 0 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 2, 1 => by
    show K.zero = (K.neg (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero)))
    lib_ring
  | 2, 2 => by
    show K.one = (K.add (K.add (K.add (K.add K.zero K.one) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 2, 3 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 2, _ + 4 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 3, 0 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.one) (K.neg K.one)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 3, 1 => by
    show K.zero = (K.neg (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero)))
    lib_ring
  | 3, 2 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | 3, 3 => by
    show (K.neg K.one) = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.one))
    lib_ring
  | 3, _ + 4 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | _ + 4, 0 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | _ + 4, 1 => by
    show K.zero = (K.neg (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero)))
    lib_ring
  | _ + 4, 2 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | _ + 4, 3 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring
  | _ + 4, _ + 4 => by
    show K.zero = (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg K.zero)) (K.neg K.zero)) (K.neg K.zero))
    lib_ring

/-- **exp θ is in every ι-stable additive class containing the five subvariety classes (conditional, g = 1).** -/
theorem exp_alg1 (Alg : (Nat → Nat → R) → Prop)
    (hext : ∀ Z W : Nat → Nat → R, (∀ b c, Z b c = W b c) → Alg Z → Alg W)
    (hadd : ∀ Z W : Nat → Nat → R, Alg Z → Alg W → Alg (fun b c => K.add (Z b c) (W b c)))
    (hneg : ∀ Z : Nat → Nat → R, Alg Z → Alg (fun b c => K.neg (Z b c)))
    (hι : ∀ Z : Nat → Nat → R, Alg Z → Alg (iotT K Z))
    (h1 : Alg (fundT K)) (hD : Alg (dT K)) (hp1 : Alg (pt1T K)) (hp2 : Alg (pt2T K)) (hpp : Alg (ppT K)) :
    Alg (expT K) := by
  have hc : Alg (combT K) :=
    hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ h1 hD) (hneg _ hp1)) (hneg _ hp2)) (hneg _ hpp)
  exact hext (iotT K (combT K)) (expT K) (fun b c => (fouralg1 K b c).symm) (hι _ hc)

end

end SCBFourAlg1

#print axioms SCBFourAlg1.fundT
#print axioms SCBFourAlg1.pt1T
#print axioms SCBFourAlg1.pt2T
#print axioms SCBFourAlg1.ppT
#print axioms SCBFourAlg1.iotT
#print axioms SCBFourAlg1.combT
#print axioms SCBFourAlg1.fouralg1
#print axioms SCBFourAlg1.exp_alg1
