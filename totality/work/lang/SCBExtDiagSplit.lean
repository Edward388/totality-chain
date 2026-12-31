/-
  lang/SCBExtDiagSplit — SC_MAP step S11-B6 (Fourier route, path 3: graph classes) on the exterior model (g = 1). The
  Künneth components of the diagonal of an elliptic curve E are combinations of the classes of two subvarieties, the
  diagonal Δ and the graph Γ_(−1) of [−1] (lang/SCBExtDiag1.dT, lang/SCBExtGraphNeg1.gN):
      [Δ] − [Γ_(−1)] = 2 k,   k = y ⊗ x' − x ⊗ y'          (the H^1 ⊗ H^1 component)
      [Δ] + [Γ_(−1)] = 2 e,   e = x y ⊗ 1 + 1 ⊗ x' y'      (the H^2 ⊗ H^0 + H^0 ⊗ H^2 component, [pt × E] + [E × pt])
  entry by entry (kun_bc, 16 entries). So with 1/2 the H^1 ⊗ H^1 part of [Δ], the class that the principal polarization
  E ≅ Ê turns into the Poincaré class θ (lang/SCBFourTheta1), is the class (Δ − Γ_(−1))/2 of a rational algebraic cycle:
  path 3 of the B6 FourAlg attack plan (θ from graph classes), without the Poincaré bundle.
    kT, eT, kun_00, kun_01, kun_02, kun_03, kun_10, kun_11, kun_12, kun_13, kun_20, kun_21, kun_22, kun_23, kun_30, kun_31, kun_32, kun_33
  Lean 4 core plus lang/SCBExtGraphNeg1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtGraphNeg1

namespace SCBExtDiagSplit

open DetChain LibRing SCBExtDiag1 SCBExtGraphNeg1

section
variable {R : Type} (K : CRing R)

/-- the H^1 ⊗ H^1 component y ⊗ x' − x ⊗ y' of the diagonal. -/
def kT : Nat → Nat → R
  | 0, 0 => K.zero
  | 0, 1 => K.zero
  | 0, 2 => K.zero
  | 0, 3 => K.zero
  | 0, _ + 4 => K.zero
  | 1, 0 => K.zero
  | 1, 1 => K.zero
  | 1, 2 => (K.neg K.one)
  | 1, 3 => K.zero
  | 1, _ + 4 => K.zero
  | 2, 0 => K.zero
  | 2, 1 => K.one
  | 2, 2 => K.zero
  | 2, 3 => K.zero
  | 2, _ + 4 => K.zero
  | 3, 0 => K.zero
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => K.zero
  | 3, _ + 4 => K.zero
  | _ + 4, _ => K.zero

/-- the H^2 ⊗ H^0 + H^0 ⊗ H^2 component x y ⊗ 1 + 1 ⊗ x' y' of the diagonal. -/
def eT : Nat → Nat → R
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
  | 3, 0 => K.one
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => K.zero
  | 3, _ + 4 => K.zero
  | _ + 4, _ => K.zero

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [0, 0]. -/
theorem kun_00 : K.add (dT K 0 0) (K.neg (gN K 0 0)) = K.mul (K.add K.one K.one) (kT K 0 0) ∧
    K.add (dT K 0 0) (gN K 0 0) = K.mul (K.add K.one K.one) (eT K 0 0) := by
  show K.add K.zero (K.neg (K.mul K.zero K.one)) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero K.one) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [0, 1]. -/
theorem kun_01 : K.add (dT K 0 1) (K.neg (gN K 0 1)) = K.mul (K.add K.one K.one) (kT K 0 1) ∧
    K.add (dT K 0 1) (gN K 0 1) = K.mul (K.add K.one K.one) (eT K 0 1) := by
  show K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero (K.neg K.one)) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [0, 2]. -/
theorem kun_02 : K.add (dT K 0 2) (K.neg (gN K 0 2)) = K.mul (K.add K.one K.one) (kT K 0 2) ∧
    K.add (dT K 0 2) (gN K 0 2) = K.mul (K.add K.one K.one) (eT K 0 2) := by
  show K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero (K.neg K.one)) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [0, 3]. -/
theorem kun_03 : K.add (dT K 0 3) (K.neg (gN K 0 3)) = K.mul (K.add K.one K.one) (kT K 0 3) ∧
    K.add (dT K 0 3) (gN K 0 3) = K.mul (K.add K.one K.one) (eT K 0 3) := by
  show K.add K.one (K.neg (K.mul K.one K.one)) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.one (K.mul K.one K.one) = K.mul (K.add K.one K.one) K.one
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [1, 0]. -/
theorem kun_10 : K.add (dT K 1 0) (K.neg (gN K 1 0)) = K.mul (K.add K.one K.one) (kT K 1 0) ∧
    K.add (dT K 1 0) (gN K 1 0) = K.mul (K.add K.one K.one) (eT K 1 0) := by
  show K.add K.zero (K.neg (K.mul K.zero K.one)) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero K.one) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [1, 1]. -/
theorem kun_11 : K.add (dT K 1 1) (K.neg (gN K 1 1)) = K.mul (K.add K.one K.one) (kT K 1 1) ∧
    K.add (dT K 1 1) (gN K 1 1) = K.mul (K.add K.one K.one) (eT K 1 1) := by
  show K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero (K.neg K.one)) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [1, 2]. -/
theorem kun_12 : K.add (dT K 1 2) (K.neg (gN K 1 2)) = K.mul (K.add K.one K.one) (kT K 1 2) ∧
    K.add (dT K 1 2) (gN K 1 2) = K.mul (K.add K.one K.one) (eT K 1 2) := by
  show K.add (K.neg K.one) (K.neg (K.mul (K.neg K.one) (K.neg K.one))) = K.mul (K.add K.one K.one) (K.neg K.one) ∧ K.add (K.neg K.one) (K.mul (K.neg K.one) (K.neg K.one)) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [1, 3]. -/
theorem kun_13 : K.add (dT K 1 3) (K.neg (gN K 1 3)) = K.mul (K.add K.one K.one) (kT K 1 3) ∧
    K.add (dT K 1 3) (gN K 1 3) = K.mul (K.add K.one K.one) (eT K 1 3) := by
  show K.add K.zero (K.neg (K.mul K.zero K.one)) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero K.one) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [2, 0]. -/
theorem kun_20 : K.add (dT K 2 0) (K.neg (gN K 2 0)) = K.mul (K.add K.one K.one) (kT K 2 0) ∧
    K.add (dT K 2 0) (gN K 2 0) = K.mul (K.add K.one K.one) (eT K 2 0) := by
  show K.add K.zero (K.neg (K.mul K.zero K.one)) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero K.one) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [2, 1]. -/
theorem kun_21 : K.add (dT K 2 1) (K.neg (gN K 2 1)) = K.mul (K.add K.one K.one) (kT K 2 1) ∧
    K.add (dT K 2 1) (gN K 2 1) = K.mul (K.add K.one K.one) (eT K 2 1) := by
  show K.add K.one (K.neg (K.mul K.one (K.neg K.one))) = K.mul (K.add K.one K.one) K.one ∧ K.add K.one (K.mul K.one (K.neg K.one)) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [2, 2]. -/
theorem kun_22 : K.add (dT K 2 2) (K.neg (gN K 2 2)) = K.mul (K.add K.one K.one) (kT K 2 2) ∧
    K.add (dT K 2 2) (gN K 2 2) = K.mul (K.add K.one K.one) (eT K 2 2) := by
  show K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero (K.neg K.one)) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [2, 3]. -/
theorem kun_23 : K.add (dT K 2 3) (K.neg (gN K 2 3)) = K.mul (K.add K.one K.one) (kT K 2 3) ∧
    K.add (dT K 2 3) (gN K 2 3) = K.mul (K.add K.one K.one) (eT K 2 3) := by
  show K.add K.zero (K.neg (K.mul K.zero K.one)) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero K.one) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [3, 0]. -/
theorem kun_30 : K.add (dT K 3 0) (K.neg (gN K 3 0)) = K.mul (K.add K.one K.one) (kT K 3 0) ∧
    K.add (dT K 3 0) (gN K 3 0) = K.mul (K.add K.one K.one) (eT K 3 0) := by
  show K.add K.one (K.neg (K.mul K.one K.one)) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.one (K.mul K.one K.one) = K.mul (K.add K.one K.one) K.one
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [3, 1]. -/
theorem kun_31 : K.add (dT K 3 1) (K.neg (gN K 3 1)) = K.mul (K.add K.one K.one) (kT K 3 1) ∧
    K.add (dT K 3 1) (gN K 3 1) = K.mul (K.add K.one K.one) (eT K 3 1) := by
  show K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero (K.neg K.one)) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [3, 2]. -/
theorem kun_32 : K.add (dT K 3 2) (K.neg (gN K 3 2)) = K.mul (K.add K.one K.one) (kT K 3 2) ∧
    K.add (dT K 3 2) (gN K 3 2) = K.mul (K.add K.one K.one) (eT K 3 2) := by
  show K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero (K.neg K.one)) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

/-- [Δ] − [Γ_(−1)] = 2 k and [Δ] + [Γ_(−1)] = 2 e at [3, 3]. -/
theorem kun_33 : K.add (dT K 3 3) (K.neg (gN K 3 3)) = K.mul (K.add K.one K.one) (kT K 3 3) ∧
    K.add (dT K 3 3) (gN K 3 3) = K.mul (K.add K.one K.one) (eT K 3 3) := by
  show K.add K.zero (K.neg (K.mul K.zero K.one)) = K.mul (K.add K.one K.one) K.zero ∧ K.add K.zero (K.mul K.zero K.one) = K.mul (K.add K.one K.one) K.zero
  exact ⟨by lib_ring, by lib_ring⟩

end

end SCBExtDiagSplit

#print axioms SCBExtDiagSplit.kT
#print axioms SCBExtDiagSplit.eT
#print axioms SCBExtDiagSplit.kun_00
#print axioms SCBExtDiagSplit.kun_01
#print axioms SCBExtDiagSplit.kun_02
#print axioms SCBExtDiagSplit.kun_03
#print axioms SCBExtDiagSplit.kun_10
#print axioms SCBExtDiagSplit.kun_11
#print axioms SCBExtDiagSplit.kun_12
#print axioms SCBExtDiagSplit.kun_13
#print axioms SCBExtDiagSplit.kun_20
#print axioms SCBExtDiagSplit.kun_21
#print axioms SCBExtDiagSplit.kun_22
#print axioms SCBExtDiagSplit.kun_23
#print axioms SCBExtDiagSplit.kun_30
#print axioms SCBExtDiagSplit.kun_31
#print axioms SCBExtDiagSplit.kun_32
#print axioms SCBExtDiagSplit.kun_33
