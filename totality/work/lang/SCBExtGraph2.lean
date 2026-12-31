/-
  lang/SCBExtGraph2 — SC_MAP step S11-B6 (Vandermonde route: Künneth projectors from graphs of multiplication) on the
  exterior model of an elliptic curve E (g = 1, digits 0, 1, 2, 3 of degrees 0, 1, 1, 2). The graph Γ_m of [m] has
  Künneth table [Δ]_(b c) m^(deg c) (Γ_(−1): lang/SCBExtGraphNeg1.gN; Γ_2: g2 here), acting on H^i by m^i. Solving the
  Vandermonde system for m = 1, −1, 2 gives, entry by entry (proj_bc, 16 entries),
      6 π_2 = 2 [Γ_2] − 2 ([Δ] − [Γ_(−1)]) − ([Δ] + [Γ_(−1)])
      6 π_0 = 4 ([Δ] + [Γ_(−1)]) + 2 ([Δ] − [Γ_(−1)]) − 2 [Γ_2]
  with π_2 = 1 ⊗ x' y' (p2T) and π_0 = x y ⊗ 1 (p0T), while 2 π_1 = [Δ] − [Γ_(−1)] is lang/SCBExtDiagSplit. So with
  1/6 every Künneth projector of E is a rational combination of graph classes of the endomorphisms 1, −1, 2. Exterior
  model only (the graph classes still have to come from the cycle class map of S4); B6 stays open.
    w2, g2, p2T, p0T, proj_00, proj_01, proj_02, proj_03, proj_10, proj_11, proj_12, proj_13, proj_20, proj_21, proj_22, proj_23, proj_30, proj_31, proj_32, proj_33
  Lean 4 core plus lang/SCBExtGraphNeg1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtGraphNeg1

namespace SCBExtGraph2

open DetChain LibRing SCBExtDiag1 SCBExtGraphNeg1

section
variable {R : Type} (K : CRing R)

/-- 2^(deg c) on the digits 0, 1, 2, 3. -/
def w2 : Nat → R
  | 0 => K.one
  | 1 => (K.add K.one K.one)
  | 2 => (K.add K.one K.one)
  | _ + 3 => (K.add (K.add K.one K.one) (K.add K.one K.one))

/-- the Künneth table of the graph of [2]. -/
def g2 (b c : Nat) : R := K.mul (dT K b c) (w2 K c)

/-- the Künneth projector π_2 = 1 ⊗ x′ y′. -/
def p2T : Nat → Nat → R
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

/-- the Künneth projector π_0 = x y ⊗ 1. -/
def p0T : Nat → Nat → R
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

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [0, 0]. -/
theorem proj_00 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 0 0) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 0 0)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 0 0) (K.neg (gN K 0 0)))))) (K.neg (K.add (dT K 0 0) (gN K 0 0))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 0 0) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 0 0) (gN K 0 0))) (K.mul (K.add K.one K.one) (K.add (dT K 0 0) (K.neg (gN K 0 0))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 0 0))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero K.one)) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one)))))) (K.neg (K.add K.zero (K.mul K.zero K.one))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero K.one))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero K.one)))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [0, 1]. -/
theorem proj_01 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 0 1) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 0 1)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 0 1) (K.neg (gN K 0 1)))))) (K.neg (K.add (dT K 0 1) (gN K 0 1))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 0 1) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 0 1) (gN K 0 1))) (K.mul (K.add K.one K.one) (K.add (dT K 0 1) (K.neg (gN K 0 1))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 0 1))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))))))) (K.neg (K.add K.zero (K.mul K.zero (K.neg K.one)))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero (K.neg K.one)))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [0, 2]. -/
theorem proj_02 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 0 2) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 0 2)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 0 2) (K.neg (gN K 0 2)))))) (K.neg (K.add (dT K 0 2) (gN K 0 2))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 0 2) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 0 2) (gN K 0 2))) (K.mul (K.add K.one K.one) (K.add (dT K 0 2) (K.neg (gN K 0 2))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 0 2))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))))))) (K.neg (K.add K.zero (K.mul K.zero (K.neg K.one)))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero (K.neg K.one)))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [0, 3]. -/
theorem proj_03 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 0 3) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 0 3)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 0 3) (K.neg (gN K 0 3)))))) (K.neg (K.add (dT K 0 3) (gN K 0 3))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 0 3) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 0 3) (gN K 0 3))) (K.mul (K.add K.one K.one) (K.add (dT K 0 3) (K.neg (gN K 0 3))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 0 3))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.one = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.one (K.add (K.add K.one K.one) (K.add K.one K.one)))) (K.neg (K.mul (K.add K.one K.one) (K.add K.one (K.neg (K.mul K.one K.one)))))) (K.neg (K.add K.one (K.mul K.one K.one))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one (K.mul K.one K.one))) (K.mul (K.add K.one K.one) (K.add K.one (K.neg (K.mul K.one K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.one (K.add (K.add K.one K.one) (K.add K.one K.one)))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [1, 0]. -/
theorem proj_10 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 1 0) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 1 0)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 1 0) (K.neg (gN K 1 0)))))) (K.neg (K.add (dT K 1 0) (gN K 1 0))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 1 0) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 1 0) (gN K 1 0))) (K.mul (K.add K.one K.one) (K.add (dT K 1 0) (K.neg (gN K 1 0))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 1 0))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero K.one)) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one)))))) (K.neg (K.add K.zero (K.mul K.zero K.one))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero K.one))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero K.one)))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [1, 1]. -/
theorem proj_11 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 1 1) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 1 1)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 1 1) (K.neg (gN K 1 1)))))) (K.neg (K.add (dT K 1 1) (gN K 1 1))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 1 1) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 1 1) (gN K 1 1))) (K.mul (K.add K.one K.one) (K.add (dT K 1 1) (K.neg (gN K 1 1))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 1 1))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))))))) (K.neg (K.add K.zero (K.mul K.zero (K.neg K.one)))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero (K.neg K.one)))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [1, 2]. -/
theorem proj_12 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 1 2) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 1 2)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 1 2) (K.neg (gN K 1 2)))))) (K.neg (K.add (dT K 1 2) (gN K 1 2))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 1 2) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 1 2) (gN K 1 2))) (K.mul (K.add K.one K.one) (K.add (dT K 1 2) (K.neg (gN K 1 2))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 1 2))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul (K.neg K.one) (K.add K.one K.one))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.neg K.one) (K.neg (K.mul (K.neg K.one) (K.neg K.one))))))) (K.neg (K.add (K.neg K.one) (K.mul (K.neg K.one) (K.neg K.one)))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.neg K.one) (K.mul (K.neg K.one) (K.neg K.one)))) (K.mul (K.add K.one K.one) (K.add (K.neg K.one) (K.neg (K.mul (K.neg K.one) (K.neg K.one)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.neg K.one) (K.add K.one K.one))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [1, 3]. -/
theorem proj_13 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 1 3) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 1 3)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 1 3) (K.neg (gN K 1 3)))))) (K.neg (K.add (dT K 1 3) (gN K 1 3))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 1 3) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 1 3) (gN K 1 3))) (K.mul (K.add K.one K.one) (K.add (dT K 1 3) (K.neg (gN K 1 3))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 1 3))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)))) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one)))))) (K.neg (K.add K.zero (K.mul K.zero K.one))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero K.one))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [2, 0]. -/
theorem proj_20 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 2 0) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 2 0)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 2 0) (K.neg (gN K 2 0)))))) (K.neg (K.add (dT K 2 0) (gN K 2 0))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 2 0) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 2 0) (gN K 2 0))) (K.mul (K.add K.one K.one) (K.add (dT K 2 0) (K.neg (gN K 2 0))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 2 0))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero K.one)) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one)))))) (K.neg (K.add K.zero (K.mul K.zero K.one))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero K.one))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero K.one)))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [2, 1]. -/
theorem proj_21 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 2 1) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 2 1)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 2 1) (K.neg (gN K 2 1)))))) (K.neg (K.add (dT K 2 1) (gN K 2 1))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 2 1) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 2 1) (gN K 2 1))) (K.mul (K.add K.one K.one) (K.add (dT K 2 1) (K.neg (gN K 2 1))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 2 1))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.one (K.add K.one K.one))) (K.neg (K.mul (K.add K.one K.one) (K.add K.one (K.neg (K.mul K.one (K.neg K.one))))))) (K.neg (K.add K.one (K.mul K.one (K.neg K.one)))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one (K.mul K.one (K.neg K.one)))) (K.mul (K.add K.one K.one) (K.add K.one (K.neg (K.mul K.one (K.neg K.one)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.one (K.add K.one K.one))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [2, 2]. -/
theorem proj_22 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 2 2) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 2 2)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 2 2) (K.neg (gN K 2 2)))))) (K.neg (K.add (dT K 2 2) (gN K 2 2))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 2 2) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 2 2) (gN K 2 2))) (K.mul (K.add K.one K.one) (K.add (dT K 2 2) (K.neg (gN K 2 2))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 2 2))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))))))) (K.neg (K.add K.zero (K.mul K.zero (K.neg K.one)))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero (K.neg K.one)))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [2, 3]. -/
theorem proj_23 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 2 3) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 2 3)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 2 3) (K.neg (gN K 2 3)))))) (K.neg (K.add (dT K 2 3) (gN K 2 3))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 2 3) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 2 3) (gN K 2 3))) (K.mul (K.add K.one K.one) (K.add (dT K 2 3) (K.neg (gN K 2 3))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 2 3))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)))) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one)))))) (K.neg (K.add K.zero (K.mul K.zero K.one))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero K.one))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [3, 0]. -/
theorem proj_30 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 3 0) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 3 0)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 3 0) (K.neg (gN K 3 0)))))) (K.neg (K.add (dT K 3 0) (gN K 3 0))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 3 0) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 3 0) (gN K 3 0))) (K.mul (K.add K.one K.one) (K.add (dT K 3 0) (K.neg (gN K 3 0))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 3 0))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.one K.one)) (K.neg (K.mul (K.add K.one K.one) (K.add K.one (K.neg (K.mul K.one K.one)))))) (K.neg (K.add K.one (K.mul K.one K.one))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.one = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one (K.mul K.one K.one))) (K.mul (K.add K.one K.one) (K.add K.one (K.neg (K.mul K.one K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.one K.one)))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [3, 1]. -/
theorem proj_31 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 3 1) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 3 1)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 3 1) (K.neg (gN K 3 1)))))) (K.neg (K.add (dT K 3 1) (gN K 3 1))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 3 1) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 3 1) (gN K 3 1))) (K.mul (K.add K.one K.one) (K.add (dT K 3 1) (K.neg (gN K 3 1))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 3 1))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))))))) (K.neg (K.add K.zero (K.mul K.zero (K.neg K.one)))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero (K.neg K.one)))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [3, 2]. -/
theorem proj_32 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 3 2) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 3 2)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 3 2) (K.neg (gN K 3 2)))))) (K.neg (K.add (dT K 3 2) (gN K 3 2))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 3 2) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 3 2) (gN K 3 2))) (K.mul (K.add K.one K.one) (K.add (dT K 3 2) (K.neg (gN K 3 2))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 3 2))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one))))))) (K.neg (K.add K.zero (K.mul K.zero (K.neg K.one)))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero (K.neg K.one)))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero (K.neg K.one)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero (K.add K.one K.one))))
  exact ⟨by lib_ring, by lib_ring⟩

/-- the Künneth projectors π_2, π_0 from the graphs of [1], [−1], [2] at [3, 3]. -/
theorem proj_33 : K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p2T K 3 3) = K.add (K.add (K.mul (K.add K.one K.one) (g2 K 3 3)) (K.neg (K.mul (K.add K.one K.one) (K.add (dT K 3 3) (K.neg (gN K 3 3)))))) (K.neg (K.add (dT K 3 3) (gN K 3 3))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (p0T K 3 3) = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (dT K 3 3) (gN K 3 3))) (K.mul (K.add K.one K.one) (K.add (dT K 3 3) (K.neg (gN K 3 3))))) (K.neg (K.mul (K.add K.one K.one) (g2 K 3 3))) := by
  show K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add K.one K.one) (K.mul K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)))) (K.neg (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one)))))) (K.neg (K.add K.zero (K.mul K.zero K.one))) ∧
    K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) K.zero = K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.zero (K.mul K.zero K.one))) (K.mul (K.add K.one K.one) (K.add K.zero (K.neg (K.mul K.zero K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)))))
  exact ⟨by lib_ring, by lib_ring⟩

end

end SCBExtGraph2

#print axioms SCBExtGraph2.w2
#print axioms SCBExtGraph2.g2
#print axioms SCBExtGraph2.p2T
#print axioms SCBExtGraph2.p0T
#print axioms SCBExtGraph2.proj_00
#print axioms SCBExtGraph2.proj_01
#print axioms SCBExtGraph2.proj_02
#print axioms SCBExtGraph2.proj_03
#print axioms SCBExtGraph2.proj_10
#print axioms SCBExtGraph2.proj_11
#print axioms SCBExtGraph2.proj_12
#print axioms SCBExtGraph2.proj_13
#print axioms SCBExtGraph2.proj_20
#print axioms SCBExtGraph2.proj_21
#print axioms SCBExtGraph2.proj_22
#print axioms SCBExtGraph2.proj_23
#print axioms SCBExtGraph2.proj_30
#print axioms SCBExtGraph2.proj_31
#print axioms SCBExtGraph2.proj_32
#print axioms SCBExtGraph2.proj_33
