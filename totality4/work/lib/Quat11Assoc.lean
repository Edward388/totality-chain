/-
  lib/Quat11Assoc.lean — T46 shared library (G2172, G2173, for agent1 T51/G4 Brandt matrix B(2)): in the order
  Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1; lib/QuadT), multiplying by a unit keeps the norm, and every element of
  norm 2 is a unit times 1 + j — so the norm-2 elements form one orbit (4 elements / 4 units), i.e. exactly one
  principal left ideal of norm 2 (agent1 E1b-ii: B₁₁(2) = 1).
    L11, cc             the CD data: involution of O11 and c = −1
    unit_norm           N(u) = 1 ⇒ N(ux) = N(x)          (any CD double, from qn_mul)
    uni                 the four units ±1, ±j
    two_assoc           en(a, b) + en(d, e) = 2 ⇒ ∃ u ∈ {±1, ±j}, (a + bθ) + (d + eθ)j = u (1 + j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadT
import lib.Quat11Box

namespace LibQuat11Assoc
open DetChain LibCDQuat LibQuadT LibQuat11Units LibQuat11Box

/-- **N(u) = 1 ⇒ N(ux) = N(x)** in any CD double. -/
theorem unit_norm {R : Type} {K : CRing R} (S : Inv K) (c : R) (hc : S.sg c = c) {u : R × R}
    (hu : qn S c u = K.one) (x : R × R) : qn S c (qm S c u x) = qn S c x := by
  rw [qn_mul S c hc, hu]; exact K.one_mul _

abbrev L11 := cjInv LibInt.intR 1 3
abbrev cc : Int × Int := ((-1 : Int), (0 : Int))

def oneJ : (Int × Int) × (Int × Int) := (((1 : Int), (0 : Int)), ((1 : Int), (0 : Int)))

/-- the four units ±1, ±j -/
def uni : List ((Int × Int) × (Int × Int)) :=
  [(((1 : Int), (0 : Int)), ((0 : Int), (0 : Int))), (((-1 : Int), (0 : Int)), ((0 : Int), (0 : Int))),
   (((0 : Int), (0 : Int)), ((1 : Int), (0 : Int))), (((0 : Int), (0 : Int)), ((-1 : Int), (0 : Int)))]

/-- the units have norm 1 -/
theorem uni_norm : ∀ u, u ∈ uni → qn L11 cc u = O11.one := by
  intro u hu
  cases hu with
  | head => decide
  | tail _ h => cases h with
    | head => decide
    | tail _ h => cases h with
      | head => decide
      | tail _ h => cases h with
        | head => decide
        | tail _ h => nomatch h

/-- **Every element of norm 2 is a unit times 1 + j.** -/
theorem two_assoc {a b d e : Int} (h : en a b + en d e = 2) :
    ∃ u, u ∈ uni ∧ ((a, b), (d, e)) = qm L11 cc u oneJ := by
  obtain ⟨b0, e0, ha, hd⟩ := en_two h
  rw [b0, e0]
  cases ha with
  | inl a1 => cases hd with
    | inl d1 => rw [a1, d1]; exact ⟨_, List.Mem.head _, by decide⟩
    | inr d1 => rw [a1, d1]; exact ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), by decide⟩
  | inr a1 => cases hd with
    | inl d1 => rw [a1, d1]; exact ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), by decide⟩
    | inr d1 => rw [a1, d1]; exact ⟨_, List.Mem.tail _ (List.Mem.head _), by decide⟩

end LibQuat11Assoc

#print axioms LibQuat11Assoc.unit_norm
#print axioms LibQuat11Assoc.uni_norm
#print axioms LibQuat11Assoc.two_assoc
