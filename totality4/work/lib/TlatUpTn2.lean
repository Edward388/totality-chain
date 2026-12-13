/-
  lib/TlatUpTn2.lean — T46 shared library, second part of U_p T_n = T_n U_p: both sides as sums over pairs
  (x, b) of a determinant-(n+1) triple x = (A, B, D) and b < p of an upper-triangular matrix
  [[A, β], [0, p D]] (lib/TlatUpTn):
    up_tlat_pairs    U_p (T_n f) = Σ_{(x, b)} [x valid] f([[A, A b + p B], [0, p D]] ·)
    tlat_up_pairs    T_n (U_p f) = Σ_{(x, b)} [x valid] f([[A, B + b D], [0, p D]] ·)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpTn

namespace LibTlatUpTn2
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibHeckeAct LibHeckeSum LibHeckeBox
  LibTlatUp LibTlatUpTn LibLegSum

/-- Corner of U_x U_b: A b + p B. -/
def betaL (P : Nat) (t : (Nat × Nat × Nat) × Nat) : Int :=
  Z.add (Z.mul (t.1.1 : Int) (t.2 : Int)) (Z.mul (P : Int) (t.1.2.1 : Int))

/-- Corner of U_b U_x: B + b D. -/
def betaR (t : (Nat × Nat × Nat) × Nat) : Int := Z.add (t.1.2.1 : Int) (Z.mul (t.2 : Int) (t.1.2.2 : Int))

section
variable {V : Type} (K : CRing V)

def gL (n q : Nat) (f : V × V → V) (ω : V × V) (t : (Nat × Nat × Nat) × Nat) : V :=
  K.mul (indK (toSemi K) (validB n t.1)) (f (actC K (T3 t.1.1 (betaL (q + 2) t) ((q + 2) * t.1.2.2)) ω))

def hR (n q : Nat) (f : V × V → V) (ω : V × V) (t : (Nat × Nat × Nat) × Nat) : V :=
  K.mul (indK (toSemi K) (validB n t.1)) (f (actC K (T3 t.1.1 (betaR t) ((q + 2) * t.1.2.2)) ω))

theorem up_tlat_pairs (n q : Nat) (f : V × V → V) (ω : V × V) :
    Up K q (Tlat K n f) ω = sum (toSemi K) (gL K n q f ω) (pairL (box (n + 2)) (rng (q + 2))) := by
  rw [sum_pairL]
  unfold Up Tlat
  refine (sum_swap (toSemi K) _ _ _).trans (sum_ext (toSemi K) _ _ (fun x => sum_ext (toSemi K) _ _ (fun b => ?_) _) _)
  obtain ⟨A, B, D⟩ := x
  show K.mul _ (f (actC K (U A B D) (actC K (U 1 b (q + 2)) ω))) = K.mul _ (f (actC K (T3 A _ ((q + 2) * D)) ω))
  rw [← actC_mul, mat_xb]; rfl

theorem tlat_up_pairs (n q : Nat) (f : V × V → V) (ω : V × V) :
    Tlat K n (Up K q f) ω = sum (toSemi K) (hR K n q f ω) (pairL (box (n + 2)) (rng (q + 2))) := by
  rw [sum_pairL]
  unfold Up Tlat
  refine sum_ext (toSemi K) _ _ (fun x => ?_) _
  refine (mul_sum (toSemi K) _ _ _).trans (sum_ext (toSemi K) _ _ (fun b => ?_) _)
  obtain ⟨A, B, D⟩ := x
  show K.mul _ (f (actC K (U 1 b (q + 2)) (actC K (U A B D) ω))) = K.mul _ (f (actC K (T3 A _ ((q + 2) * D)) ω))
  rw [← actC_mul, mat_bx]; rfl
end

end LibTlatUpTn2

#print axioms LibTlatUpTn2.up_tlat_pairs
#print axioms LibTlatUpTn2.tlat_up_pairs
