/-
  lib/HomogChange.lean — T46 shared library (G1932): changes of variables x = y/q through homogenization.
  If P_h is homogeneous of degree d and y_i = q·x_i for every i, then P_h(y) = q^d·P_h(x); with the last variable w = 1
  this clears denominators: P_h(e, N) = N^d·P(e/N) (agent3's α = e/N), and P_h(L + s·t, q) = q^d·P((L + s·t)/q).

    homogF_ok_demo, homog_ratio, ratio_demo
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DegBound

namespace LibHomogChange
open DetChain LibRing YMChain LibPolyN LibPolyNFast LibDegBound

section
variable {R : Type} (K : CRing R)

def RelEnv (q : R) : List R → List R → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: xs, y :: ys => y = K.mul q x ∧ RelEnv q xs ys

theorem rel_sc (q : R) : ∀ (xs ys : List R), RelEnv K q xs ys → ys = scEnv K q xs
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | x :: xs, y :: ys, ⟨h1, h2⟩ => by
    show y :: ys = K.mul q x :: scEnv K q xs
    rw [h1, rel_sc q xs ys h2]

/-- **Homogeneous change of variables:** y_i = q·x_i for all i ⇒ P_h(y) = q^d·P_h(x). -/
theorem homog_ratio (Ph : PEN) (d : Nat) (h : homogF d Ph = true) (q : R) (xs ys : List R) (hr : RelEnv K q xs ys) :
    evalEN K ys Ph = K.mul (pw K q d) (evalEN K xs Ph) := by
  rw [rel_sc K q xs ys hr]; exact homog_scale K Ph d h q xs

end

/-- P(α) = 2α² − 2α + 1 homogenized with w: 2α² − 2αw + w² (degree 2). -/
def Ph : PEN := .add (.add (.mul (.c 2) (.pow (.v 0) 2)) (.mul (.c (-2)) (.mul (.v 0) (.v 1)))) (.pow (.v 1) 2)

theorem homog_ok : homogF 2 Ph = true := by decide +kernel

/-- **Example: with e = N·α, 2e² − 2eN + N² = N²·(2α² − 2α + 1)** in every commutative ring. -/
theorem ratio_demo {R : Type} (K : CRing R) (α e N : R) (he : e = K.mul N α) :
    evalEN K [e, N] Ph = K.mul (pw K N 2) (evalEN K [α, K.one] Ph) :=
  homog_ratio K Ph 2 homog_ok N [α, K.one] [e, N] ⟨he, (show N = K.mul N K.one by lib_ring), trivial⟩

end LibHomogChange

#print axioms LibHomogChange.rel_sc
#print axioms LibHomogChange.homog_ratio
#print axioms LibHomogChange.ratio_demo

#print axioms LibHomogChange.homog_ok
