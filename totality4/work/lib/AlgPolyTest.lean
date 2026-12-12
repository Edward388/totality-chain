/-
  lib/AlgPolyTest.lean — T46 shared library: deciding g(α) = 0 for a root α of a monic integer polynomial and an
  integer polynomial g, from one t-adic approximation (agent1 LGL TowerExists, path (2)).
  The integer matrix G = g(C_a) (matrix Horner scheme of lib/DetEigOps) has g(α) as an eigenvalue in any ring; its
  characteristic polynomial is computed over Int and written as 0^j ++ (c :: q).
    castZ_mmul, castZ_evM   castZ commutes with matrix products and the matrix Horner scheme
    ev_castZ                castZ of g evaluated = (g cast) evaluated  (for ring elements)
    alg_poly_root           det(g(α) I − castZ G) = 0
    alg_poly_test           castZ c ∉ t^N R, g(α) ≡ x (mod t^N) ⇒ (g(α) = 0 ↔ x ∈ t^N R)
    demo_poly               g = x² − 2 on the companion of x² − 2: cpoly(G) = x²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AlgEqTest

namespace LibAlgPolyTest
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPoly LibDetTrick LibDetCompanion
  LibDetPolyList LibDetPolyMap LibDetEigOps LibAlgEqTest

variable {R : Type} (K : CRing R)

theorem castZ_mmul (n : Nat) (A B : Nat → Nat → Int) (s u : Nat) :
    castZ K (mmul (toSemi LibInt.intR) n A B s u) = mmul (toSemi K) n (fun i k => castZ K (A i k)) (fun i k => castZ K (B i k)) s u := by
  show castZ K (sum (toSemi LibInt.intR) (fun k => A s k * B k u) (rng n)) = sum (toSemi K) (fun k => K.mul (castZ K (A s k)) (castZ K (B k u))) (rng n)
  rw [LibCastZ.castZ_sum]
  exact sum_ext (toSemi K) _ _ (fun k => LibCastZ.castZ_mul K _ _) _

theorem castZ_evM (n : Nat) (M : Nat → Nat → Int) :
    ∀ (g : List Int) (s u : Nat), castZ K (evM LibInt.intR n M g s u) = evM K n (fun i k => castZ K (M i k)) (g.map (castZ K)) s u
  | [], _, _ => rfl
  | c :: g, s, u => by
    show castZ K (c * idM LibInt.intR s u + mmul (toSemi LibInt.intR) n M (evM LibInt.intR n M g) s u)
      = K.add (K.mul (castZ K c) (idM K s u)) (mmul (toSemi K) n (fun i k => castZ K (M i k)) (evM K n (fun i k => castZ K (M i k)) (g.map (castZ K))) s u)
    rw [LibCastZ.castZ_add, LibCastZ.castZ_mul, castZ_idM, castZ_mmul]
    have e : mmul (toSemi K) n (fun i k => castZ K (M i k)) (fun i k => castZ K (evM LibInt.intR n M g i k)) s u
        = mmul (toSemi K) n (fun i k => castZ K (M i k)) (evM K n (fun i k => castZ K (M i k)) (g.map (castZ K))) s u :=
      sum_ext (toSemi K) _ _ (fun k => by
        show K.mul _ (castZ K (evM LibInt.intR n M g k u)) = K.mul _ (evM K n (fun i k => castZ K (M i k)) (g.map (castZ K)) k u)
        rw [castZ_evM n M g k u]) _
    rw [e]

/-- the integer matrix g(C_a). -/
def polyM (m : Nat) (a : Nat → Int) (g : List Int) : Nat → Nat → Int := evM LibInt.intR (m + 1) (comp LibInt.intR (m + 1) a) g

/-- **g(α) is a root of det(xI − castZ g(C_a)).** -/
theorem alg_poly_root (m : Nat) (a : Nat → Int) (g : List Int) (α : R)
    (hα : pw K α (m + 1) = K.neg (sum (toSemi K) (fun k => K.mul (castZ K (a k)) (pw K α k)) (rng (m + 1)))) :
    det K (m + 1) (shiftM K (ev K (g.map (castZ K)) α) (fun s u => castZ K (polyM m a g s u))) = K.zero := by
  have h := det_poly K m (comp K (m + 1) (fun k => castZ K (a k))) α (pw K α) (comp_eig K (m + 1) _ α hα) rfl (g.map (castZ K))
  refine Eq.trans (det_ext K _ _ _ (fun s u _ _ => ?_)) h
  show K.add (K.mul _ (idM K s u)) (K.neg (castZ K (evM LibInt.intR (m + 1) (comp LibInt.intR (m + 1) a) g s u)))
    = K.add (K.mul _ (idM K s u)) (K.neg (evM K (m + 1) (comp K (m + 1) (fun k => castZ K (a k))) (g.map (castZ K)) s u))
  rw [castZ_evM]
  have e : ∀ g' : List R, ∀ s u, evM K (m + 1) (fun i k => castZ K (comp LibInt.intR (m + 1) a i k)) g' s u
      = evM K (m + 1) (comp K (m + 1) (fun k => castZ K (a k))) g' s u := by
    intro g'
    induction g' with
    | nil => intro _ _; rfl
    | cons c g' ih =>
      intro s u
      show K.add (K.mul c (idM K s u)) (sum (toSemi K) (fun k => K.mul (castZ K (comp LibInt.intR (m + 1) a s k))
          (evM K (m + 1) (fun i k => castZ K (comp LibInt.intR (m + 1) a i k)) g' k u)) (rng (m + 1)))
        = K.add (K.mul c (idM K s u)) (sum (toSemi K) (fun k => K.mul (comp K (m + 1) (fun k => castZ K (a k)) s k)
          (evM K (m + 1) (comp K (m + 1) (fun k => castZ K (a k))) g' k u)) (rng (m + 1)))
      rw [sum_ext (toSemi K) _ (fun k => K.mul (comp K (m + 1) (fun k => castZ K (a k)) s k)
          (evM K (m + 1) (comp K (m + 1) (fun k => castZ K (a k))) g' k u)) (fun k => by rw [castZ_comp, ih k u]) _]
  rw [e]

/-- **Zero test for g(α)**: cpoly(g(C_a)) over Int = 0^j ++ (c :: q), castZ c ∉ t^N R, g(α) ≡ x (mod t^N). -/
theorem alg_poly_test (hK : NoZD K) (t : R) (N m j : Nat) (a : Nat → Int) (g : List Int) (c : Int) (q : List Int) (α x : R)
    (hα : pw K α (m + 1) = K.neg (sum (toSemi K) (fun k => K.mul (castZ K (a k)) (pw K α k)) (rng (m + 1))))
    (hcp : cpoly LibInt.intR (m + 1) (polyM m a g) = zeros LibInt.intR j ++ (c :: q))
    (hc : ¬ LibFrobLift.Div K t N (castZ K c))
    (happ : LibFrobLift.Div K t N (K.add (ev K (g.map (castZ K)) α) (K.neg x))) :
    ev K (g.map (castZ K)) α = K.zero ↔ LibFrobLift.Div K t N x :=
  int_zero_test K hK t N _ j (polyM m a g) c q _ x hcp (alg_poly_root K m a g α hα) hc happ

/-- **Example**: g = x² − 2 on the companion of x² − 2 gives the zero matrix; its characteristic polynomial is x². -/
theorem demo_poly : cpoly LibInt.intR (1 + 1) (polyM 1 (fun k => cond (Nat.beq k 0) (-2) 0) [-2, 0, 1])
    = zeros LibInt.intR 2 ++ [1] := by decide

end LibAlgPolyTest

#print axioms LibAlgPolyTest.castZ_mmul
#print axioms LibAlgPolyTest.castZ_evM
#print axioms LibAlgPolyTest.alg_poly_root
#print axioms LibAlgPolyTest.alg_poly_test
#print axioms LibAlgPolyTest.demo_poly
