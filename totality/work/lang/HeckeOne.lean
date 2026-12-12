/-
  lang/HeckeOne — the Hecke operators of HeckeGLn for n = 1 (P1i, first step of LGLAut at n = 1).
  For n = 1 and i = 1 the double coset K diag(p) K is the single coset diag(p) K, so T_(p,1) φ (g) = φ(g H) for one
  adelic H that is p at p and a unit away from p: an eigenform satisfies φ(g H) ≈ t(p,1) φ(g).
    reps_one     heckeReps 1 p 1 = [[[p^1]]]
    sum_one      heckeSum over one representative = 0 + φ(g H_0)
    eig_one      HeckeEigen F 1 N φ t ⇒ φ(g H_0) ≈ t(p,1) φ(g) for every prime p ∤ N + 1 and every such H
  Lean 4 core plus lang/HeckeGLn; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.HeckeGLn

namespace HeckeOne

open NumField AdeleQ LevelK AutForm Cusp HeckeGLn

theorem reps_one (p : Nat) : heckeReps 1 p 1 = [[[p ^ 1]]] := rfl

theorem sum_one (F : NF) (φ : MatA → Cq) (g : MatA) (H : Nat → MatA) :
    heckeSum F 1 φ g H 1 = cAdd cZero (φ (mmA F 1 g (H 0))) := rfl

/-- **the Hecke eigen-equation for n = 1**: φ(g H) ≈ t(p,1) φ(g). -/
theorem eig_one (F : NF) (N : Nat) (φ : MatA → Cq) (t : Nat → Nat → Cq) (he : HeckeEigen F 1 N φ t)
    (p : Nat) (hp : IsPrime p) (hN : ∀ q, N + 1 ≠ p * q) (H : Nat → MatA)
    (hH : IsRepAt F 1 p [[p ^ 1]] (H 0)) (g : MatA) (hg : InGL F 1 g) :
    CqEq (φ (mmA F 1 g (H 0))) (LibCxReal.complexQ.mul (t p 1) (φ g)) :=
  LibCxReal.complexQ.trans (LibCxReal.complexQ.symm (LibCxReal.complexQ.zero_add _))
    (he.2 p 1 hp hN (Nat.le_refl 1) (Nat.le_refl 1) H (fun k hk => match k, hk with
      | 0, _ => hH
      | k + 1, hk => absurd hk (fun h => Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ h))) g hg)

end HeckeOne

#print axioms HeckeOne.reps_one
#print axioms HeckeOne.sum_one
#print axioms HeckeOne.eig_one
