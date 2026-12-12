/-
  T330 piece 355. found/Pnp355 -- one round of Razborov's decoding (route W, algorithmic side:
  eighteenth piece toward satisfiability of bounded-depth circuits).

  Let the canonical tree of D1 ++ t :: D2 under rho skip D1 (every term of D1 falsified by rho) and
  query a full block B of the consistent term t (t not falsified, B free in rho, every variable of t
  in B or assigned). With the code r = rho extended by trueL t: the first term not falsified by r is
  again t, at position |D1|; and there are positions S in t, |S| = |B|, all below |t|, from which
  freeing gives back rho (one_round).
    * one_round.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp354

namespace Found.Pnp355

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (falsT vs Asg)
open Found.Pnp344 (updL)
open Found.Pnp349 (firstNF firstNF_find)
open Found.Pnp350 (trueL Cst cst_not_fals)
open Found.Pnp351 (ext_trueL)
open Found.Pnp352 (clr clr_code)
open Found.Pnp353 (pick code_pos)

theorem one_round (rho : Nat -> Option Bool) (t : Term) (D1 D2 : DNF) (B : List Nat)
    (hD1 : forall u, u ∈ D1 -> falsT rho u = true) (hc : Cst t) (hf : falsT rho t = false)
    (hB : forall w, w ∈ B -> rho w = none) (hBt : forall v, v ∈ B -> v ∈ vs t)
    (hcov : forall w, w ∈ vs t -> w ∈ B \/ Asg rho w) :
    firstNF (updL rho (trueL t)) (D1 ++ t :: D2) = some D1.length /\
    Exists fun S : List Nat => S.length = B.length /\ (forall i, i ∈ S -> i < t.length) /\
      (forall w, clr (updL rho (trueL t)) (pick t S) w = rho w) := by
  refine And.intro (firstNF_find rho _ (ext_trueL rho t hf) t D2 (cst_not_fals t hc rho) D1 hD1) ?_
  obtain ⟨S, hl, hs, hp⟩ := code_pos t B hBt
  refine ⟨S, hl, hs, ?_⟩
  rw [hp]
  exact clr_code rho t B hf hB hcov

end Found.Pnp355

#print axioms Found.Pnp355.one_round
