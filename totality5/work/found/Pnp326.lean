/-
  T330 piece 326. found/Pnp326 -- the Tait calculus polynomially simulates resolution (proof
  complexity ladder: resolution sits below bounded-depth Frege).

  A literal (b, v) becomes the formula lit v b and a clause the sequent of its literals (trC), a
  CNF the list of these sequents (trF). Every resolution proof of a clause C from F (Pnp62.RProof)
  becomes a Tait derivation (Pnp132.TD) of trC C from trF F with at most three times as many rule
  applications (sim): an axiom is a hypothesis; a resolution step on v is two weakenings, of trC C1
  into lit v true :: trC R and of trC C2 into lit v false :: trC R, and a cut on the literal lit v
  true (depth 0). In particular a resolution refutation of size s gives a Tait refutation of size
  at most 3 s (sim_refute), so lower bounds for the Tait calculus (bounded-depth Frege) are at
  least as strong as for resolution.
    * trL, trC, trF; memL_mem, mem_tr, memC_mem, step_arith, weak_step, sim, sim_refute.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp325

namespace Found.Pnp326

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit memL memC beqLit_eq beqLit_refl beqCl_eq ResOK RProof)
open Found.Pnp132 (Fm TD)

def trL (l : Lit) : Fm := Fm.lit l.2 l.1

def trC : Clause -> List Fm
  | [] => []
  | l :: c => trL l :: trC c

def trF : CNF -> List (List Fm)
  | [] => []
  | C :: F => trC C :: trF F

theorem memL_mem (l : Lit) : forall C : Clause, memL l C = true -> trL l ∈ trC C
  | [], h => Bool.noConfusion h
  | m :: c, h => by
    cases e : beqLit m l with
    | true =>
      rw [beqLit_eq m l e]
      exact List.Mem.head _
    | false =>
      have h' : (beqLit m l || memL l c) = true := h
      rw [e] at h'
      exact List.Mem.tail _ (memL_mem l c h')

theorem mem_tr (x : Fm) : forall C : Clause, x ∈ trC C -> Exists fun l => memL l C = true /\ x = trL l
  | [], h => nomatch h
  | m :: c, h => by
    cases h with
    | head =>
      refine Exists.intro m (And.intro ?_ rfl)
      show (beqLit m m || memL m c) = true
      rw [beqLit_refl]
      rfl
    | tail _ h' =>
      have ⟨l, hl, e⟩ := mem_tr x c h'
      refine Exists.intro l (And.intro ?_ e)
      show (beqLit m l || memL l c) = true
      rw [hl]
      cases beqLit m l <;> rfl

theorem memC_mem (C : Clause) : forall F : CNF, memC C F = true -> trC C ∈ trF F
  | [], h => Bool.noConfusion h
  | D :: F, h => by
    cases e : Found.Pnp62.beqCl D C with
    | true =>
      rw [beqCl_eq D C e]
      exact List.Mem.head _
    | false =>
      have h' : (Found.Pnp62.beqCl D C || memC C F) = true := h
      rw [e] at h'
      exact List.Mem.tail _ (memC_mem C F h')

theorem step_arith (a b s1 s2 : Nat) (ha : a <= 3 * s1) (hb : b <= 3 * s2) :
    a + 1 + (b + 1) + 1 <= 3 * (s1 + s2 + 1) := by
  rw [Nat.add_add_add_comm a 1 b 1, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  show a + b + 3 <= 3 * s1 + 3 * s2 + 3
  exact Nat.add_le_add (Nat.add_le_add ha hb) (Nat.le_refl 3)

theorem weak_step (C R : Clause) (b : Bool) (v : Nat)
    (keep : forall l, memL l C = true -> beqLit l (b, v) = false -> memL l R = true) :
    forall x, x ∈ trC C -> x ∈ Fm.lit v b :: trC R := by
  intro x hx
  have ⟨l, hl, e⟩ := mem_tr x C hx
  rw [e]
  cases eb : beqLit l (b, v) with
  | true =>
    rw [beqLit_eq l (b, v) eb]
    exact List.Mem.head _
  | false => exact List.Mem.tail _ (memL_mem l R (keep l hl eb))

/-- Every resolution proof becomes a Tait derivation with at most three times as many steps. -/
theorem sim (F : CNF) : forall (C : Clause) (p : RProof F C),
    Exists fun q : TD (trF F) (trC C) => q.size <= 3 * p.size
  | C, .ax _ h => Exists.intro (TD.hyp _ (memC_mem C F h)) (Nat.le_succ_of_le (Nat.le_succ 1))
  | R, .res C1 C2 _ v p1 p2 h => by
    have ⟨q1, h1⟩ := sim F C1 p1
    have ⟨q2, h2⟩ := sim F C2 p2
    exact Exists.intro (TD.cut (trC R) (Fm.lit v true)
      (TD.weak (trC C1) (Fm.lit v true :: trC R) (weak_step C1 R true v h.keep1) q1)
      (TD.weak (trC C2) (Fm.lit v false :: trC R) (weak_step C2 R false v h.keep2) q2)) (step_arith _ _ _ _ h1 h2)

/-- A resolution refutation of size s gives a Tait refutation of size at most 3 s. -/
theorem sim_refute (F : CNF) (p : RProof F []) : Exists fun q : TD (trF F) [] => q.size <= 3 * p.size :=
  sim F [] p

end Found.Pnp326

#print axioms Found.Pnp326.memL_mem
#print axioms Found.Pnp326.mem_tr
#print axioms Found.Pnp326.memC_mem
#print axioms Found.Pnp326.step_arith
#print axioms Found.Pnp326.weak_step
#print axioms Found.Pnp326.sim
#print axioms Found.Pnp326.sim_refute
