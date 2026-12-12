/-
  T330 piece 522. found/Pnp522 -- counting one bottom formula under a region CNF without the
  distinct variable hypothesis (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012,
  Section 3; the counts of the last level).

  cntN n R L normalizes the CNFs before the branching search (Pnp521.nrmF): for a CNF leaf C the
  count of nrmF (R ++ C), for a DNF leaf D the count of nrmF R minus that of nrmF (R ++ negD D).
  Only variable bounds are needed (cntN_cnf, cntN_dnf):
      cntN n R L = #{completions of the empty assignment satisfying R and L}.
  The variable bounds come from the leaf terms (vb_of_inS for a DNF leaf, vb_of_neg for a CNF
  leaf, whose leaf DNF is negD C).
    * cntN, ok_nrm, cnt_nrm, vb_app, vb_of_inS, vb_of_neg, vb_negD, cntN_cnf, cntN_dnf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp521
import found.Pnp494

namespace Found.Pnp522

open Found.RootComp (Lit Clause CNF evalClause evalCNF)
open Found.Pnp328 (Dist VB)
open Found.Pnp335 (cmp count count_correct PF)
open Found.Pnp337 (Term DNF evalDNF PD negL negT negD cnf_negD mem_map')
open Found.Pnp339 (vs)
open Found.Pnp383 (LC evC)
open Found.Pnp391 (InS)
open Found.Pnp520 (cmp_ext cmp_split evalCNF_app add_sub' mem_app')
open Found.Pnp521 (nrmF nrmF_ev nrmF_dist nrmF_vb)

/-- The count of one leaf under the region CNF R, after normalizing. -/
def cntN (n : Nat) (R : CNF) : LC -> Nat
  | .cnf C => count (nrmF (R ++ C)) n (n + 1) (fun _ => none)
  | .dnf D => count (nrmF R) n (n + 1) (fun _ => none) - count (nrmF (R ++ negD D)) n (n + 1) (fun _ => none)
  | .orL _ => 0
  | .andL _ => 0

theorem ok_nrm (n : Nat) (F : CNF) (hF : forall c, c ∈ F -> VB n c) :
    forall c, c ∈ nrmF F -> Dist c /\ VB n c :=
  fun c h => And.intro (nrmF_dist F c h) (nrmF_vb n F hF c h)

theorem cnt_nrm (n : Nat) (F : CNF) (hF : forall c, c ∈ F -> VB n c) :
    count (nrmF F) n (n + 1) (fun _ => none) = cmp (PF F) n (fun _ => none) := by
  rw [count_correct (nrmF F) n (ok_nrm n F hF)]
  exact cmp_ext _ _ (fun a => nrmF_ev a F) n _

theorem vb_app (n : Nat) (R C : CNF) (hR : forall c, c ∈ R -> VB n c) (hC : forall c, c ∈ C -> VB n c) :
    forall c, c ∈ R ++ C -> VB n c :=
  fun c hc => (mem_app' c R C hc).elim (hR c) (hC c)

theorem vb_of_inS (n : Nat) (t : Term) (h : InS (fun x => x < n) t) : VB n t :=
  fun l hl => h l.2 (Found.Pnp494.mem_vs t l hl)

theorem vb_of_neg (n : Nat) (c : Clause) (h : InS (fun x => x < n) (negT c)) : VB n c :=
  fun l hl => h (negL l).2 (Found.Pnp494.mem_vs (negT c) (negL l) (Found.Pnp368.mem_map' negL c l hl))

theorem vb_negD (n : Nat) (D : DNF) (hD : forall t, t ∈ D -> VB n t) : forall c, c ∈ negD D -> VB n c :=
  fun c hc => by
    have ⟨t, ht, e⟩ := mem_map' negT D c hc
    rw [e]
    exact fun l hl => by
      have ⟨l0, hl0, el⟩ := mem_map' negL t l hl
      rw [el]
      exact hD t ht l0 hl0

theorem cntN_cnf (n : Nat) (R C : CNF) (hR : forall c, c ∈ R -> VB n c) (hC : forall c, c ∈ C -> VB n c) :
    cntN n R (.cnf C) = cmp (fun a => evalCNF a R && evC a (.cnf C)) n (fun _ => none) := by
  show count (nrmF (R ++ C)) n (n + 1) (fun _ => none) = _
  rw [cnt_nrm n (R ++ C) (vb_app n R C hR hC)]
  exact cmp_ext _ _ (fun a => evalCNF_app a R C) n _

theorem cntN_dnf (n : Nat) (R : CNF) (D : DNF) (hR : forall c, c ∈ R -> VB n c)
    (hD : forall t, t ∈ D -> VB n t) :
    cntN n R (.dnf D) = cmp (fun a => evalCNF a R && evC a (.dnf D)) n (fun _ => none) := by
  show count (nrmF R) n (n + 1) (fun _ => none) - count (nrmF (R ++ negD D)) n (n + 1) (fun _ => none) = _
  rw [cnt_nrm n R hR, cnt_nrm n (R ++ negD D) (vb_app n R (negD D) hR (vb_negD n D hD))]
  have hs := cmp_split (PF R) (PD D) n (fun _ => none)
  have e2 : cmp (PF (R ++ negD D)) n (fun _ => none) = cmp (fun a => PF R a && !PD D a) n (fun _ => none) :=
    cmp_ext _ _ (fun a => by
      show evalCNF a (R ++ negD D) = (evalCNF a R && !evalDNF a D)
      rw [evalCNF_app, cnf_negD]) n _
  rw [e2, <- hs, add_sub']
  rfl

end Found.Pnp522

#print axioms Found.Pnp522.ok_nrm
#print axioms Found.Pnp522.cnt_nrm
#print axioms Found.Pnp522.vb_app
#print axioms Found.Pnp522.vb_of_inS
#print axioms Found.Pnp522.vb_of_neg
#print axioms Found.Pnp522.vb_negD
#print axioms Found.Pnp522.cntN_cnf
#print axioms Found.Pnp522.cntN_dnf
