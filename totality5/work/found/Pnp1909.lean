/-
  T330 piece 1909. found/Pnp1909 -- the checks of a block depend on the rule data only up to the
  block (route (a)-2, PNP_MAP note 91 progress 578, completeness step H9d1e25-10e): for two sets of
  rule data (predecessors pr, rule F, goal list J, goal values g) that agree at every node below jj
  (AgN), a witness value vw at such a node is the same (vw_congrB), a cover at such a node is the same
  (covW_congrB), and a consistent list whose nodes are below jj is consistent for both (cons_congrB).
  When the data also agree at jj, the value valW at jj and the predecessor values at jj are the same
  (valW_congrB, look_congrB), and the goal cell Qc (Pnp1285) at jj, which also reads the skeleton at
  jj + 1, is the same when the skeletons agree there (qc_congr). With F2_congrH (Pnp1905), F2_xs
  (Pnp1906) and the node-bounded frame (Pnp1908) this moves the checker's step on the block string to
  the fixed data.

  AgN, vw_congrB, covW_congrB, cons_congrB, look_congrB, valW_congrB, qc_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1285
import found.Pnp1283

namespace Found.Pnp1909

set_option autoImplicit false

open Found.Pnp690 (look look_congr)
open Found.Pnp1279 (lk vw Cons CovW)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)

/-- Two sets of rule data agree at node u. -/
def AgN {α : Type} (pr1 pr2 : Nat -> List Nat) (F1 F2 : Nat -> List α -> α) (J1 J2 : Nat -> Bool) (g1 g2 : Nat -> α)
    (u : Nat) : Prop :=
  pr1 u = pr2 u /\ J1 u = J2 u /\ g1 u = g2 u /\ forall ps, F1 u ps = F2 u ps

section
variable {α : Type} (d : α) (pr1 pr2 : Nat -> List Nat) (F1 F2 : Nat -> List α -> α) (J1 J2 : Nat -> Bool)
  (g1 g2 : Nat -> α) (jj : Nat)
  (hA : forall u, u <= jj -> AgN pr1 pr2 F1 F2 J1 J2 g1 g2 u)
  (hpr : forall j i, i ∈ pr1 j -> i < j)
include hA

theorem vw_congrB (w : List (Prod Nat α)) (v : Nat) (hv : v <= jj) : vw d J1 g1 w v = vw d J2 g2 w v := by
  unfold vw
  rw [(hA v hv).2.1, (hA v hv).2.2.1]

include hpr

theorem look_congrB (w : List (Prod Nat α)) (u : Nat) (hu : u <= jj) :
    look (vw d J1 g1 w) (pr1 u) = look (vw d J2 g2 w) (pr2 u) := by
  rw [look_congr (vw d J1 g1 w) (vw d J2 g2 w) (pr1 u)
    (fun v hv => vw_congrB d pr1 pr2 F1 F2 J1 J2 g1 g2 jj hA w v (Nat.le_of_lt (Nat.lt_of_lt_of_le (hpr u v hv) hu))),
    (hA u hu).1]

theorem covW_congrB (w : List (Prod Nat α)) (u : Nat) (hu : u <= jj) (h : CovW pr2 J2 w u) : CovW pr1 J1 w u := by
  intro v hv hJ
  have hvj : v <= jj := Nat.le_of_lt (Nat.lt_of_lt_of_le (hpr u v hv) hu)
  have hv2 : v ∈ pr2 u := by rw [<- (hA u hu).1]; exact hv
  exact h v hv2 ((hA v hvj).2.1 ▸ hJ)

theorem cons_congrB (w : List (Prod Nat α)) (hw : forall e, e ∈ w -> e.1 < jj) (h : Cons d pr2 F2 J2 g2 w) :
    Cons d pr1 F1 J1 g1 w := by
  intro e he
  have hu : e.1 <= jj := Nat.le_of_lt (hw e he)
  obtain ⟨h1, h2, h3⟩ := h e he
  refine ⟨(hA e.1 hu).2.1.trans h1, covW_congrB pr1 pr2 F1 F2 J1 J2 g1 g2 jj hA hpr w e.1 hu h2, ?_⟩
  rw [h3, look_congrB d pr1 pr2 F1 F2 J1 J2 g1 g2 jj hA hpr w e.1 hu]
  exact ((hA e.1 hu).2.2.2 _).symm

theorem valW_congrB (w : List (Prod Nat α)) : valW d pr1 F1 J1 g1 w jj = valW d pr2 F2 J2 g2 w jj := by
  unfold valW
  rw [look_congrB d pr1 pr2 F1 F2 J1 J2 g1 g2 jj hA hpr w jj (Nat.le_refl jj),
    (hA jj (Nat.le_refl jj)).2.1, (hA jj (Nat.le_refl jj)).2.2.1, (hA jj (Nat.le_refl jj)).2.2.2]

end

theorem qc_congr (F1 F2 : Nat -> List Found.Pnp752.V2 -> Found.Pnp752.V2) (J1 J2 : Nat -> Bool)
    (g1 g2 : Nat -> Found.Pnp752.V2) (H1 H2 : Nat -> List (Prod Nat Nat)) (Acc : Found.Pnp752.V2 -> Bool) (N jj : Nat)
    (v : Found.Pnp752.V2) (ps : List Found.Pnp752.V2)
    (hF : forall ps, F1 jj ps = F2 jj ps) (hJ : J1 jj = J2 jj) (hg : g1 jj = g2 jj) (hH : H1 (jj + 1) = H2 (jj + 1))
    (h : Qc F2 J2 g2 H2 Acc N jj v ps) : Qc F1 J1 g1 H1 Acc N jj v ps := by
  refine ⟨fun hj => ?_, fun hl => hH.trans (h.2.1 hl), h.2.2⟩
  rw [hg, hF]
  exact h.1 (hJ ▸ hj)

end Found.Pnp1909

#print axioms Found.Pnp1909.AgN
#print axioms Found.Pnp1909.vw_congrB
#print axioms Found.Pnp1909.look_congrB
#print axioms Found.Pnp1909.covW_congrB
#print axioms Found.Pnp1909.cons_congrB
#print axioms Found.Pnp1909.valW_congrB
#print axioms Found.Pnp1909.qc_congr
