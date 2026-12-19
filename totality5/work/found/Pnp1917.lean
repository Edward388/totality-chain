/-
  T330 piece 1917. found/Pnp1917 -- the checks move between predecessor functions that agree at every
  node (route (a)-2, PNP_MAP note 91 progress 587, completeness step H9d1e25-10m): for predecessor
  functions pr1, pr2 with pr1 u = pr2 u at every node u (the claimed predecessors prP and the true
  ones prH under the claim checks, prP_eq of Pnp1287), a cover and a consistent list for pr2 are one
  for pr1 (covW_pr, cons_pr), and the value and the predecessor values are the same (valW_pr,
  look_pr); so the checks through every list move from pr2 to pr1 (chk_pr). With chk_all (Pnp1916)
  this turns the conclusion of the bounded frame (Pnp1915, true predecessors) into the goal cells of
  the certificate (claimed predecessors, cells_all of Pnp1789).

  covW_pr, look_pr, cons_pr, valW_pr, chk_pr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1283

namespace Found.Pnp1917

set_option autoImplicit false

open Found.Pnp690 (look)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1283 (valW)

section
variable {α : Type} (d : α) (pr1 pr2 : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
  (hP : forall u, pr1 u = pr2 u)
include hP

theorem covW_pr (w : List (Prod Nat α)) (u : Nat) (h : CovW pr2 J w u) : CovW pr1 J w u := by
  intro v hv hJ
  rw [hP u] at hv
  exact h v hv hJ

theorem look_pr (f : Nat -> α) (u : Nat) : look f (pr1 u) = look f (pr2 u) := by
  rw [hP u]

theorem cons_pr (w : List (Prod Nat α)) (h : Cons d pr2 F J g w) : Cons d pr1 F J g w := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := h e he
  refine ⟨h1, covW_pr pr1 pr2 J hP w e.1 h2, ?_⟩
  rw [h3, look_pr pr1 pr2 hP (vw d J g w) e.1]

theorem valW_pr (w : List (Prod Nat α)) (u : Nat) : valW d pr1 F J g w u = valW d pr2 F J g w u := by
  unfold valW
  rw [look_pr pr1 pr2 hP (vw d J g w) u]

theorem chk_pr (B N : Nat) (Q : Nat -> α -> List α -> Prop)
    (h : forall j, j < N + 1 -> forall w, w.length <= B -> Cons d pr2 F J g w -> CovW pr2 J w j ->
      Q j (valW d pr2 F J g w j) (look (vw d J g w) (pr2 j))) :
    forall j, j < N + 1 -> forall w, w.length <= B -> Cons d pr1 F J g w -> CovW pr1 J w j ->
      Q j (valW d pr1 F J g w j) (look (vw d J g w) (pr1 j)) := by
  intro j hj w hl hc hv
  rw [valW_pr d pr1 pr2 F J g hP w j, look_pr pr1 pr2 hP (vw d J g w) j]
  have hP' : forall u, pr2 u = pr1 u := fun u => (hP u).symm
  exact h j hj w hl (cons_pr d pr2 pr1 F J g hP' w hc) (covW_pr pr2 pr1 J hP' w j hv)

end

end Found.Pnp1917

#print axioms Found.Pnp1917.covW_pr
#print axioms Found.Pnp1917.look_pr
#print axioms Found.Pnp1917.cons_pr
#print axioms Found.Pnp1917.valW_pr
#print axioms Found.Pnp1917.chk_pr
