/-
  T330 piece 583. found/Pnp583 -- every path of the IMP-style tree is NF (route W, algorithmic
  side: q6 of the IMP-style tree; the paths query free variables only, so a path is rebuilt from
  its variables and the final state, Pnp563.path_rebuild).

  A round grafts its continuation onto the full query tree of a longest canonical branch, which is
  good (Pnp573.lpath_full_good); a path either stays in that tree or passes one of its leaves and
  continues in a good tree (Pnp431.graft_split, Pnp437.nf_join). So procQ and seqQ are good
  (procQ_good, seqQ_good), as Pnp551.seqK_good is for seqK.
    * procQ_good, seqQ_good.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp582

namespace Found.Pnp583

open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp343 (Good)
open Found.Pnp344 (updL)
open Found.Pnp364 (fsts)
open Found.Pnp422 (ht)
open Found.Pnp423 (graft)
open Found.Pnp431 (graft_split)
open Found.Pnp437 (nf_join leaf_good)
open Found.Pnp551 (stepK)
open Found.Pnp571 (lpath)
open Found.Pnp572 (full procQ seqQ)
open Found.Pnp573 (lpath_full_good)

theorem procQ_good (k : Nat) (D : DNF) (cont : (Nat -> Option Bool) -> DT) (hc : forall sigma, Good sigma (cont sigma)) :
    forall (f : Nat) (rho : Nat -> Option Bool), Good rho (procQ k D cont f rho)
  | 0, rho => hc rho
  | f + 1, rho => by
    show Good rho (stepK (Nat.ble (ht (ct D rho)) k) (cont rho)
      (graft (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho))
    cases Nat.ble (ht (ct D rho)) k with
    | true => exact hc rho
    | false =>
      intro p T' hf
      cases graft_split (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho p T'
          (lpath_full_good D rho) hf with
      | inl h1 =>
        obtain ⟨T'', hT⟩ := h1
        exact lpath_full_good D rho p T'' hT
      | inr h2 =>
        obtain ⟨p1, p2, c, ep, h1, h3⟩ := h2
        rw [ep]
        exact nf_join p1 p2 rho (lpath_full_good D rho p1 (.leaf c) h1)
          (procQ_good k D cont hc f (updL rho p1) p2 T' h3)

theorem seqQ_good (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool), Good rho (seqQ h k fuel Ds rho)
  | [], rho => by
    obtain ⟨c, hc⟩ := hh rho
    show Good rho (h rho)
    rw [hc]; exact leaf_good rho c
  | D :: Ds, rho => procQ_good k D (fun r => seqQ h k fuel Ds r) (fun sigma => seqQ_good h hh k fuel Ds sigma) fuel rho

end Found.Pnp583

#print axioms Found.Pnp583.procQ_good
#print axioms Found.Pnp583.seqQ_good
