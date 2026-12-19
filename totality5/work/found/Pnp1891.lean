/-
  T330 piece 1891. found/Pnp1891 -- the predecessors of a cone node lie inside pr (route (a)-2,
  PNP_MAP note 91 progress 554, completeness step H9d1e25-9g): the cone of the honest witness is built
  from a predecessor function pr that contains j at j + 1 and every node a claim cell of j + 1 names
  (the decode facts hCl of chk_honC, Pnp1763). The claimed predecessors prP of node j + 1 are j and the
  defaults of the decoded claims (prp_mem, Pnp1467), so they lie in pr (j + 1) (prP_sub). With the
  universal last-contact checks the claimed predecessors are the true ones of the table skeleton
  (prP_eq, Pnp1287), and the table skeleton is the true skeleton up to j + 1 (prH_congr, Pnp1752), so
  the true predecessors lie in pr (j + 1) too (prH_sub). With cov_cone (Pnp1889) this is the cover
  that cfQ_eqvR (Pnp1888) asks.

  prP_sub, prH_sub.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1467
import found.Pnp1471
import found.Pnp1752
import found.Pnp1415

namespace Found.Pnp1891

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1471 (Cof)
open Found.Pnp1287 (prP)
open Found.Pnp741 (prH)

theorem prP_sub (xs : List (List Bool)) (k W kc : Nat) (Wps : Nat -> List Bool) (pr : Nat -> List Nat) (j : Nat)
    (hp1 : j ∈ pr (j + 1))
    (hCl : forall dd, dd < 2 * kc -> Exists fun bb => Exists fun uu =>
      rdL xs k (binV (rA (Wps dd) (bitsW W (j + 1)))) W [] = bb :: uu /\ (bb = true -> binV uu ∈ pr (j + 1))) :
    forall u, u ∈ prP kc (Cof xs k W W Wps) (j + 1) -> u ∈ pr (j + 1) := by
  intro u hu
  have hm := Found.Pnp1467.prp_mem kc (Cof xs k W W Wps) j (fun c => binV c ∈ pr (j + 1)) (fun _ => False)
    (fun r e => rdL xs k (binV (rA (Wps (2 * r + e)) (bitsW W (j + 1)))) W []) (fun _ _ => rfl)
    (fun r e hr he => by
      obtain ⟨bb, uu, he1, he2⟩ := hCl (2 * r + e) (Found.Pnp1471.slot_lt kc r e hr he)
      rw [he1]
      cases bb with
      | false => exact True.intro
      | true => exact Or.inl (he2 rfl)) u hu
  cases hm with
  | inl e => rw [e]; exact hp1
  | inr ex =>
    obtain ⟨c, hc, e⟩ := ex
    cases hc with
    | inl ha => rw [e]; exact ha
    | inr hb => exact False.elim hb

theorem prH_sub (xs : List (List Bool)) (k W K s : Nat) (Wps : Nat -> List Bool) (pr : Nat -> List Nat) (j : Nat)
    (H H' : Nat -> List (Prod Nat Nat))
    (hall : forall j r e w', r < K -> e < 2 -> Found.Pnp1286.LCk (Found.Pnp1287.tp (pw 2 s) H r e (j + 1)) (j + 1)
      (Cof xs k W W Wps (j + 1) r e).1 (Cof xs k W W Wps (j + 1) r e).2 w')
    (hsk : forall u, u <= j + 1 -> H u = H' u)
    (hp1 : j ∈ pr (j + 1))
    (hCl : forall dd, dd < 2 * K -> Exists fun bb => Exists fun uu =>
      rdL xs k (binV (rA (Wps dd) (bitsW W (j + 1)))) W [] = bb :: uu /\ (bb = true -> binV uu ∈ pr (j + 1))) :
    forall u, u ∈ prH (pw 2 s) K H' (j + 1) -> u ∈ pr (j + 1) := by
  intro u hu
  rw [<- Found.Pnp1752.prH_congr (pw 2 s) K H H' (j + 1) hsk,
    <- Found.Pnp1287.prP_eq (pw 2 s) K H (Cof xs k W W Wps) hall (j + 1)] at hu
  exact prP_sub xs k W K Wps pr j hp1 hCl u hu

end Found.Pnp1891

#print axioms Found.Pnp1891.prP_sub
#print axioms Found.Pnp1891.prH_sub
