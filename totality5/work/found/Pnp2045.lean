/-
  T330 piece 2045. found/Pnp2045 -- prH_subB: prH_sub (Pnp1891) with the
  universal claim check hall asked only at nodes j <= B, the block and item nodes at most B + 1 and
  the predecessor bound at every node as hypotheses (route (a)-2, concrete checker H10 step (iv),
  rebuild on the bounded claim check that the y copy gives, hallB_of_Y, Pnp2002).

  prP_sub, prH_subB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1891
import found.Pnp2029

namespace Found.Pnp2045

set_option autoImplicit false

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

theorem prH_subB (B : Nat) (xs : List (List Bool)) (k W K s : Nat) (Wps : Nat -> List Bool) (pr : Nat -> List Nat) (j : Nat)
    (H H' : Nat -> List (Prod Nat Nat))
    (hall : forall j r e w', j <= B -> r < K -> e < 2 -> Found.Pnp1286.LCk (Found.Pnp1287.tp (pw 2 s) H r e (j + 1)) (j + 1)
      (Cof xs k W W Wps (j + 1) r e).1 (Cof xs k W W Wps (j + 1) r e).2 w')
    (hsk : forall u, u <= j + 1 -> H u = H' u)
    (hp1 : j ∈ pr (j + 1))
    (hCl : forall dd, dd < 2 * K -> Exists fun bb => Exists fun uu =>
      rdL xs k (binV (rA (Wps dd) (bitsW W (j + 1)))) W [] = bb :: uu /\ (bb = true -> binV uu ∈ pr (j + 1)))
    (hpB : (j + 1) <= B + 1) :
    forall u, u ∈ prH (pw 2 s) K H' (j + 1) -> u ∈ pr (j + 1) := by
  intro u hu
  rw [<- Found.Pnp1752.prH_congr (pw 2 s) K H H' (j + 1) hsk,
    <- Found.Pnp2029.prP_eqB (pw 2 s) K H (Cof xs k W W Wps) B hall (j + 1) hpB] at hu
  exact prP_sub xs k W K Wps pr j hp1 hCl u hu

end Found.Pnp2045

#print axioms Found.Pnp2045.prP_sub
#print axioms Found.Pnp2045.prH_subB
