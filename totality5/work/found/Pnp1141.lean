/-
  T330 piece 1141. found/Pnp1141 -- the co-levels are closed under bounded universal projection
  (route (a)-3: if N is at co-level k + 1 and L x holds exactly when N (enc x y) holds for every
  y of length at most b |x|, then L is at co-level k + 1; its complement holds exactly when some
  short y makes N fail, which is a bounded projection of the complement of N, so Pnp1099 sig_proj
  applies; no case split on L x is needed, since the projection statement is about the value false
  of L x, read through Bool).

  not_true, pi_proj.
    * not_true, pi_proj.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1135
import found.Pnp1099

namespace Found.Pnp1141

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp914 (SigK)
open Found.Pnp1117 (PiK)

theorem not_true (b : Bool) : (!b) = true <-> b = false := by
  cases b with
  | true => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false => exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem pi_proj (k : Nat) (N : List Bool -> Bool) (hN : PiK (k + 1) N) (b : PE) (L : List Bool -> Bool)
    (h : forall x, L x = false <-> Exists fun y : List Bool => y.length <= pe b x.length /\ N (enc x y) = false) :
    PiK (k + 1) L :=
  Found.Pnp1099.sig_proj k (fun u => !(N u)) hN b (fun x => !(L x)) (fun x =>
    ⟨fun hx => match (h x).1 ((not_true (L x)).1 hx) with
      | ⟨y, hy, hn⟩ => ⟨y, hy, (not_true _).2 hn⟩,
     fun ⟨y, hy, hn⟩ => (not_true (L x)).2 ((h x).2 ⟨y, hy, (not_true _).1 hn⟩)⟩)

end Found.Pnp1141

#print axioms Found.Pnp1141.not_true
#print axioms Found.Pnp1141.pi_proj
