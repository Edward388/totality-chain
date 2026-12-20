/-
  T330 piece 1962. found/Pnp1962 -- reading one register after a list of constant pairs (route (a)-2, concrete
  checker H10-m): applyR over a joined list is applyR over the parts one after the other (applyR_app), and a
  register named by exactly one pair of the list ends with that pair's bits in front of its old value
  (applyR_one).

  applyR_app, applyR_one.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1961

namespace Found.Pnp1962

set_option autoImplicit false

open Found.Pnp20 (upd)
open Found.Pnp1961 (applyR applyR_hit applyR_miss)

theorem applyR_app : forall (pre post : List (Nat × List Bool)) (x : Nat -> List Bool),
    applyR (pre ++ post) x = applyR post (applyR pre x)
  | [], _, _ => rfl
  | p :: pre, post, x => applyR_app pre post (upd x p.1 (p.2 ++ x p.1))

/-- A register named by exactly one pair ends with that pair's bits. -/
theorem applyR_one (r : Nat) (v : List Bool) (pre post : List (Nat × List Bool)) (x : Nat -> List Bool)
    (h1 : forall p, List.Mem p pre -> Nat.beq r p.1 = false) (h2 : forall p, List.Mem p post -> Nat.beq r p.1 = false) :
    applyR (pre ++ (r, v) :: post) x r = v ++ x r := by
  rw [applyR_app, applyR_hit r v post _ h2, applyR_miss r pre x h1]

end Found.Pnp1962

#print axioms Found.Pnp1962.applyR_app
#print axioms Found.Pnp1962.applyR_one
