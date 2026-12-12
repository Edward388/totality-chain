/-
  T330 piece 893. found/Pnp893 -- the quantifier swap of Karp--Lipton (route (a)-3: if among the
  candidates (for Karp--Lipton: circuits of a given size) one decides satisfiability correctly on
  all restrictions, then a statement "for all y there is z" is equivalent to "there is a candidate
  c such that for all y the greedy assignment of c is a witness"; the forall-exists form becomes an
  exists-forall form).

  For formulas phi y (one for each y) depending on their first n variables, and a semantics sem of
  candidates, with some candidate correct on every formula, (forall y, phi y satisfiable) holds
  exactly when some candidate c makes the greedy assignment of sem c satisfy every phi y
  (kl_swap).
    * kl_swap.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp890

namespace Found.Pnp893

open Found.Pnp890 (setB gA greedy_sat)

theorem kl_swap {F Y Cand : Type} (rs : F -> Nat -> Bool -> F) (ev : F -> (Nat -> Bool) -> Bool)
    (law : forall phi k b a, ev (rs phi k b) a = ev phi (setB a k b))
    (cg : forall phi (a a' : Nat -> Bool), (forall j, a j = a' j) -> ev phi a = ev phi a')
    (sem : Cand -> F -> Bool)
    (good : Exists fun c : Cand => (forall psi, sem c psi = true -> Exists fun a => ev psi a = true) /\
      (forall psi a, ev psi a = true -> sem c psi = true))
    (phi : Y -> F) (n : Nat)
    (dep : forall y (a a' : Nat -> Bool), (forall j, j < n -> a j = a' j) -> ev (phi y) a = ev (phi y) a') :
    (forall y, Exists fun a => ev (phi y) a = true) <->
      Exists fun c : Cand => forall y, ev (phi y) (gA rs (sem c) (phi y)) = true := by
  constructor
  · intro h
    obtain ⟨c, h1, h2⟩ := good
    exact ⟨c, fun y => greedy_sat rs (sem c) ev law cg h1 h2 (phi y) n (dep y) (h y)⟩
  · intro h y
    obtain ⟨c, hc⟩ := h
    exact ⟨_, hc y⟩

end Found.Pnp893

#print axioms Found.Pnp893.kl_swap
