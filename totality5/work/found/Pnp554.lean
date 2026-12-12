/-
  T330 piece 554. found/Pnp554 -- a small DNF on a leaf of the adaptive tree is a narrow CNF and a
  narrow DNF (route W, algorithmic side: the switch of one level without region constraints).

  The two height functions of Pnp340 and Pnp422 agree (mx_eq, ht_eq). If D is computed on the
  region of sigma by a tree of height at most k (Pnp551.Small), then on that region D equals a CNF
  of width at most k (the negated 0-paths, Pnp375.cnf_of_dt) and a DNF of width at most k (the
  1-paths, Pnp375.paths_true) (small_cnf, small_dnf). On a leaf of the adaptive tree this holds for
  every DNF of the level at once, so the bottom two levels of the circuit merge with no side
  constraint.
    * mx_eq, ht_eq, small_cnf, small_dnf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp553
import found.Pnp378

namespace Found.Pnp554

open Found.RootComp (CNF evalCNF)
open Found.Pnp329 (Cons)
open Found.Pnp337 (DNF evalDNF negT negD len_negT)
open Found.Pnp339 (DT evalDT)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp375 (pathsT paths_true paths_width cnf_of_dt)
open Found.Pnp551 (Small)

theorem mx_eq : forall a b : Nat, Found.Pnp340.mx a b = Found.Pnp422.mx a b
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => congrArg Nat.succ (mx_eq a b)

theorem ht_eq : forall T : DT, Found.Pnp340.ht T = Found.Pnp422.ht T
  | .leaf _ => rfl
  | .node _ l t => by
    show Found.Pnp340.mx (Found.Pnp340.ht l) (Found.Pnp340.ht t) + 1
      = Found.Pnp422.mx (Found.Pnp422.ht l) (Found.Pnp422.ht t) + 1
    rw [ht_eq l, ht_eq t, mx_eq]

/-- A small DNF is a CNF of width at most k on its region. -/
theorem small_cnf (k : Nat) (D : DNF) (sigma : Nat -> Option Bool) (h : Small k D sigma) :
    Exists fun C : CNF => (forall c, c ∈ C -> c.length <= k) /\
      forall a, Cons a sigma -> evalCNF a C = evalDNF a D :=
  match h with
  | ⟨T, hT, hev⟩ => ⟨negD (pathsT false T), fun c hc => by
      obtain ⟨t, ht', e⟩ := mem_map_inv negT _ c hc
      rw [e, len_negT]
      refine Nat.le_trans (paths_width false T t ht') ?_
      rw [ht_eq]
      exact hT,
    fun a ha => by rw [cnf_of_dt, hev a ha]⟩

/-- A small DNF is a DNF of width at most k on its region. -/
theorem small_dnf (k : Nat) (D : DNF) (sigma : Nat -> Option Bool) (h : Small k D sigma) :
    Exists fun E : DNF => (forall t, t ∈ E -> t.length <= k) /\
      forall a, Cons a sigma -> evalDNF a E = evalDNF a D :=
  match h with
  | ⟨T, hT, hev⟩ => ⟨pathsT true T, fun t ht' => by
      refine Nat.le_trans (paths_width true T t ht') ?_
      rw [ht_eq]
      exact hT,
    fun a ha => by rw [paths_true, hev a ha]⟩

end Found.Pnp554

#print axioms Found.Pnp554.mx_eq
#print axioms Found.Pnp554.ht_eq
#print axioms Found.Pnp554.small_cnf
#print axioms Found.Pnp554.small_dnf
