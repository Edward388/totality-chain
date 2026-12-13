/-
  ns/GridNbr.lean — T37 goal NS-CN1c-9e1 (grid neighbours): two grid vertices v, w whose entries differ by at most
  one step (the neighbour relation of ns/GridStepA.hP) give grid coordinates gs h K v i, gs h K w i (ns/GridMap)
  that differ by at most h, as a two-sided bound BdLip.Bd. With ns/BdLip.quad_lip and ns/DualM.dual_mfield this is
  the Lipschitz hypothesis hP of the lattice step for P'_q(c).
    nat_nbr     a <= b + 1, b <= a + 1  ⇒  a = b ∨ a = b + 1 ∨ b = a + 1   (no omega)
    gs_diff     gs h K v i − gs h K w i = h (castN (atN v i) − castN (atN w i))
    gs_nbr      the statement
  Lean 4 core plus ns/GridMap, ns/BdLip. Proofs by hand.
-/
import ns.GridMap
import ns.BdLip

namespace GridNbr
open LibRat LibRing Kuhn3 GridMap BdLip

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nat_nbr (a b : Nat) (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) : a = b ∨ a = b + 1 ∨ b = a + 1 := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact Or.inr (Or.inr (Nat.le_antisymm h2 hlt))
  | inr hge =>
    cases Nat.lt_or_ge b a with
    | inl hlt' => exact Or.inr (Or.inl (Nat.le_antisymm h1 hlt'))
    | inr hge' => exact Or.inl (Nat.le_antisymm hge' hge)

theorem gs_diff (h : Q) (K : Nat) (v w : List Nat) (i : Nat) :
    A (gs h K v i) (N (gs h K w i)) = M h (A (castN ratR (atN v i)) (N (castN ratR (atN w i)))) := by
  show A (M h (A (castN ratR (atN v i)) (N (castN ratR K)))) (N (M h (A (castN ratR (atN w i)) (N (castN ratR K)))))
    = M h (A (castN ratR (atN v i)) (N (castN ratR (atN w i))))
  lib_ring

/-- **Neighbouring grid vertices have coordinates within h.** -/
theorem gs_nbr (h : Q) (K : Nat) (v w : List Nat) (i : Nat) (hh : ratPos.nn h)
    (h1 : atN v i ≤ atN w i + 1) (h2 : atN w i ≤ atN v i + 1) :
    Bd (A (gs h K v i) (N (gs h K w i))) h := by
  rw [gs_diff]
  cases nat_nbr (atN v i) (atN w i) h1 h2 with
  | inl e =>
    rw [e]
    have z : M h (A (castN ratR (atN w i)) (N (castN ratR (atN w i)))) = ratR.zero := by lib_ring
    rw [z]
    have e1 : A h (N ratR.zero) = h := by lib_ring
    have e2 : A h ratR.zero = h := by lib_ring
    show ratPos.nn (A h (N ratR.zero)) ∧ ratPos.nn (A h ratR.zero)
    rw [e1, e2]
    exact And.intro hh hh
  | inr e =>
    cases e with
    | inl e =>
      rw [e]
      have c : castN ratR (atN w i + 1) = A ratR.one (castN ratR (atN w i)) := rfl
      rw [c]
      have z : M h (A (A ratR.one (castN ratR (atN w i))) (N (castN ratR (atN w i)))) = h := by lib_ring
      rw [z]
      have e1 : A h (N h) = M ratR.zero ratR.zero := by lib_ring
      show ratPos.nn (A h (N h)) ∧ ratPos.nn (A h h)
      rw [e1]
      exact And.intro (ratPos.nn_sq _) (ratPos.nn_add _ _ hh hh)
    | inr e =>
      rw [e]
      have c : castN ratR (atN v i + 1) = A ratR.one (castN ratR (atN v i)) := rfl
      rw [c]
      have z : M h (A (castN ratR (atN v i)) (N (A ratR.one (castN ratR (atN v i))))) = N h := by lib_ring
      rw [z]
      have e1 : A h (N (N h)) = A h h := by lib_ring
      have e2 : A h (N h) = M ratR.zero ratR.zero := by lib_ring
      show ratPos.nn (A h (N (N h))) ∧ ratPos.nn (A h (N h))
      rw [e1, e2]
      exact And.intro (ratPos.nn_add _ _ hh hh) (ratPos.nn_sq _)

end GridNbr

#print axioms GridNbr.nat_nbr
#print axioms GridNbr.gs_diff
#print axioms GridNbr.gs_nbr
