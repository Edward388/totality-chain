/-
  ns/LatticeTele.lean — T37 cycle 60: the two ingredients of the uniform lattice sum Σ_{k∈Z³∖0} |k|^{-4} ≤ 52.

  Lean 4 core plus NSChain (sumN, Cone, Le), ns/Riccati (le_add) and lib/Semi (lib_nat). Shell n of the
  cube lattice ({|k|∞ = n}) has (2n+1)³ − (2n−1)³ = 24n² + 2 ≤ 26n² points and |k|² ≥ n² there, so
  Σ|k|^{-4} ≤ Σ_n 26n²/n⁴ = 26 Σ 1/n², and Σ 1/n² ≤ 2 by 1/n² ≤ 1/(n−1) − 1/n (telescoping).
    shell_count   (2m+3)³ = (2m+1)³ + 24(m+1)² + 2                (n = m + 1; lib_nat)
    shell_le      24n² + 2 ≤ 26n² for n ≥ 1
    tele_le       v_{n+1} ≤ u_n − u_{n+1} (all n), u ≥ 0 ⇒ Σ_{n<N} v_{n+1} ≤ u_0  (every ordered ring)
  With WeightedCS (ω = |k|^{-4}, i.e. s = 2): the weight sum is ≤ 52 for every truncation.
  (Restored 2026-12-05 from the first version of ns/LatticeSum (commit dca1c7a9), which ns/Basel uses; the later
  rewrite of ns/LatticeSum dropped these lemmas. Same namespace, no name overlap with the current ns/LatticeSum.)
-/
import NSChain
import ns.Riccati
import lib.Semi

namespace LatticeSum
open DetChain NSChain LibRing

theorem shell_count (m : Nat) :
    (2 * m + 3) * (2 * m + 3) * (2 * m + 3)
      = (2 * m + 1) * (2 * m + 1) * (2 * m + 1) + (24 * ((m + 1) * (m + 1)) + 2) := by lib_nat

theorem shell_le (m : Nat) : 24 * ((m + 1) * (m + 1)) + 2 ≤ 26 * ((m + 1) * (m + 1)) := by
  have e : 26 * ((m + 1) * (m + 1)) = 24 * ((m + 1) * (m + 1)) + (2 + 2 * (m * m + m + m)) := by lib_nat
  rw [e]
  exact Nat.add_le_add_left (Nat.le_add_right 2 _) _

section Ring
variable {R : Type} (K : CRing R)

theorem tele_eq (u : Nat → R) : ∀ N,
    sumN K (fun n => sub K (u n) (u (n + 1))) N = sub K (u 0) (u N)
  | 0 => by show K.zero = sub K (u 0) (u 0); unfold sub; rw [K.add_neg]
  | N + 1 => by
    show K.add (sumN K (fun n => sub K (u n) (u (n + 1))) N) (sub K (u N) (u (N + 1))) = sub K (u 0) (u (N + 1))
    rw [tele_eq u N]; unfold sub; lib_ring

theorem tele_le (P : Cone K) (u v : Nat → R) (hu : ∀ n, P.nn (u n))
    (h : ∀ n, Le K P (v (n + 1)) (sub K (u n) (u (n + 1)))) (N : Nat) :
    Le K P (sumN K (fun n => v (n + 1)) N) (u 0) := by
  have s : Le K P (sumN K (fun n => v (n + 1)) N) (sumN K (fun n => sub K (u n) (u (n + 1))) N) := by
    induction N with
    | zero => exact le_refl' K P _
    | succ N ih => exact Riccati.le_add K P _ _ _ _ ih (h N)
  rw [tele_eq] at s
  refine le_trans' K P _ _ _ s ⟨u N, hu N, ?_⟩
  unfold sub; lib_ring

end Ring

end LatticeSum

#print axioms LatticeSum.shell_count
#print axioms LatticeSum.shell_le
#print axioms LatticeSum.tele_eq
#print axioms LatticeSum.tele_le
