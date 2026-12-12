/-
  hodge/AffDiff.lean — HODGE goal HC-T1c-d4 (material for uniform continuity): the difference of two affine
  combinations a₀ + Σ x_b (a_b − a₀) at points s, t of equal length is Σ (s_b − t_b)(a_b − a₀) (aff_diff), and if
  |s_b − t_b| ≤ δ for every b and the values a_b, a₀ lie in [−1, 1], its square is at most (Lδ²)(4L), L the length
  (aff_close; Cauchy–Schwarz of lib/CauchySchwarz).
    dpairs, aff_diff, sA_le, sB_le, mono_mul, aff_close
  Lean 4 core plus hodge/SimpConv, hodge/QAbs. Proofs by hand.
-/
import hodge.SimpConv
import hodge.QAbs

namespace AffDiff
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox SimpConv LibCS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)

/-- The pairs (s_b − t_b, a_b − a₀) used by the two affine combinations. -/
def dpairs (a0 : Q) : List Q → List Q → List Q → List (Q × Q)
  | [], _, _ => []
  | _ :: _, [], _ => []
  | _ :: _, _ :: _, [] => []
  | a :: as, x :: s, y :: t => (A x (N y), A a (N a0)) :: dpairs a0 as s t

/-- Number of pairs, as a rational. -/
def lone : List (Q × Q) → Q
  | [] => ratR.zero
  | _ :: l => A ratR.one (lone l)

theorem diff_step (x y a a0 Y Y' D : Q) (h : A Y (N Y') = D) :
    A (A (M x (A a (N a0))) Y) (N (A (M y (A a (N a0))) Y')) = A (M (A x (N y)) (A a (N a0))) D := by
  rw [← h]
  lib_ring

theorem self_sub (x : Q) : A x (N x) = ratR.zero := by lib_ring

/-- **The difference of the affine combinations.** -/
theorem aff_diff (a0 : Q) : ∀ (as s t : List Q), s.length = t.length →
    A (affQ a0 as s) (N (affQ a0 as t)) = sC ratR (dpairs a0 as s t)
  | [], _, _, _ => self_sub a0
  | _ :: _, [], [], _ => self_sub a0
  | _ :: _, [], _ :: _, hl => Nat.noConfusion hl
  | _ :: _, _ :: _, [], hl => Nat.noConfusion hl
  | a :: as, x :: s, y :: t, hl => by
    show A (A (M x (A a (N a0))) (affQ a0 as s)) (N (A (M y (A a (N a0))) (affQ a0 as t)))
      = A (M (A x (N y)) (A a (N a0))) (sC ratR (dpairs a0 as s t))
    exact diff_step x y a a0 _ _ _ (aff_diff a0 as s t (Nat.succ.inj hl))

theorem step_le (u X L c : Q) (hu : ratPos.nn (A c (N u))) (hX : ratPos.nn (A (M L c) (N X))) :
    ratPos.nn (A (M (A ratR.one L) c) (N (A u X))) := by
  have e : A (M (A ratR.one L) c) (N (A u X)) = A (A c (N u)) (A (M L c) (N X)) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ hu hX

theorem zero_le' (c : Q) : ratPos.nn (A (M ratR.zero c) (N ratR.zero)) := by
  have e : A (M ratR.zero c) (N ratR.zero) = ratR.zero := by lib_ring
  rw [e]
  exact ratPos.nn_zero

/-- Σ (s_b − t_b)² ≤ L δ². -/
theorem sA_le (a0 δ : Q) : ∀ (as s t : List Q), CloseL s t δ →
    ratPos.nn (A (M (lone (dpairs a0 as s t)) (M δ δ)) (N (sA ratR (dpairs a0 as s t))))
  | [], _, _, _ => zero_le' _
  | _ :: _, [], _, _ => zero_le' _
  | _ :: _, _ :: _, [], _ => zero_le' _
  | a :: as, x :: s, y :: t, hc => by
    show ratPos.nn (A (M (A ratR.one (lone (dpairs a0 as s t))) (M δ δ))
      (N (A (M (A x (N y)) (A x (N y))) (sA ratR (dpairs a0 as s t)))))
    exact step_le _ _ _ _ (QAbs.sq_le _ δ (hc 0 (Nat.zero_lt_succ _)))
      (sA_le a0 δ as s t (fun i hi => hc (i + 1) (Nat.succ_lt_succ hi)))

/-- Σ (a_b − a₀)² ≤ 4 L. -/
theorem sB_le (a0 : Q) (h0 : Unit a0) : ∀ (as s t : List Q), (∀ a, a ∈ as → Unit a) →
    ratPos.nn (A (M (lone (dpairs a0 as s t)) F4) (N (sB ratR (dpairs a0 as s t))))
  | [], _, _, _ => zero_le' _
  | _ :: _, [], _, _ => zero_le' _
  | _ :: _, _ :: _, [], _ => zero_le' _
  | a :: as, x :: s, y :: t, ha => by
    show ratPos.nn (A (M (A ratR.one (lone (dpairs a0 as s t))) F4)
      (N (A (M (A a (N a0)) (A a (N a0))) (sB ratR (dpairs a0 as s t)))))
    exact step_le _ _ _ _ (diff_sq a a0 (ha a (List.Mem.head as)) h0)
      (sB_le a0 h0 as s t (fun b hb => ha b (List.Mem.tail a hb)))

theorem sA_nn : ∀ l : List (Q × Q), ratPos.nn (sA ratR l)
  | [] => ratPos.nn_zero
  | _ :: l => ratPos.nn_add _ _ (ratPos.nn_sq _) (sA_nn l)

/-- 0 ≤ X ≤ X', 0 ≤ Y ≤ Y' ⇒ XY ≤ X'Y'. -/
theorem mono_mul (X X' Y Y' : Q) (hX : ratPos.nn (A X' (N X))) (hY0 : ratPos.nn Y) (hY : ratPos.nn (A Y' (N Y)))
    (hX' : ratPos.nn X') : ratPos.nn (A (M X' Y') (N (M X Y))) := by
  have e : A (M X' Y') (N (M X Y)) = A (M X' (A Y' (N Y))) (M Y (A X' (N X))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ hX' hY) (ratPos.nn_mul _ _ hY0 hX)

theorem trans_nn (x y z : Q) (h1 : ratPos.nn (A z (N y))) (h2 : ratPos.nn (A y (N x))) : ratPos.nn (A z (N x)) := by
  have e : A z (N x) = A (A z (N y)) (A y (N x)) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ h1 h2

theorem lone_nn : ∀ l : List (Q × Q), ratPos.nn (lone l)
  | [] => ratPos.nn_zero
  | _ :: l => ratPos.nn_add _ _ ex_one_nn (lone_nn l)

/-- **(aff(s) − aff(t))² ≤ (Lδ²)(4L).** -/
theorem aff_close (a0 δ : Q) (h0 : Unit a0) (as s t : List Q) (ha : ∀ a, a ∈ as → Unit a)
    (hl : s.length = t.length) (hc : CloseL s t δ) :
    ratPos.nn (A (M (M (lone (dpairs a0 as s t)) (M δ δ)) (M (lone (dpairs a0 as s t)) F4))
      (N (M (A (affQ a0 as s) (N (affQ a0 as t))) (A (affQ a0 as s) (N (affQ a0 as t)))))) := by
  rw [aff_diff a0 as s t hl]
  have cs := cauchy_schwarz ratR ratPos (dpairs a0 as s t)
  have mm := mono_mul _ _ _ _ (sA_le a0 δ as s t hc) (sB_nn' (dpairs a0 as s t)) (sB_le a0 h0 as s t ha)
    (ratPos.nn_mul _ _ (lone_nn _) (ratPos.nn_sq δ))
  exact trans_nn _ _ _ mm cs
where
  sB_nn' : ∀ l : List (Q × Q), ratPos.nn (sB ratR l)
    | [] => ratPos.nn_zero
    | _ :: l => ratPos.nn_add _ _ (ratPos.nn_sq _) (sB_nn' l)

end AffDiff

#print axioms AffDiff.diff_step
#print axioms AffDiff.self_sub
#print axioms AffDiff.aff_diff
#print axioms AffDiff.step_le
#print axioms AffDiff.zero_le'
#print axioms AffDiff.sA_le
#print axioms AffDiff.sB_le
#print axioms AffDiff.sA_nn
#print axioms AffDiff.mono_mul
#print axioms AffDiff.trans_nn
#print axioms AffDiff.lone_nn
#print axioms AffDiff.aff_close
