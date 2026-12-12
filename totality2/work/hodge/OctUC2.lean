/-
  hodge/OctUC2.lean — HODGE goal HC-T1c-d4c (uniform continuity, upper lift): the head clause of UnifCont for any
  list of two constant sequences (length 2, every entry Cauchy), a budget lemma turning K·(e c)² ≥ X into e² ≥ X
  when c²·B = 1 and K ≤ B, and the distance clause for the upper lift (1, q): with δ = e/16 on an octahedral simplex,
  CloseL u v δ ⇒ VDist (σ u) (σ v) e.
    mem_map_cst, uc_head, budget, f32_le, up_close
  Lean 4 core plus hodge/OctUC1, hodge/DistCst. Proofs by hand.
-/
import hodge.OctUC1
import hodge.DistCst

namespace OctUC2
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctBox P1OctC1 TriangPt0 SimpConv SimpUnit AffDiff OctUC1
  DistCst

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F8" => A F4 F4
local notation "F16" => A (A F4 F4) (A F4 F4)

theorem mem_map_cst : ∀ (L : List GQ) (c : CR), c ∈ L.map cst → ∃ g, c = cst g
  | [], _, h => nomatch h
  | g :: L, c, h => by
    cases h with
    | head => exact ⟨g, rfl⟩
    | tail _ h' => exact mem_map_cst L c h'

theorem len_map_cst : ∀ L : List GQ, (L.map cst).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_map_cst L)

/-- **Head clause of UnifCont** for lists of constant sequences of length 2. -/
theorem uc_head (L : List GQ) (hL : L.length = 2) :
    (L.map cst).length = 1 + 1 ∧ ∀ c, c ∈ L.map cst → CauchyC c :=
  ⟨(len_map_cst L).trans hL, fun c hc => by
    obtain ⟨g, e⟩ := mem_map_cst L c hc
    rw [e]
    exact cauchy_cst g⟩

theorem budget_id (e c B K X : Q) :
    A (M e e) (N X) = A (A (M (M (M e c) (M e c)) (A B (N K))) (A (M K (M (M e c) (M e c))) (N X)))
      (M (M e e) (A ratR.one (N (M (M c c) B)))) := by
  lib_ring

theorem zero_mul_one (e : Q) : M (M e e) (A ratR.one (N ratR.one)) = ratR.zero := by lib_ring

/-- **Budget**: c²B = 1, K ≤ B, X ≤ K (ec)² ⇒ X ≤ e². -/
theorem budget (e c B K X : Q) (hb : M (M c c) B = ratR.one) (hK : ratPos.nn (A B (N K)))
    (hX : ratPos.nn (A (M K (M (M e c) (M e c))) (N X))) : ratPos.nn (A (M e e) (N X)) := by
  rw [budget_id e c B K X, hb, zero_mul_one]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq _) hK) hX) ratPos.nn_zero

theorem f32_id : A big (N (A F16 F16)) = M F8 (M F4 (A F4 (A (A ratR.one ratR.one) ratR.one))) := by
  show A (M F4 (M F8 F8)) (N (A F16 F16)) = _
  lib_ring

/-- 32 ≤ 256. -/
theorem f32_le : ratPos.nn (A big (N (A F16 F16))) := by
  rw [f32_id]
  exact ratPos.nn_mul _ _ f8_nn (ratPos.nn_mul _ _ f4_nn (ratPos.nn_add _ _ f4_nn
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ one_nn one_nn) one_nn)))

theorem two_id (K X Y δ : Q) :
    A (M (A K K) δ) (N (A X Y)) = A (A (M K δ) (N X)) (A (M K δ) (N Y)) := by lib_ring

/-- **Distance clause for the upper lift.** -/
theorem up_close (s : Simp) (hs : s ∈ octK) (e : Q) (he : ratPos.nn e) (u v : List Q) (hl : u.length = v.length)
    (hc : CloseL u v (mulQ e c16)) :
    VDist ((upL (qOf s u) (mOf s u)).map cst) ((upL (qOf s v) (mOf s v)).map cst) e := by
  refine ⟨rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact distc_self _ e
  | 1, _ =>
    apply dist_cst _ _ e he
    show ratPos.nn (A (M e e) (N (A (M (A (qOf s u).1 (N (qOf s v).1)) (A (qOf s u).1 (N (qOf s v).1)))
      (M (A (qOf s u).2 (N (qOf s v).2)) (A (qOf s u).2 (N (qOf s v).2))))))
    apply budget e c16 big (A F16 F16) _ c16_big f32_le
    rw [two_id]
    exact ratPos.nn_add _ _ (dq1_close s hs _ u v hl hc) (dq2_close s hs _ u v hl hc)
  | i + 2, h => exact (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i)))
      (Nat.le_of_succ_le_succ h))).elim

end OctUC2

#print axioms OctUC2.mem_map_cst
#print axioms OctUC2.len_map_cst
#print axioms OctUC2.uc_head
#print axioms OctUC2.budget_id
#print axioms OctUC2.zero_mul_one
#print axioms OctUC2.budget
#print axioms OctUC2.f32_id
#print axioms OctUC2.f32_le
#print axioms OctUC2.two_id
#print axioms OctUC2.up_close
