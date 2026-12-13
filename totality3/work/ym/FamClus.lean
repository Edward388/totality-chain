/-
  ym/FamClus — T45C-g5 step 9 (route (1)): clustering of finite families from clustering of their members.  If every
  member pair satisfies |Γ(F_i, G_j)| ≤ D and the coefficients are bounded by |c_i| ≤ p_i, |d_j| ≤ q_j, then
      |Γ(lin A, lin B)| = |Σ_i Σ_j c_i d_j Γ(F_i, G_j)| ≤ (Σ p_i)(Σ q_j) D.
    n1         Σ p_i
    abs_zero   |0| ≤ 0
    row_abs    one row
    gsum_abs   the family bound (for gSum of ym/FamGam)
  Lean 4 core only, no axioms.
-/
import ym.FamGam
import ym.TMZ

namespace FamClus

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP FamLin FamGam

/-- Σ p(u) over a family -/
def n1 (p : Q × MP → Q) : List (Q × MP) → Q
  | [] => zeroQ
  | u :: t => addQ (p u) (n1 p t)

theorem abs_zero : TMZ.AbsLe ratR ratO ratR.zero ratR.zero :=
  ⟨TMZ.nn_eq ratR ratO _ _ (by lib_ring) (ratO.le_refl ratR.zero),
   TMZ.nn_eq ratR ratO _ _ (by lib_ring) (ratO.le_refl ratR.zero)⟩

theorem n1_nn (p : Q × MP → Q) : ∀ A, (∀ u, u ∈ A → ratO.le ratR.zero (p u)) → ratO.le ratR.zero (n1 p A)
  | [], _ => ratO.le_refl _
  | u :: t, hA => TMZ.nn_add ratR ratO _ _ (hA u (List.Mem.head _)) (n1_nn p t (fun w hw => hA w (List.Mem.tail _ hw)))

section
variable (G : GG) (h : MP → Q) (H : Nat) (β : Q) (N : Nat)

theorem row_abs (p q : Q × MP → Q) (D : Q) (hD : ratO.le ratR.zero D) (u : Q × MP)
    (hu : TMZ.AbsLe ratR ratO (p u) u.1) : ∀ B, (∀ v, v ∈ B → TMZ.AbsLe ratR ratO (q v) v.1 ∧ ratO.le ratR.zero (q v)) →
    (∀ v, v ∈ B → TMZ.AbsLe ratR ratO D (gamZ G h H β N u.2 v.2)) →
    TMZ.AbsLe ratR ratO (ratR.mul (ratR.mul (p u) (n1 q B)) D) (gRow G h H β N u B)
  | [], _, _ => by
    have e : ratR.mul (ratR.mul (p u) (n1 q [])) D = ratR.zero := by
      show ratR.mul (ratR.mul (p u) ratR.zero) D = ratR.zero
      generalize p u = a; lib_ring
    rw [e]; exact abs_zero
  | v :: t, hB, hg => by
    have hv := hB v (List.Mem.head _)
    have c1 := TMZ.abs_mul ratR ratO _ _ _ _ hu hv.1 hv.2
    have c2 := TMZ.abs_mul ratR ratO _ _ _ _ c1 (hg v (List.Mem.head _)) hD
    have r := row_abs p q D hD u hu t (fun w hw => hB w (List.Mem.tail _ hw)) (fun w hw => hg w (List.Mem.tail _ hw))
    have s := TMZ.abs_add ratR ratO _ _ _ _ c2 r
    have e : ratR.add (ratR.mul (ratR.mul (p u) (q v)) D) (ratR.mul (ratR.mul (p u) (n1 q t)) D) =
        ratR.mul (ratR.mul (p u) (n1 q (v :: t))) D := by
      show _ = ratR.mul (ratR.mul (p u) (ratR.add (q v) (n1 q t))) D
      generalize p u = a; generalize q v = b; generalize n1 q t = c; lib_ring
    rw [e] at s
    exact s

/-- **the family clustering bound** |Γ(lin A, lin B)| ≤ (Σ p_i)(Σ q_j) D -/
theorem gsum_abs (p q : Q × MP → Q) (D : Q) (hD : ratO.le ratR.zero D) (B : List (Q × MP))
    (hB : ∀ v, v ∈ B → TMZ.AbsLe ratR ratO (q v) v.1 ∧ ratO.le ratR.zero (q v)) : ∀ A,
    (∀ u, u ∈ A → TMZ.AbsLe ratR ratO (p u) u.1) →
    (∀ u v, u ∈ A → v ∈ B → TMZ.AbsLe ratR ratO D (gamZ G h H β N u.2 v.2)) →
    TMZ.AbsLe ratR ratO (ratR.mul (ratR.mul (n1 p A) (n1 q B)) D) (gSum G h H β N B A)
  | [], _, _ => by
    have e : ratR.mul (ratR.mul (n1 p []) (n1 q B)) D = ratR.zero := by
      show ratR.mul (ratR.mul ratR.zero (n1 q B)) D = ratR.zero
      generalize n1 q B = a; lib_ring
    rw [e]; exact abs_zero
  | u :: t, hA, hg => by
    have r := row_abs G h H β N p q D hD u (hA u (List.Mem.head _)) B hB (fun v hv => hg u v (List.Mem.head _) hv)
    have r' := gsum_abs p q D hD B hB t (fun w hw => hA w (List.Mem.tail _ hw))
      (fun w v hw hv => hg w v (List.Mem.tail _ hw) hv)
    have s := TMZ.abs_add ratR ratO _ _ _ _ r r'
    have e : ratR.add (ratR.mul (ratR.mul (p u) (n1 q B)) D) (ratR.mul (ratR.mul (n1 p t) (n1 q B)) D) =
        ratR.mul (ratR.mul (n1 p (u :: t)) (n1 q B)) D := by
      show _ = ratR.mul (ratR.mul (ratR.add (p u) (n1 p t)) (n1 q B)) D
      generalize p u = a; generalize n1 p t = b; generalize n1 q B = c; lib_ring
    rw [e] at s
    exact s

end

end FamClus

#print axioms FamClus.abs_zero
#print axioms FamClus.n1_nn
#print axioms FamClus.row_abs
#print axioms FamClus.gsum_abs
