/-
  hodge/GpOpen.lean — T41 cycle 1934 (goal G862): for every prime p = 14a + v (v ∈ {3, 5}, p ≥ 5) with
  FamBal data 1 + 14i₀ = p·x₀, the doubled family character G_p = 14p :: 2·F_p at m = 28p is
    Hodge          bal (28p) G_p                         (FamDouble.gp_bal)
    not standard   isStd (28p) G_p = false               (GpNotStd.not_std)
    not reached    reach (28p) (units 28p) f G_p = false for every fuel f  (GpNoStep.no_step)
  by the inductive closure of OpenCerts (Shioda standard characters + splitting with completion).
  This is the uniform form of OpenCertG5 (p = 5, by rfl).
  Lean 4 core plus hodge/GpNotStd, hodge/FamDouble; no axioms.
-/
import hodge.GpNotStd
import hodge.FamDouble

namespace GpOpen
open FermatGens OpenCerts Indecomp FamBal CosetSplitA GpNoStep GpNotStd

theorem anySplit_false (m : Nat) (U : List Nat) (rec : List Nat → Bool) (c : List Nat) :
    ∀ L : List (List Nat), (∀ A, A ∈ L → splitOK m U rec c A = false) → anySplit m U rec c L = false
  | [], _ => rfl
  | A :: L, h => by
    show (splitOK m U rec c A || anySplit m U rec c L) = false
    rw [h A (List.Mem.head _), anySplit_false m U rec c L (fun B hB => h B (List.Mem.tail _ hB))] <;> rfl

theorem blt5 (n : Nat) (h : 5 ≤ n) : Nat.blt n 5 = false := by
  have ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, show 5 + k = k + 5 by lib_nat]
  rfl

theorem reach_zero (m : Nat) (U c : List Nat) : reach m U 0 c = (Nat.blt c.length 5 || isStd m c) := rfl

theorem reach_succ (m : Nat) (U c : List Nat) (f : Nat) :
    reach m U (f + 1) c = (Nat.blt c.length 5 || isStd m c || anySplit m U (reach m U f) c (subs c)) := rfl

/-- **G862: G_p is Hodge, not standard, and never reached.** -/
theorem gp_open (a v i0 x0 : Nat) (hv : v = 3 ∨ v = 5) (hpr : ∀ d, d ∣ (14 * a + v) → d = 1 ∨ d = 14 * a + v)
    (h14 : Nat.gcd 14 (14 * a + v) = 1) (hi : i0 < 14 * a + v) (hx : 1 + 14 * i0 = (14 * a + v) * x0)
    (h4 : 4 ≤ 14 * a + v) :
    bal (28 * (14 * a + v)) (14 * (14 * a + v) :: (fam (14 * a + v) i0).map (fun x => 2 * x)) = true ∧
    isStd (28 * (14 * a + v)) (14 * (14 * a + v) :: (fam (14 * a + v) i0).map (fun x => 2 * x)) = false ∧
    ∀ f, reach (28 * (14 * a + v)) (FermatPrime.units (28 * (14 * a + v))) f
      (14 * (14 * a + v) :: (fam (14 * a + v) i0).map (fun x => 2 * x)) = false := by
  have hp : 0 < 14 * a + v := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hu := CosetSplitC.u_of a v i0 x0 hv hx
  have hfc : FamMod.fcond (x0 % 14) = true := by
    rcases hu with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  have hx1 : x0 ≠ 1 := fun e => by
    subst e
    rcases hu with ⟨_, e⟩ | ⟨_, e⟩
    · exact CosetSplitC.nat_ne _ _ rfl e
    · exact CosetSplitC.nat_ne _ _ rfl e
  have hF := FamIndec3.fam_indec _ i0 x0 hp hpr h14 hi hx hx1
  have e1 : 7 * (14 * a + v) + 7 * (14 * a + v) = 14 * (14 * a + v) := by lib_nat
  have e2 : 14 * (14 * a + v) + 14 * (14 * a + v) = 28 * (14 * a + v) := by lib_nat
  have hF' : indec (7 * (14 * a + v) + 7 * (14 * a + v)) (fam (14 * a + v) i0) = true := by rw [e1]; exact hF
  have hstd := not_std a v i0 (7 * (14 * a + v)) rfl hv hi
  rw [e1, e2] at hstd
  have hns := fun rec A hA => no_step a v i0 x0 (7 * (14 * a + v)) rfl hv hpr h14 hi hx hF' rec A hA
  rw [e1, e2] at hns
  have lF : (Fq (14 * a + v) i0).length = 14 * a + v + 1 := by
    rw [← len_counts (14 * a + v) i0 (Fq (14 * a + v) i0), tot_isp a v i0 hv hi, tot_ih a v i0 hv hi,
      tot_io a v i0 hv hi]
  have hlen : (14 * (14 * a + v) :: (fam (14 * a + v) i0).map (fun x => 2 * x)).length = 14 * a + v + 1 := by
    show ((fam (14 * a + v) i0).map (fun x => 2 * x)).length + 1 = _
    rw [FamDouble.len_map]
    exact lF
  have hblt : Nat.blt (14 * (14 * a + v) :: (fam (14 * a + v) i0).map (fun x => 2 * x)).length 5 = false := by
    rw [hlen]; exact blt5 _ (Nat.succ_le_succ h4)
  refine ⟨FamDouble.gp_bal _ i0 x0 hp hi hx hfc, hstd, ?_⟩
  intro f
  cases f with
  | zero => rw [reach_zero, hblt, hstd] <;> rfl
  | succ f =>
    rw [reach_succ, hblt, hstd, anySplit_false _ _ _ _ _ (fun A hA => hns _ A hA)] <;> rfl

end GpOpen

#print axioms GpOpen.anySplit_false
#print axioms GpOpen.blt5
#print axioms GpOpen.reach_zero
#print axioms GpOpen.reach_succ
#print axioms GpOpen.gp_open
