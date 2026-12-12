/-
  lib/HeckePPc.lean — T46 shared library: the number of factorisations of a Hecke representative z = (A, B, D) of
  determinant p (n + 1) as U_y U_x with det U_x = p (prime) and det U_y = n + 1 (relation LibHeckeMul.prodRel).
    phi_top          x = (p, 0, 1): exactly one partner y if p | A, none otherwise
    psi_bot          x = (1, b, p), p | D: exactly one partner y if p | A b − B, none otherwise
    psi_bot_zero     x = (1, b, p), p ∤ D: no partner
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeMul
import lib.HeckePP

namespace LibHeckePPc
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibLegSum LibHeckeBox LibHeckeSum LibHeckeMul LibGamma0

variable {R : Type} (K : CSemi R)

theorem nat_of_dv (P a : Nat) (h : dv Z (P : Int) (a : Int)) : P ∣ a := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k.natAbs, by
    calc a = (a : Int).natAbs := (Int.natAbs_natCast a).symm
      _ = (Z.mul (P : Int) k).natAbs := by rw [hk]
      _ = (P : Int).natAbs * k.natAbs := LibNormPiA.natAbs_mul _ _
      _ = P * k.natAbs := by rw [Int.natAbs_natCast]⟩

theorem dv_of_nat (P a : Nat) (h : P ∣ a) : dv Z (P : Int) (a : Int) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨(k : Int), by rw [hk, Int.natCast_mul]; rfl⟩

section
variable (q n' N' : Nat)

theorem valid_top (hN : (q + 2) * (n' + 1) = N' + 1) (A B D : Nat) (hz : validB N' (A, B, D) = true) (a : Nat) (ha : A = (q + 2) * a) :
    validB n' (a, B, D) = true := by
  obtain ⟨hAD, hB⟩ := valid_spec hz
  dsimp only at hAD hB
  refine valid_mk ?_ hB
  show a * D = n' + 1
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_le_succ (Nat.zero_le (q + 1)))
  rw [hN, ← hAD, ha]; lib_nat

/-- The partner count for x = (p, 0, 1). -/
theorem phi_top (hN : (q + 2) * (n' + 1) = N' + 1) (A B D : Nat) (hz : validB N' (A, B, D) = true) :
    sum K (fun y => indK K (prodRel (q + 1) n' N' ((q + 2, 0, 1), y) (A, B, D))) (box (n' + 2))
      = indK K (LibIntDvdB.idvB (q + 2) (A : Int)) := by
  have hP : 0 < q + 2 := Nat.succ_le_succ (Nat.zero_le (q + 1))
  have hx : validB (q + 1) (q + 2, 0, 1) = true := valid_mk (Nat.mul_one _) (Nat.succ_le_succ (Nat.zero_le 0))
  have hBD := (valid_spec hz).2
  cases hd : LibIntDvdB.idvB (q + 2) (A : Int) with
  | false =>
    rw [sum_ext K _ (fun _ => K.zero) (fun y => by
      cases hr : prodRel (q + 1) n' N' ((q + 2, 0, 1), y) (A, B, D) with
      | false => rfl
      | true =>
        obtain ⟨_, _, _, hA, _, _⟩ := prodRel_spec hr
        exact absurd (dv_of_nat (q + 2) A ⟨y.1, hA.symm.trans (Nat.mul_comm _ _)⟩)
          (LibIntDvdB.idvB_false (q + 2) hP _ hd))]
    exact sum_zero K _
  | true =>
    obtain ⟨a, ha⟩ := nat_of_dv (q + 2) A (LibIntDvdB.idvB_sound _ _ hd)
    have hy0 := valid_top q n' N' hN A B D hz a ha
    have pt : ∀ y, prodRel (q + 1) n' N' ((q + 2, 0, 1), y) (A, B, D) = decide (y = (a, B, D)) := fun y => by
      cases hr : prodRel (q + 1) n' N' ((q + 2, 0, 1), y) (A, B, D) with
      | true =>
        obtain ⟨_, hvy, _, hA, hD, t, ht⟩ := prodRel_spec hr
        obtain ⟨ay, by', dy⟩ := y
        dsimp only at hA hD ht hvy
        have hdy : dy = D := (Nat.mul_one dy).symm.trans hD
        subst hdy
        have eay : ay = a := Nat.eq_of_mul_eq_mul_left hP (by rw [Nat.mul_comm, hA, ha])
        subst eay
        have eb : by' = B := LibGamma0Coset.diff_zero dy by' B (valid_spec hvy).2 hBD ⟨t, by
          rw [← ht]; show _ = Z.add (Z.add (Z.mul _ Z.zero) (Z.mul _ Z.one)) _; lib_ring⟩
        subst eb
        exact (decide_eq_true rfl).symm
      | false =>
        refine (decide_eq_false (fun he => ?_)).symm
        subst he
        rw [prodRel_mk hx hy0 hz (by rw [ha]; exact Nat.mul_comm _ _) (Nat.mul_one D) ⟨Z.zero, by show Z.add (Z.add (Z.mul (a : Int) Z.zero) (Z.mul (B : Int) Z.one)) (Z.neg (B : Int)) = Z.mul (D : Int) Z.zero; lib_ring⟩] at hr
        exact Bool.noConfusion hr
    rw [sum_ext K _ _ (fun y => by rw [pt y])]
    have hb := in_box hy0
    exact onehot_box K (n' + 2) a B D hb.1 hb.2.1 hb.2.2

/-- The partner count for x = (1, b, p) when p | D. -/
theorem psi_bot (hN : (q + 2) * (n' + 1) = N' + 1) (A B D Dy : Nat) (hz : validB N' (A, B, D) = true) (hD : D = (q + 2) * Dy) (b : Nat) (hb : b < q + 2) :
    sum K (fun y => indK K (prodRel (q + 1) n' N' ((1, b, q + 2), y) (A, B, D))) (box (n' + 2))
      = indK K (LibIntDvdB.idvB (q + 2) (Z.add (Z.mul (A : Int) (b : Int)) (Z.neg (B : Int)))) := by
  have hP : 0 < q + 2 := Nat.succ_le_succ (Nat.zero_le (q + 1))
  have hx : validB (q + 1) (1, b, q + 2) = true := valid_mk (Nat.one_mul _) hb
  obtain ⟨hAD, hBD⟩ := valid_spec hz
  dsimp only at hAD hBD
  have hDy : 0 < Dy := by
    cases Dy with
    | zero => rw [hD] at hAD; exact Nat.noConfusion (hAD.symm.trans (by lib_nat) : N' + 1 = 0)
    | succ d => exact Nat.succ_le_succ (Nat.zero_le d)
  cases hd : LibIntDvdB.idvB (q + 2) (Z.add (Z.mul (A : Int) (b : Int)) (Z.neg (B : Int))) with
  | false =>
    rw [sum_ext K _ (fun _ => K.zero) (fun y => by
      cases hr : prodRel (q + 1) n' N' ((1, b, q + 2), y) (A, B, D) with
      | false => rfl
      | true =>
        obtain ⟨_, _, _, hA, _, t, ht⟩ := prodRel_spec hr
        obtain ⟨ay, by', dy⟩ := y
        dsimp only at hA ht
        have eay : ay = A := (Nat.mul_one ay).symm.trans hA
        subst eay
        refine absurd ⟨Z.add (Z.mul (Dy : Int) t) (Z.neg (by' : Int)), ?_⟩ (LibIntDvdB.idvB_false (q + 2) hP _ hd)
        rw [hD, Int.natCast_mul] at ht
        calc Z.add (Z.mul (ay : Int) (b : Int)) (Z.neg (B : Int))
            = Z.add (Z.add (Z.add (Z.mul (ay : Int) (b : Int)) (Z.mul (by' : Int) ((q + 2 : Nat) : Int))) (Z.neg (B : Int)))
                (Z.neg (Z.mul (by' : Int) ((q + 2 : Nat) : Int))) := by lib_ring
          _ = _ := by rw [ht]; show Z.add (Z.mul (Z.mul _ _) t) _ = _; lib_ring)]
    exact sum_zero K _
  | true =>
    obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hd
    obtain ⟨k, By0, hB0, hk⟩ := LibHeckeRep.red_b (Z.neg s) Dy hDy
    have hy0 : validB n' (A, By0, Dy) = true := by
      refine valid_mk ?_ hB0
      show A * Dy = n' + 1
      apply Nat.eq_of_mul_eq_mul_left hP
      rw [hN, ← hAD, hD]; lib_nat
    have pt : ∀ y, prodRel (q + 1) n' N' ((1, b, q + 2), y) (A, B, D) = decide (y = (A, By0, Dy)) := fun y => by
      cases hr : prodRel (q + 1) n' N' ((1, b, q + 2), y) (A, B, D) with
      | true =>
        obtain ⟨_, hvy, _, hA, hD', t, ht⟩ := prodRel_spec hr
        obtain ⟨ay, by', dy⟩ := y
        dsimp only at hA hD' ht hvy
        have eay : ay = A := (Nat.mul_one ay).symm.trans hA
        subst eay
        have edy : dy = Dy := Nat.eq_of_mul_eq_mul_left hP (by rw [Nat.mul_comm, hD', hD])
        subst edy
        rw [hD, Int.natCast_mul] at ht
        -- s + by' = dy t
        have h1 : Z.add s (by' : Int) = Z.mul (dy : Int) t := by
          apply LibHeckeSum.cancel Z.zero (q + 2) hP
          calc Z.mul (Z.add s (by' : Int)) ((q + 2 : Nat) : Int)
              = Z.add (Z.add (Z.add (Z.mul (ay : Int) (b : Int)) (Z.mul (by' : Int) ((q + 2 : Nat) : Int))) (Z.neg (B : Int)))
                  (Z.add (Z.mul ((q + 2 : Nat) : Int) s) (Z.neg (Z.add (Z.mul (ay : Int) (b : Int)) (Z.neg (B : Int))))) := by lib_ring
            _ = _ := by rw [ht, ← hs]; show Z.add (Z.mul (Z.mul _ _) t) _ = _; lib_ring
        have eb : by' = By0 := LibGamma0Coset.diff_zero dy by' By0 (valid_spec hvy).2 hB0 ⟨Z.add t (Z.neg k), by
          rw [← hk]
          calc Z.add (by' : Int) (Z.neg (Z.add (Z.neg s) (Z.mul k (dy : Int))))
              = Z.add (Z.add s (by' : Int)) (Z.neg (Z.mul k (dy : Int))) := by lib_ring
            _ = _ := by rw [h1]; lib_ring⟩
        subst eb
        exact (decide_eq_true rfl).symm
      | false =>
        refine (decide_eq_false (fun he => ?_)).symm
        subst he
        rw [prodRel_mk hx hy0 hz (Nat.mul_one A) (by rw [hD]; exact Nat.mul_comm _ _) ⟨k, by
          rw [hD, Int.natCast_mul]
          show _ = Z.mul (Z.mul _ _) k
          calc Z.add (Z.add (Z.mul (A : Int) (b : Int)) (Z.mul (By0 : Int) ((q + 2 : Nat) : Int))) (Z.neg (B : Int))
              = Z.add (Z.add (Z.mul (A : Int) (b : Int)) (Z.neg (B : Int))) (Z.mul (By0 : Int) ((q + 2 : Nat) : Int)) := by lib_ring
            _ = _ := by rw [hs, ← hk]; lib_ring⟩] at hr
        exact Bool.noConfusion hr
    rw [sum_ext K _ _ (fun y => by rw [pt y])]
    have hb := in_box hy0
    exact onehot_box K (n' + 2) A By0 Dy hb.1 hb.2.1 hb.2.2

/-- No partner for x = (1, b, p) when p ∤ D. -/
theorem psi_bot_zero (A B D : Nat) (hD : ¬ (q + 2) ∣ D) (b : Nat) :
    sum K (fun y => indK K (prodRel (q + 1) n' N' ((1, b, q + 2), y) (A, B, D))) (box (n' + 2)) = K.zero := by
  rw [sum_ext K _ (fun _ => K.zero) (fun y => by
    cases hr : prodRel (q + 1) n' N' ((1, b, q + 2), y) (A, B, D) with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, _, hD', _⟩ := prodRel_spec hr
      exact absurd ⟨y.2.2, hD'.symm.trans (Nat.mul_comm _ _)⟩ hD)]
  exact sum_zero K _
end

end LibHeckePPc

#print axioms LibHeckePPc.nat_of_dv
#print axioms LibHeckePPc.dv_of_nat
#print axioms LibHeckePPc.valid_top
#print axioms LibHeckePPc.phi_top
#print axioms LibHeckePPc.psi_bot
#print axioms LibHeckePPc.psi_bot_zero
