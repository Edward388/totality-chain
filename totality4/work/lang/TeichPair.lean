/-
  lang/TeichPair — T54 for pairs: **J(ψ_(a+1), ψ_(b+1)) of Teichmüller characters modulo p² is divisible by p exactly once**
  when (a + 1) + (b + 1) ≤ p − 2 (the generalisation of TeichChar3.jac_teich from a = b, via CharSumGen.jac_norm2):
    psi_add      ψ_a ψ_b = ψ_(a+b)
    jac_teich2   red J(ψ_(a+1), ψ_(b+1)) = 0 and J(ψ_(a+1), ψ_(b+1)) ≠ 0 in ℤ/p²
  With CycStickAB this gives the exact P-order (0 or 1) of every factor J(χ^a, χ^b) of the primary element A.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TeichChar3
import lang.JacNormPair

namespace TeichChar

open ZMod YMChain FiniteRecChain Frobenius

variable (j M : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hM : M + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))

theorem psi_add (a b : Nat) (x : Zp (j + 1 + 1)) :
    (ring M).mul (psi (j + 1) M a x) (psi (j + 1) M b x) = psi (j + 1) M (a + b) x := by
  unfold psi
  rw [HasseCM.pw_add' (ring M) (pw (ring M) (lift (j + 1) M x) (j + 1 + 1 + 1)) a b]

include hpr hM in
/-- **J(ψ_(a+1), ψ_(b+1)) is divisible by p exactly once in ℤ/p²**. -/
theorem jac_teich2 (a b : Nat) (he2 : a + 1 + (b + 1) ≤ j + 1) (g : Zp (j + 1 + 1)) (hg : g ≠ (ring (j + 1 + 1)).zero)
    (hga : pw (ring (j + 1 + 1)) g (a + 1) ≠ (ring (j + 1 + 1)).one)
    (hgb : pw (ring (j + 1 + 1)) g (b + 1) ≠ (ring (j + 1 + 1)).one)
    (hgab : pw (ring (j + 1 + 1)) g (a + 1 + (b + 1)) ≠ (ring (j + 1 + 1)).one)
    (hg3 : pw (ring (j + 1 + 1)) g ((a + 1 + (b + 1)) * (j + 1)) ≠ (ring (j + 1 + 1)).one) :
    RedP2.red (j + 1) M (CharSumGen.J2 (ring M) j (psi (j + 1) M (a + 1)) (psi (j + 1) M (b + 1))) = (ring (j + 1 + 1)).zero ∧
      CharSumGen.J2 (ring M) j (psi (j + 1) M (a + 1)) (psi (j + 1) M (b + 1)) ≠ (ring M).zero := by
  have hsa := psi_sum j M hpr hM (a + 1) g hg hga
  have hsb := psi_sum j M hpr hM (b + 1) g hg hgb
  have hsν : sumK (ring M) (fun x => (ring M).mul (psi (j + 1) M (a + 1) x) (psi (j + 1) M (b + 1) x)) (CharSumGen.LL j) = (ring M).zero :=
    (sumK_ext (ring M) _ _ (fun x => psi_add j M (a + 1) (b + 1) x) (CharSumGen.LL j)).trans (psi_sum j M hpr hM _ g hg hgab)
  have hsν' : sumK (ring M) (fun x => (ring M).mul (psi (j + 1) M (a + 1) (CharSumGen.iv j x)) (psi (j + 1) M (b + 1) (CharSumGen.iv j x)))
      (CharSumGen.LL j) = (ring M).zero :=
    (sumK_ext (ring M) _ (fun x => psi (j + 1) M ((a + 1 + (b + 1)) * (j + 1)) x) (fun x => by
      rw [psi_add j M (a + 1) (b + 1)]
      exact psi_powk j M hM (a + 1 + (b + 1)) (j + 1) x) (CharSumGen.LL j)).trans (psi_sum j M hpr hM _ g hg hg3)
  have hredP : RedP2.red (j + 1) M (CharSumGen.Pp (ring M) j) ≠ (ring (j + 1 + 1)).one := by
    rw [red_P j M hM]; exact fun h => PowerSum.one_ne_zero' (j + 1) h.symm
  have hcan : ∀ x y, (ring M).mul x ((ring M).add (CharSumGen.Pp (ring M) j) ((ring M).neg (ring M).one)) =
      (ring M).mul y ((ring M).add (CharSumGen.Pp (ring M) j) ((ring M).neg (ring M).one)) → x = y :=
    unit_of j M hpr hM _ (red_sub_one j M hM _ hredP)
  have hJJ := CharSumGen.jac_norm2 (ring M) j hpr (psi (j + 1) M (a + 1)) (psi (j + 1) M (b + 1))
    (psi_mul (j + 1) M hM (a + 1)) (psi_one (j + 1) M (a + 1)) (psi_zero (j + 1) M a) hsa
    (psi_mul (j + 1) M hM (b + 1)) (psi_one (j + 1) M (b + 1)) (psi_zero (j + 1) M b) hsb hsν hsν' hcan
  have hdiv : RedP2.red (j + 1) M (CharSumGen.J2 (ring M) j (psi (j + 1) M (a + 1)) (psi (j + 1) M (b + 1))) = (ring (j + 1 + 1)).zero := by
    unfold CharSumGen.J2
    rw [StickHom.map_sumK (ring M) (ring (j + 1 + 1)) (RedP2.red (j + 1) M) (RedP2.red_add (j + 1) M (j + 1 + 1 + 1) hM)
      (RedP2.red_zero (j + 1) M (j + 1 + 1 + 1) hM)]
    rw [sumK_ext (ring (j + 1 + 1)) _ (fun x => (ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) x (a + 1))
      (pw (ring (j + 1 + 1)) ((ring (j + 1 + 1)).add ((ring (j + 1 + 1)).neg x) (ring (j + 1 + 1)).one) (b + 1))) (fun x => by
        rw [RedP2.red_mul (j + 1) M (j + 1 + 1 + 1) hM, red_psi (j + 1) M hpr hM, red_psi (j + 1) M hpr hM,
          (ring (j + 1 + 1)).add_comm (ring (j + 1 + 1)).one])]
    exact Stick1.jac_gen (j + 1) hpr (a + 1) (b + 1) (Nat.succ_le_succ (Nat.zero_le a)) he2
  have hlt : j + 1 + 1 + 1 < M + 1 := by
    rw [hM]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 (j * (j + 5) + 5)) (j + 1 + 1 + 1))
      (Nat.le_of_eq (by lib_nat))
  have hP : CharSumGen.Pp (ring M) j ≠ (ring M).zero := by
    show sumK (ring M) (fun _ => (ring M).one) (CMInert.allZ (j + 1 + 1) (j + 1 + 1 + 1)) ≠ _
    rw [sum_one_allZ (ring M) (j + 1 + 1) (j + 1 + 1 + 1)]
    exact StickVal.small_ne_zero M (j + 1 + 1) hlt
  exact StickVal.val_one (ring M) (ring M) (ring (j + 1 + 1)) (fun x => x) (RedP2.red (j + 1) M) (fun a b => rfl)
    (fun b => by lib_ring) _ _ _ hJJ hP hdiv

end TeichChar

#print axioms TeichChar.psi_add
#print axioms TeichChar.jac_teich2
