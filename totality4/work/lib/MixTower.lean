/-
  lib/MixTower.lean — T46 shared library (G1598): towers mixing Kummer and Artin–Schreier steps.

    step_prime     FFData F of size p^D, q prime, (q − 1) ∣ D  ⇒  ∃ FFData of size p^(D·q)
                   (q = p: Artin–Schreier step; q ≠ p: q ∣ p^D − 1 by Fermat, Kummer step)
    deg_mult       from 𝔽_p-sized data: for every n ≥ 1 there is finite-field data of size p^D with n ∣ D
                   (strong induction: a prime q ∣ n, n = q·m, first reach a multiple of m·(q − 1) < n)
    ell_any        p = 2m + 3 prime, ℓ prime, ℓ ≠ p  ⇒  ∃ finite-field data G of characteristic p with ℓ ∣ |G^×|
  (no condition on ord_ℓ(p); generalizes LibKumEll.ell_field.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASStep
import lib.KumEll
import lib.PrimeBridge

namespace LibMixTower
open LibKumUnits LibKumTower LibKumTowerList

theorem pow_one' (a : Nat) : a ^ 1 = a := by show 1 * a = a; exact Nat.one_mul a

theorem not_one {r : Nat} (hr : 1 ≤ r) (h : r + 1 = 1) : False := by
  have e : r = 0 := Nat.succ.inj h
  rw [e] at hr; exact Nat.not_succ_le_zero 0 hr

/-- **One prime step.** -/
theorem step_prime {R : Type} (F : FFData R) (r1 : Nat) (hq : LibPrimePow.Prime (r1 + 1)) (D t : Nat)
    (hD : usz F + 1 = (F.p1 + 1) ^ D) (ht : D = r1 * t) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = F.p1 ∧ usz G + 1 = (F.p1 + 1) ^ (D * (r1 + 1)) := by
  cases Nat.decEq r1 F.p1 with
  | isTrue h =>
    obtain ⟨G, hp, hG⟩ := LibASStep.as_step F
    refine ⟨_, G, hp, ?_⟩
    show (erase G.dec G.K.zero G.els).length + 1 = _
    rw [hG]; show (usz F + 1) ^ (F.p1 + 1) = _
    rw [hD, h, pow_pow]
  | isFalse h =>
    have hr1 : 1 ≤ r1 := Nat.le_of_succ_le_succ hq.1
    have hnd : ¬ (r1 + 1) ∣ (F.p1 + 1) := fun hd =>
      match F.hp (r1 + 1) hd with
      | Or.inl h1 => not_one hr1 h1
      | Or.inr h2 => h (Nat.succ.inj h2)
    obtain ⟨M, hM⟩ := LibKumStepNat.step_nat r1 hq (F.p1 + 1) hnd D t ht
    have hUm : (erase F.dec F.K.zero F.els).length = (r1 + 1) * M :=
      Nat.succ.inj (show usz F + 1 = (r1 + 1) * M + 1 by rw [hD, hM])
    obtain ⟨G, hp, hG⟩ := kum_step F r1 hr1 (LibPrimeB.prime1_of_prime hq) M hUm
    refine ⟨_, G, hp, ?_⟩
    show (erase G.dec G.K.zero G.els).length + 1 = _
    rw [hG]; show (usz F + 1) ^ (r1 + 1) = _
    rw [hD, pow_pow]

/-- **Every degree multiple is reachable.** -/
theorem deg_mult {R : Type} (F0 : FFData R) (h0 : usz F0 + 1 = F0.p1 + 1) :
    ∀ B n, n ≤ B → 1 ≤ n → ∃ T : Type, ∃ G : FFData T, G.p1 = F0.p1 ∧ ∃ D k, D = n * k ∧ usz G + 1 = (F0.p1 + 1) ^ D
  | 0, _, hB, h1 => absurd (Nat.le_trans h1 hB) (Nat.not_succ_le_zero 0)
  | B + 1, n, hB, h1 => by
    cases Nat.lt_or_ge n 2 with
    | inl hlt =>
      have hn1 : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) h1
      exact ⟨R, F0, rfl, 1, 1, by rw [hn1], by rw [pow_one']; exact h0⟩
    | inr h2 =>
      obtain ⟨q, hq, ⟨m, hm⟩⟩ := LibPrimePow.exists_prime_dvd n n (Nat.le_refl n) h2
      obtain ⟨r1, hr1q⟩ : ∃ r1, q = r1 + 1 := match q, hq.1 with
        | r1 + 1, _ => ⟨r1, rfl⟩
      rw [hr1q] at hq hm
      have hr1 : 1 ≤ r1 := Nat.le_of_succ_le_succ hq.1
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => rw [hm] at h1; exact absurd h1 (Nat.not_succ_le_zero 0)
        | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
      -- n' = m·r1 < n
      have hlt : m * r1 < n := by
        rw [hm, show (r1 + 1) * m = m * r1 + m by lib_nat]; exact Nat.lt_add_of_pos_right hm1
      have hn'1 : 1 ≤ m * r1 := Nat.le_trans hr1 (by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right r1 hm1)
      obtain ⟨T1, G1, hp1, D1, k1, hD1, hG1⟩ :=
        deg_mult F0 h0 B (m * r1) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hB)) hn'1
      have hG1' : usz G1 + 1 = (G1.p1 + 1) ^ D1 := by rw [hp1]; exact hG1
      obtain ⟨T2, G2, hp2, hG2⟩ := step_prime G1 r1 hq D1 (m * k1) hG1' (by rw [hD1]; lib_nat)
      refine ⟨T2, G2, hp2.trans hp1, D1 * (r1 + 1), r1 * k1, by rw [hD1, hm]; lib_nat, ?_⟩
      rw [hG2, hp1]

/-- **Fields with ℓ ∣ |F^×| for every prime ℓ ≠ p.** -/
theorem ell_any (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (l1 : Nat) (hl : LibPrimePow.Prime (l1 + 1))
    (hne : l1 + 1 ≠ LibEulerCrit.k m + 1) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = LibEulerCrit.k m ∧ ∃ M, usz G = (l1 + 1) * M := by
  have hl1 : 1 ≤ l1 := Nat.le_of_succ_le_succ hl.1
  have hU : usz (LibFpData.fpData m hp) + 1 = (LibFpData.fpData m hp).p1 + 1 := by
    show (erase _ _ _).length + 1 = _; rw [LibFpData.fpData_U]; rfl
  obtain ⟨T, G, hpG, D, k1, hD, hG⟩ := deg_mult (LibFpData.fpData m hp) hU l1 l1 (Nat.le_refl l1) hl1
  have hnd : ¬ (l1 + 1) ∣ (LibEulerCrit.k m + 1) := fun hd =>
    match hp (l1 + 1) hd with
    | Or.inl h1 => not_one hl1 h1
    | Or.inr h2 => hne h2
  obtain ⟨M, hM⟩ := LibKumStepNat.step_nat l1 hl (LibEulerCrit.k m + 1) hnd D k1 hD
  refine ⟨T, G, hpG, M, Nat.succ.inj ?_⟩
  show usz G + 1 = (l1 + 1) * M + 1
  rw [hG, ← hM]; rfl

end LibMixTower

#print axioms LibMixTower.step_prime
#print axioms LibMixTower.deg_mult
#print axioms LibMixTower.ell_any

#print axioms LibMixTower.pow_one'
#print axioms LibMixTower.not_one
