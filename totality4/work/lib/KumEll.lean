/-
  lib/KumEll.lean — T46 shared library (G1592): finite fields of characteristic p whose unit group has order divisible
  by a given ℓ, by Kummer towers over 𝔽_p — the case where every prime degree used divides p − 1.

    Ok ns Q       every r_i = N_i + 1 is prime and divides Q − 1
    ok_pow        Ok ns Q ⇒ Ok ns (Q^e);   good_of_ok: Ok ns Q ⇒ Good ns Q
    ell_field     p = 2m + 3 prime, Ok ns p, ℓ ∣ p^(Π r_i) − 1  ⇒  ∃ finite-field data G of characteristic p with ℓ ∣ |G^×|
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumTowerList
import lib.FpData

namespace LibKumEll
open LibKumUnits LibKumTower LibKumTowerList

def Ok : List Nat → Nat → Prop
  | [], _ => True
  | N :: ns, Q => 1 ≤ N ∧ LibZp.Prime1 N ∧ (∃ m, Q = (N + 1) * m + 1) ∧ Ok ns Q

theorem ok_pow : ∀ (ns : List Nat) (Q e : Nat), Ok ns Q → Ok ns (Q ^ e)
  | [], _, _, _ => trivial
  | N :: ns, Q, e, ⟨hN, hr, ⟨m, hm⟩, hok⟩ => by
    refine ⟨hN, hr, ?_, ok_pow ns Q e hok⟩
    obtain ⟨M', hM'⟩ := LibKumStepNat.step_mul Q (N + 1) 1 m (by show 1 * Q = _; rw [Nat.one_mul]; exact hm) e
    exact ⟨M', by rw [show 1 * e = e by lib_nat] at hM'; exact hM'⟩

theorem good_of_ok : ∀ (ns : List Nat) (Q : Nat), Ok ns Q → Good ns Q
  | [], _, _ => trivial
  | N :: ns, Q, ⟨hN, hr, hm, hok⟩ => ⟨hN, hr, hm, good_of_ok ns (Q ^ (N + 1)) (ok_pow ns Q (N + 1) hok)⟩

/-- **Fields with ℓ ∣ |F^×|.** -/
theorem ell_field (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (ns : List Nat)
    (hok : Ok ns (LibEulerCrit.k m + 1)) (ℓ : Nat) (hℓ : ∃ M, (LibEulerCrit.k m + 1) ^ prodE ns = ℓ * M + 1) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = LibEulerCrit.k m ∧ ∃ M, usz G = ℓ * M := by
  have hU : usz (LibFpData.fpData m hp) + 1 = LibEulerCrit.k m + 1 := by
    show (erase _ _ _).length + 1 = _; rw [LibFpData.fpData_U]
  have hg : Good ns (usz (LibFpData.fpData m hp) + 1) := by rw [hU]; exact good_of_ok ns _ hok
  obtain ⟨T, G, hpG, hG⟩ := tower ns (LibFpData.fpData m hp) hg
  obtain ⟨M, hM⟩ := hℓ
  refine ⟨T, G, hpG, M, Nat.succ.inj ?_⟩
  show usz G + 1 = ℓ * M + 1
  rw [hG, hU, hM]

end LibKumEll

#print axioms LibKumEll.ok_pow
#print axioms LibKumEll.good_of_ok
#print axioms LibKumEll.ell_field
