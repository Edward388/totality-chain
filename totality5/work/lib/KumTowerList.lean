/-
  lib/KumTowerList.lean — T46 shared library (G1591): iterate the Kummer step along a list of prime degrees.
  For degrees r_i = N_i + 1 with r_i ∣ Q_i − 1 at each stage (Q_0 = |F|, Q_{i+1} = Q_i^{r_i}) there is finite-field data
  of order Q_0^{Π r_i} — the arithmetic condition only, no reference to the intermediate rings.

    Good ns Q      the stagewise condition;   prodE ns = Π (N_i + 1)
    tower          FFData F, Good ns (|U_F| + 1)  ⇒  ∃ T, ∃ G : FFData T, |U_G| + 1 = (|U_F| + 1)^(prodE ns)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumTower

namespace LibKumTowerList
open LibKumUnits LibKumTower

def Good : List Nat → Nat → Prop
  | [], _ => True
  | N :: ns, Q => 1 ≤ N ∧ LibZp.Prime1 N ∧ (∃ m, Q = (N + 1) * m + 1) ∧ Good ns (Q ^ (N + 1))

def prodE : List Nat → Nat
  | [] => 1
  | N :: ns => (N + 1) * prodE ns

def usz {R : Type} (F : FFData R) : Nat := (erase F.dec F.K.zero F.els).length

/-- **Towers of Kummer steps.** -/
theorem tower : ∀ (ns : List Nat) {R : Type} (F : FFData R), Good ns (usz F + 1) →
    ∃ T : Type, ∃ G : FFData T, G.p1 = F.p1 ∧ usz G + 1 = (usz F + 1) ^ (prodE ns)
  | [], R, F, _ => ⟨R, F, rfl, by show usz F + 1 = (usz F + 1) ^ 0 * (usz F + 1); show _ = 1 * _; lib_nat⟩
  | N :: ns, _, F, ⟨hN, hr, ⟨m, hm⟩, hg⟩ => by
    have hUm : usz F = (N + 1) * m := Nat.succ.inj hm
    obtain ⟨G1, hp1, h1⟩ := kum_step F N hN hr m hUm
    have hg' : Good ns (usz G1 + 1) := by
      show Good ns ((erase G1.dec G1.K.zero G1.els).length + 1)
      rw [h1]; exact hg
    obtain ⟨T, G, hpG, hG⟩ := tower ns G1 hg'
    refine ⟨T, G, hpG.trans hp1, ?_⟩
    rw [hG]
    show ((erase G1.dec G1.K.zero G1.els).length + 1) ^ prodE ns = (usz F + 1) ^ ((N + 1) * prodE ns)
    rw [h1]; exact pow_pow _ _ _

end LibKumTowerList

#print axioms LibKumTowerList.tower
