/-
  lib/acc/AccFieldCost10.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 field-build count F10: the
  size of the tower behind ffD k f. Its exponent is at most TD f f ≤ (2f)^K once f ≤ 2^K (AccFieldCost1/2), its
  characteristic stays k + 1, so
      |degD (baseD k) f f| ≤ (k + 1)^((2f)^K)                                                 (top_sz)
  — the quasi-polynomial size of the build (2^{(log B)^{O(log log B)}} for p^f ≈ B) that ffCost_top turns into the
  explicit field-build cost.
    sz_eq, pow_mono, top_sz
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost9

namespace LibAccFieldCost10
open LibKumTower LibKumTowerList LibAccFieldTowerD LibAccFieldCost1 LibAccFieldCost2 LibAccFieldCost7

theorem sz_eq {R : Type} (F : FFData R) : sz F = (F.p1 + 1) ^ F.e := F.hQ

theorem pow_mono (a : Nat) (ha : 1 ≤ a) (m : Nat) : ∀ d, a ^ m ≤ a ^ (m + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    show a ^ m ≤ a ^ (m + d) * a
    exact Nat.le_trans (pow_mono a ha m d) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ ha))

theorem pow_mono' (a : Nat) (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) : a ^ m ≤ a ^ n :=
  match Nat.le.dest h with
  | ⟨d, hd⟩ => by rw [← hd]; exact pow_mono a ha m d

/-- **The tower size.** -/
theorem top_sz (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (f K : Nat) (hf : 1 ≤ f) (hK : f ≤ 2 ^ K) :
    sz (degD (baseD k hp).2 f f).2 ≤ (k + 1) ^ ((2 * f) ^ K) := by
  have hb := base_spec k hk hp
  have hd := (deg_spec (baseD k hp).2 hb.2 f f (Nat.le_refl f) hf).1
  rw [sz_eq, hd, hb.1]
  have he : (degD (baseD k hp).2 f f).2.e ≤ (2 * f) ^ K := by
    refine Nat.le_trans (degD_e_le (baseD k hp).2 f f) ?_
    rw [hb.2, Nat.one_mul]
    exact TD_le K f f hf hK
  exact pow_mono' (k + 1) (Nat.succ_pos k) he

end LibAccFieldCost10

#print axioms LibAccFieldCost10.sz_eq
#print axioms LibAccFieldCost10.pow_mono
#print axioms LibAccFieldCost10.pow_mono'
#print axioms LibAccFieldCost10.top_sz
