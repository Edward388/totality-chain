/-
  lib/acc/AccFieldCost69.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F69: the bit-length
  expression of sat_save_bits / sat_save_depth (AccFieldCost63, AccFieldCost65) as one function
      Hb v s l g c x w q m β γ T L = (1+v+s) + (s+l+g+c+β·T·2^(γL)+x+w+3) + (s+β·T·2^(γL)) + (q+3+s+m) + 3,
  T = 3^J, and its monotonicity in every argument (Hb_mono), so each bit length may be replaced by an upper bound.
    Hb, pow2m_mono, Hb_mono
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost68

namespace LibAccFieldCost69
open LibAccFieldCost23

/-- the bit-length expression. -/
def Hb (v s l g c x w q m β γ T L : Nat) : Nat :=
  (1 + v + s) + (s + l + g + c + β * T * 2 ^ (γ * L) + x + w + 3) + (s + β * T * 2 ^ (γ * L)) + (q + 3 + s + m) + 3

theorem pow2m_mono {γ γ' L L' : Nat} (h1 : γ ≤ γ') (h2 : L ≤ L') : 2 ^ (γ * L) ≤ 2 ^ (γ' * L') :=
  pow2_mono (Nat.mul_le_mul h1 h2)

/-- **Hb is monotone.** -/
theorem Hb_mono {v s l g c x w q m β γ T L v' s' l' g' c' x' w' q' m' β' γ' T' L' : Nat}
    (hv : v ≤ v') (hs : s ≤ s') (hl : l ≤ l') (hg : g ≤ g') (hc : c ≤ c') (hx : x ≤ x') (hw : w ≤ w') (hq : q ≤ q')
    (hm : m ≤ m') (hβ : β ≤ β') (hγ : γ ≤ γ') (hT : T ≤ T') (hL : L ≤ L') :
    Hb v s l g c x w q m β γ T L ≤ Hb v' s' l' g' c' x' w' q' m' β' γ' T' L' := by
  unfold Hb
  have hP : β * T * 2 ^ (γ * L) ≤ β' * T' * 2 ^ (γ' * L') :=
    Nat.mul_le_mul (Nat.mul_le_mul hβ hT) (pow2m_mono hγ hL)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left hv 1) hs)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add hs hl) hg) hc) hP) hx) hw) 3))
    (Nat.add_le_add hs hP))
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hq 3) hs) hm)) 3

end LibAccFieldCost69

#print axioms LibAccFieldCost69.pow2m_mono
#print axioms LibAccFieldCost69.Hb_mono
