/-
  lib/acc/AccZsPrefix.lean — T46 shared library, P vs NP cell 5' (round 812). **Zero-sum blocks of bounded length.**
  For a sequence of vectors v i j (element i, coordinate j < k) and a modulus m > 0, some contiguous block
  [s, s + r) with 0 < r and s + r <= m^k has all coordinate sums divisible by m (zs_block). Prefix sums are coded by
  AccDavBound.code; AccPhpEq.php_eq gives two equal codes. This is the block source for the cluster pair property
  (weights mod 3 in every gate of a cluster: m = 3, k = number of gates). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixCluVanish
import lib.acc.AccDavBound
namespace LibAccZsPrefix
set_option autoImplicit false
open LibAccDavBound (code code_lt code_inj md_cancel)

def psum (v : Nat → Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | u + 1 => psum v j u + v u j

def bsum (v : Nat → Nat → Nat) (j s : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => bsum v j s r + v (s + r) j

theorem psum_split (v : Nat → Nat → Nat) (j s : Nat) : ∀ r, psum v j (s + r) = psum v j s + bsum v j s r
  | 0 => rfl
  | r + 1 => by
    show psum v j (s + r) + v (s + r) j = psum v j s + (bsum v j s r + v (s + r) j)
    rw [psum_split v j s r, Nat.add_assoc]

/-- **A zero-sum block of length at most m^k.** -/
theorem zs_block (m k : Nat) (hm : 0 < m) (v : Nat → Nat → Nat) :
    ∃ s r, 0 < r ∧ s + r ≤ m ^ k ∧ ∀ j, j < k → m ∣ bsum v j s r := by
  let c : Nat → Nat := fun u => code m (fun j => psum v j u) k
  have hc : ∀ i, i ≤ m ^ k → c i < m ^ k := fun i _ => code_lt m hm _ k
  obtain ⟨i, t, hit, ht, he⟩ := LibAccPhpEq.php_eq (m ^ k) c hc
  obtain ⟨d, hd⟩ := Nat.le.dest hit
  refine ⟨i, d + 1, Nat.succ_pos d, ?_, ?_⟩
  · have e : i + (d + 1) = t := by rw [← hd, Nat.succ_add, ← Nat.add_succ]
    rw [e]; exact ht
  · intro j hj
    have e : i + (d + 1) = t := by rw [← hd, Nat.succ_add, ← Nat.add_succ]
    have hr := code_inj m hm _ _ k he j hj
    have hr' : LibMod.md m (psum v j i) = LibMod.md m (psum v j (i + (d + 1))) := by rw [e]; exact hr
    rw [psum_split v j i (d + 1)] at hr'
    exact md_cancel m hm _ _ hr'.symm

end LibAccZsPrefix

#print axioms LibAccZsPrefix.psum
#print axioms LibAccZsPrefix.bsum
#print axioms LibAccZsPrefix.psum_split
#print axioms LibAccZsPrefix.zs_block
