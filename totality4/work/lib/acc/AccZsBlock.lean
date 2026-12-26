/-
  lib/acc/AccZsBlock.lean — T46 shared library, P vs NP cell 5' (round 870). **Zero-sum input blocks fool MOD_6
  gates.** For disjoint inputs y, z (y_k and z_k never both true), the weighted count of y or z is the sum of the two
  counts (sw_disj, cnt_disj). If z has weighted count 0 mod 6 in every gate, an XOR-of-MOD_6 circuit (any weights)
  takes the same value on y and on y or z (zs_same). For the second count bit this forces b2(|y| + |z|) = b2(|y|)
  (zs_b2); a block z with |z| = 4k + 2 is therefore impossible (zs_two). This is the reduction behind W65zs: zero-sum
  subsets of size not divisible by 4 among the weight columns bound the number of gates from below.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW65Full
namespace LibAccZsBlock
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)

theorem sw_disj (a : Nat → Nat) (y z : Nat → Bool) (hd : ∀ k, (y k && z k) = false) :
    ∀ n, sw a (fun k => y k || z k) n = sw a y n + sw a z n
  | 0 => rfl
  | n + 1 => by
    show sw a (fun k => y k || z k) n + cond (y n || z n) (a n) 0 = sw a y n + cond (y n) (a n) 0 + (sw a z n + cond (z n) (a n) 0)
    rw [sw_disj a y z hd n]
    have h := hd n
    cases hy : y n <;> cases hz : z n
    · show _ + 0 = _ + 0 + (_ + 0); generalize sw a y n = A; generalize sw a z n = B; lib_nat
    · show _ + a n = _ + 0 + (_ + a n); generalize sw a y n = A; generalize sw a z n = B; lib_nat
    · show _ + a n = _ + a n + (_ + 0); generalize sw a y n = A; generalize sw a z n = B; lib_nat
    · rw [hy, hz] at h; exact Bool.noConfusion h

theorem cnt_disj (y z : Nat → Bool) (hd : ∀ k, (y k && z k) = false) :
    ∀ n, cntB (fun k => y k || z k) n = cntB y n + cntB z n
  | 0 => rfl
  | n + 1 => by
    show cntB (fun k => y k || z k) n + cond (y n || z n) 1 0 = cntB y n + cond (y n) 1 0 + (cntB z n + cond (z n) 1 0)
    rw [cnt_disj y z hd n]
    have h := hd n
    cases hy : y n <;> cases hz : z n
    · show _ + 0 = _ + 0 + (_ + 0); generalize cntB y n = A; generalize cntB z n = B; lib_nat
    · show _ + 1 = _ + 0 + (_ + 1); generalize cntB y n = A; generalize cntB z n = B; lib_nat
    · show _ + 1 = _ + 1 + (_ + 0); generalize cntB y n = A; generalize cntB z n = B; lib_nat
    · rw [hy, hz] at h; exact Bool.noConfusion h

theorem six_pos : 0 < 6 := Nat.succ_pos 5

theorem md6_shift (A B : Nat) (hB : md 6 B = 0) : md 6 (A + B) = md 6 A := by
  rw [LibMod.md_add six_pos A B, hB, Nat.add_zero, LibMod.md_md six_pos]

theorem xsF_congr (F G : Nat → (Nat → Bool) → Bool) (y y' : Nat → Bool) (h : ∀ g, F g y = G g y') :
    ∀ r, xsF F r y = xsF G r y'
  | 0 => rfl
  | r + 1 => by
    show xor (xsF F r y) (F r y) = xor (xsF G r y') (G r y')
    rw [xsF_congr F G y y' h r, h r]

/-- **A zero-sum block does not change an XOR-of-MOD_6 circuit.** -/
theorem zs_same (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (y z : Nat → Bool)
    (hd : ∀ k, (y k && z k) = false) (hz : ∀ g, md 6 (sw (a g) z n) = 0) :
    xsF (fun g y => h g (md 6 (sw (a g) y n))) r (fun k => y k || z k) = xsF (fun g y => h g (md 6 (sw (a g) y n))) r y :=
  xsF_congr _ _ _ _ (fun g => by
    show h g (md 6 (sw (a g) (fun k => y k || z k) n)) = h g (md 6 (sw (a g) y n))
    rw [sw_disj (a g) y z hd n, md6_shift _ _ (hz g)]) r

/-- **For the second count bit: b2(|y| + |z|) = b2(|y|).** -/
theorem zs_b2 (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (y z : Nat → Bool) (hd : ∀ k, (y k && z k) = false) (hz : ∀ g, md 6 (sw (a g) z n) = 0) :
    b2f (cntB y n + cntB z n) = b2f (cntB y n) := by
  rw [← cnt_disj y z hd n, ← hC, ← hC]
  exact zs_same n r h a y z hd hz

theorem cntB_f : ∀ n, cntB (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by show cntB (fun _ => false) n + 0 = 0; rw [cntB_f n]

theorem b2_4k2 : ∀ k, b2f (4 * k + 2) = true
  | 0 => rfl
  | k + 1 => by
    show b2f (4 * k + 2 + 4) = true
    exact b2_4k2 k

/-- **No zero-sum block of size 4k + 2.** -/
theorem zs_two (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (z : Nat → Bool) (hz : ∀ g, md 6 (sw (a g) z n) = 0) (k : Nat) (hk : cntB z n = 4 * k + 2) : False := by
  have q := zs_b2 n r h a hC (fun _ => false) z (fun _ => rfl) hz
  rw [cntB_f n, Nat.zero_add, hk, b2_4k2] at q
  exact Bool.noConfusion q

end LibAccZsBlock

#print axioms LibAccZsBlock.sw_disj
#print axioms LibAccZsBlock.cnt_disj
#print axioms LibAccZsBlock.six_pos
#print axioms LibAccZsBlock.md6_shift
#print axioms LibAccZsBlock.xsF_congr
#print axioms LibAccZsBlock.zs_same
#print axioms LibAccZsBlock.zs_b2
#print axioms LibAccZsBlock.cntB_f
#print axioms LibAccZsBlock.b2_4k2
#print axioms LibAccZsBlock.zs_two
