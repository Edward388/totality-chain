/-
  lib/acc/AccSubXorTop.lean — T46 shared library, P vs NP cell 5' (round 540). Subset XOR is linear: it distributes
  over xor (subX_xor) and over an XOR of r gates (subX_xs). The second count bit B2 has vanishing subset XOR over
  any d >= 3 inputs (subX_b2), since its third mod-2 difference is zero (b2_d3).
    subX_xor, xsF, subX_xs, b2f, b2_step2, b2_d3, sub_false, sub_b2, subX_b2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubXor2
namespace LibAccSubXorTop
set_option autoImplicit false
open LibAccSubXor (upd subX cntB sub sub_congr' subx_cnt)

theorem subX_xor : ∀ (k : Nat) (f g : (Nat → Bool) → Bool) (x : Nat → Bool),
    subX k (fun y => xor (f y) (g y)) x = xor (subX k f x) (subX k g x)
  | 0, _, _, _ => rfl
  | k + 1, f, g, x => by
    show xor (subX k (fun y => xor (f y) (g y)) (upd x k false)) (subX k (fun y => xor (f y) (g y)) (upd x k true))
      = xor (xor (subX k f (upd x k false)) (subX k f (upd x k true))) (xor (subX k g (upd x k false)) (subX k g (upd x k true)))
    rw [subX_xor k f g, subX_xor k f g]
    cases subX k f (upd x k false) <;> cases subX k f (upd x k true) <;>
      cases subX k g (upd x k false) <;> cases subX k g (upd x k true) <;> rfl

/-- XOR of r gate functions. -/
def xsF (F : Nat → (Nat → Bool) → Bool) : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | r + 1, y => xor (xsF F r y) (F r y)

theorem subX_false : ∀ (k : Nat) (x : Nat → Bool), subX k (fun _ => false) x = false
  | 0, _ => rfl
  | k + 1, x => by
    show xor (subX k (fun _ => false) (upd x k false)) (subX k (fun _ => false) (upd x k true)) = false
    rw [subX_false k, subX_false k]; rfl

/-- **Subset XOR of an XOR of r gates is the XOR of the gates' subset XORs.** -/
theorem subX_xs (F : Nat → (Nat → Bool) → Bool) (k : Nat) (x : Nat → Bool) : ∀ r,
    subX k (xsF F r) x = xsF (fun g _ => subX k (F g) x) r x
  | 0 => subX_false k x
  | r + 1 => by
    show subX k (fun y => xor (xsF F r y) (F r y)) x = xor (xsF (fun g _ => subX k (F g) x) r x) (subX k (F r) x)
    rw [subX_xor, subX_xs F k x r]

/-- The second count bit: true at counts 2, 3 mod 4. -/
def b2f : Nat → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => true
  | m + 4 => b2f m

theorem b2_step2 : ∀ m, xor (b2f m) (b2f (m + 2)) = true
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | m + 4 => b2_step2 m

theorem b2_d3 (m : Nat) :
    xor (xor (xor (b2f m) (b2f (m + 1))) (xor (b2f (m + 1)) (b2f (m + 2))))
      (xor (xor (b2f (m + 1)) (b2f (m + 2))) (xor (b2f (m + 2)) (b2f (m + 3)))) = false := by
  have a := b2_step2 m
  have b := b2_step2 (m + 1)
  revert a b
  cases b2f m <;> cases b2f (m + 1) <;> cases b2f (m + 2) <;> cases b2f (m + 1 + 2) <;>
    intro a b <;> first | rfl | exact Bool.noConfusion a | exact Bool.noConfusion b

theorem sub_false : ∀ k, sub k (fun _ => false) = false
  | 0 => rfl
  | k + 1 => sub_congr' k _ _ (fun _ => rfl) |>.trans (sub_false k)

theorem sub_b2 (c k : Nat) : sub (k + 3) (fun w => b2f (c + w)) = false := by
  show sub k _ = false
  refine Eq.trans (sub_congr' k _ (fun _ => false) (fun w => ?_)) (sub_false k)
  show xor (xor (xor (b2f (c + w)) (b2f (c + (w + 1)))) (xor (b2f (c + (w + 1))) (b2f (c + (w + 1 + 1)))))
      (xor (xor (b2f (c + (w + 1))) (b2f (c + (w + 1 + 1)))) (xor (b2f (c + (w + 1 + 1))) (b2f (c + (w + 1 + 1 + 1))))) = false
  exact b2_d3 (c + w)

/-- **The second count bit has subset XOR false over any d >= 3 inputs.** -/
theorem subX_b2 (c k : Nat) (x : Nat → Bool) :
    subX (k + 3) (fun y => b2f (c + cntB y (k + 3))) x = false := by
  rw [subx_cnt]; exact sub_b2 c k

end LibAccSubXorTop

#print axioms LibAccSubXorTop.subX_xor
#print axioms LibAccSubXorTop.subX_false
#print axioms LibAccSubXorTop.subX_xs
#print axioms LibAccSubXorTop.b2_step2
#print axioms LibAccSubXorTop.b2_d3
#print axioms LibAccSubXorTop.sub_false
#print axioms LibAccSubXorTop.sub_b2
#print axioms LibAccSubXorTop.subX_b2
