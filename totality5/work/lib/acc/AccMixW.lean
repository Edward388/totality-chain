/-
  lib/acc/AccMixW.lean — T46 shared library, P vs NP cell 5' (round 777). **The space W of reduced coefficients.**
  Wp f says f v + f (v+2) + f (v+4) = 0 for all v. For g of period 6, Dw 2 g has Wp (Wp_D2), Wp is kept by every Dw w
  (Wp_Dw) and so P_(N+2) = D1^(N+2) g has Wp (Wp_pow). On period-6 functions with Wp, D1^6 is the identity (pow6_id),
  so D1^(k+6) f = D1^k f there (pow_mod6). These are the facts that move a mixed-weight gate's coefficients into the
  table of AccMixWin. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixWin
namespace LibAccMixW
set_option autoImplicit false
open LibAccMixDiff (Dw Dpow Dw_congr Dpow_congr Per6 Dw_per Dpow_per)
open LibAccMixPow (Dpow_add D1_D1 Dw_double Dw2_pow Dw4_pow)

def Wp (f : Nat → Bool) : Prop := ∀ v, xor (xor (f v) (f (v + 2))) (f (v + 4)) = false

theorem Wp_congr (f f' : Nat → Bool) (h : ∀ v, f v = f' v) (hf : Wp f) : Wp f' := fun v => by
  rw [← h, ← h, ← h]; exact hf v

theorem Wp_D2 (g : Nat → Bool) (hg : Per6 g) : Wp (Dw 2 g) := fun v => by
  show xor (xor (xor (g v) (g (v + 2))) (xor (g (v + 2)) (g (v + 2 + 2)))) (xor (g (v + 4)) (g (v + 4 + 2))) = false
  have e1 : v + 2 + 2 = v + 4 := rfl
  have e2 : v + 4 + 2 = v + 6 := rfl
  rw [e1, e2, hg v]
  cases g v <;> cases g (v + 2) <;> cases g (v + 4) <;> rfl

theorem Wp_Dw (w : Nat) (f : Nat → Bool) (hf : Wp f) : Wp (Dw w f) := fun v => by
  show xor (xor (xor (f v) (f (v + w))) (xor (f (v + 2)) (f (v + 2 + w)))) (xor (f (v + 4)) (f (v + 4 + w))) = false
  have a := hf v
  have b := hf (v + w)
  rw [Nat.add_right_comm v 2 w, Nat.add_right_comm v 4 w]
  revert a b
  cases f v <;> cases f (v + w) <;> cases f (v + 2) <;> cases f (v + w + 2) <;> cases f (v + 4) <;> cases f (v + w + 4) <;>
    intro a b <;> first | rfl | exact absurd a (by decide) | exact absurd b (by decide)

theorem Wp_Dpow (w : Nat) : ∀ k (f : Nat → Bool), Wp f → Wp (Dpow w k f)
  | 0, _, hf => hf
  | k + 1, f, hf => Wp_Dw w _ (Wp_Dpow w k f hf)

/-- **P_(N+2) lies in W.** -/
theorem Wp_pow (g : Nat → Bool) (hg : Per6 g) (N : Nat) : Wp (Dpow 1 (N + 2) g) := by
  have e : ∀ v, Dpow 1 N (Dw 2 g) v = Dpow 1 (N + 2) g v := by
    intro v
    rw [Dpow_add 1 g N 2 v]
    exact Dpow_congr 1 N _ _ (fun u => Dw2_pow g u) v
  exact Wp_congr _ _ e (Wp_Dpow 1 N _ (Wp_D2 g hg))

/-- **D1^6 is the identity on W.** -/
theorem pow6_id (f : Nat → Bool) (hf : Per6 f) (hw : Wp f) (v : Nat) : Dpow 1 6 f v = f v := by
  rw [Dpow_add 1 f 4 2 v, ← Dw4_pow, Dw_congr 4 _ _ (fun u => (Dw2_pow f u).symm)]
  show xor (xor (f v) (f (v + 2))) (xor (f (v + 4)) (f (v + 4 + 2))) = f v
  have e : v + 4 + 2 = v + 6 := rfl
  rw [e, hf v]
  have a := hw v
  revert a
  cases f v <;> cases f (v + 2) <;> cases f (v + 4) <;> intro a <;> first | rfl | exact absurd a (by decide)

theorem pow_mod6 (f : Nat → Bool) (hf : Per6 f) (hw : Wp f) (k v : Nat) : Dpow 1 (k + 6) f v = Dpow 1 k f v := by
  rw [Dpow_add 1 f k 6 v]
  exact Dpow_congr 1 k _ _ (fun u => pow6_id f hf hw u) v

end LibAccMixW

#print axioms LibAccMixW.Wp
#print axioms LibAccMixW.Wp_congr
#print axioms LibAccMixW.Wp_D2
#print axioms LibAccMixW.Wp_Dw
#print axioms LibAccMixW.Wp_Dpow
#print axioms LibAccMixW.Wp_pow
#print axioms LibAccMixW.pow6_id
#print axioms LibAccMixW.pow_mod6
