/-
  lib/acc/AccMixDiff.lean — T46 shared library, P vs NP cell 5' (round 772). **Difference operators of mixed-weight
  gates.** Dw w f v = f v xor f (v + w). They commute (Dw_comm), respect pointwise equality (Dw_congr) and shifts
  (Dw_shift); on functions of period 6, Dw 5 and Dw 4 are shifts of Dw 1 and Dw 2 (Dw5, Dw4) and Dw (w + 6) = Dw w.
  Every iterated difference DL ws g with steps in {1, 2, 4, 5} equals Dpow 1 (A) (Dpow 2 (B) g) read at a shift, where
  A counts the steps 1 and 5, B the steps 2 and 4, and the shift is 5 (#5) + 4 (#4) (DL_reduce). So the F_2
  coefficients of a mixed-weight MOD_6 gate depend only on A, B and the shift mod 6.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixCoef
namespace LibAccMixDiff
set_option autoImplicit false
open LibAccMixCoef (DL)

def Dw (w : Nat) (f : Nat → Bool) : Nat → Bool := fun v => xor (f v) (f (v + w))

def Dpow (w : Nat) : Nat → (Nat → Bool) → Nat → Bool
  | 0, f => f
  | k + 1, f => Dw w (Dpow w k f)

theorem DL_cons (w : Nat) (ws : List Nat) (g : Nat → Bool) (v : Nat) : DL (w :: ws) g v = Dw w (DL ws g) v := rfl

theorem Dw_congr (w : Nat) (f f' : Nat → Bool) (h : ∀ v, f v = f' v) (v : Nat) : Dw w f v = Dw w f' v := by
  show xor (f v) (f (v + w)) = xor (f' v) (f' (v + w)); rw [h, h]

theorem Dpow_congr (w : Nat) : ∀ k (f f' : Nat → Bool), (∀ v, f v = f' v) → ∀ v, Dpow w k f v = Dpow w k f' v
  | 0, _, _, h, v => h v
  | k + 1, f, f', h, v => Dw_congr w _ _ (Dpow_congr w k f f' h) v

theorem Dw_comm (a b : Nat) (f : Nat → Bool) (v : Nat) : Dw a (Dw b f) v = Dw b (Dw a f) v := by
  show xor (xor (f v) (f (v + b))) (xor (f (v + a)) (f (v + a + b)))
    = xor (xor (f v) (f (v + a))) (xor (f (v + b)) (f (v + b + a)))
  rw [Nat.add_right_comm v a b]
  cases f v <;> cases f (v + a) <;> cases f (v + b) <;> cases f (v + b + a) <;> rfl

theorem Dw_Dpow (a b : Nat) : ∀ k (f : Nat → Bool) v, Dw a (Dpow b k f) v = Dpow b k (Dw a f) v
  | 0, _, _ => rfl
  | k + 1, f, v => by
    show Dw a (Dw b (Dpow b k f)) v = Dw b (Dpow b k (Dw a f)) v
    rw [Dw_comm]
    exact Dw_congr b _ _ (fun u => Dw_Dpow a b k f u) v

theorem Dw_shift (w c : Nat) (f : Nat → Bool) (v : Nat) : Dw w (fun u => f (u + c)) v = Dw w f (v + c) := by
  show xor (f (v + c)) (f (v + w + c)) = xor (f (v + c)) (f (v + c + w))
  rw [Nat.add_right_comm v w c]

theorem Dpow_shift (w c : Nat) : ∀ k (f : Nat → Bool) v, Dpow w k (fun u => f (u + c)) v = Dpow w k f (v + c)
  | 0, _, _ => rfl
  | k + 1, f, v => by
    show Dw w (Dpow w k (fun u => f (u + c))) v = Dw w (Dpow w k f) (v + c)
    rw [Dw_congr w _ (fun u => Dpow w k f (u + c)) (fun u => Dpow_shift w c k f u)]
    exact Dw_shift w c _ v

def Per6 (f : Nat → Bool) : Prop := ∀ v, f (v + 6) = f v

theorem Dw_per (w : Nat) (f : Nat → Bool) (hf : Per6 f) : Per6 (Dw w f) := fun v => by
  show xor (f (v + 6)) (f (v + 6 + w)) = xor (f v) (f (v + w))
  rw [Nat.add_right_comm v 6 w, hf, hf]

theorem Dpow_per (w : Nat) : ∀ k (f : Nat → Bool), Per6 f → Per6 (Dpow w k f)
  | 0, _, hf => hf
  | k + 1, f, hf => Dw_per w _ (Dpow_per w k f hf)

theorem Dw5 (f : Nat → Bool) (hf : Per6 f) (v : Nat) : Dw 5 f v = Dw 1 f (v + 5) := by
  show xor (f v) (f (v + 5)) = xor (f (v + 5)) (f (v + 5 + 1))
  rw [show v + 5 + 1 = v + 6 from rfl, hf v]
  cases f v <;> cases f (v + 5) <;> rfl

theorem Dw4 (f : Nat → Bool) (hf : Per6 f) (v : Nat) : Dw 4 f v = Dw 2 f (v + 4) := by
  show xor (f v) (f (v + 4)) = xor (f (v + 4)) (f (v + 4 + 2))
  rw [show v + 4 + 2 = v + 6 from rfl, hf v]
  cases f v <;> cases f (v + 4) <;> rfl

/-- The reduced form: steps 1 counted A times, steps 2 counted B times, read at shift c. -/
def Red (A B c : Nat) (g : Nat → Bool) : Nat → Bool := fun v => Dpow 1 A (Dpow 2 B g) (v + c)

def cntW (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => cond (Nat.beq x w) 1 0 + cntW w xs

theorem Red_per (A B c : Nat) (g : Nat → Bool) (hg : Per6 g) : Per6 (Red A B c g) := fun v => by
  show Dpow 1 A (Dpow 2 B g) (v + 6 + c) = Dpow 1 A (Dpow 2 B g) (v + c)
  rw [Nat.add_right_comm v 6 c]
  exact Dpow_per 1 A _ (Dpow_per 2 B g hg) (v + c)

theorem Dw_Red (w A B c : Nat) (g : Nat → Bool) (v : Nat) :
    Dw w (Red A B c g) v = Red A B c (Dw w g) v := by
  show xor (Dpow 1 A (Dpow 2 B g) (v + c)) (Dpow 1 A (Dpow 2 B g) (v + w + c))
    = Dpow 1 A (Dpow 2 B (Dw w g)) (v + c)
  rw [Nat.add_right_comm v w c]
  show Dw w (Dpow 1 A (Dpow 2 B g)) (v + c) = _
  rw [Dw_Dpow w 1 A]
  exact Dpow_congr 1 A _ _ (fun u => Dw_Dpow w 2 B g u) (v + c)

theorem step1 (g : Nat → Bool) (A B c v : Nat) : Red A B c (Dw 1 g) v = Red (A + 1) B c g v := by
  show Dpow 1 A (Dpow 2 B (Dw 1 g)) (v + c) = Dw 1 (Dpow 1 A (Dpow 2 B g)) (v + c)
  rw [Dw_Dpow 1 1 A]
  exact Dpow_congr 1 A _ _ (fun u => (Dw_Dpow 1 2 B g u).symm) (v + c)

theorem step2 (g : Nat → Bool) (A B c v : Nat) : Red A B c (Dw 2 g) v = Red A (B + 1) c g v := by
  show Dpow 1 A (Dpow 2 B (Dw 2 g)) (v + c) = Dpow 1 A (Dw 2 (Dpow 2 B g)) (v + c)
  exact Dpow_congr 1 A _ _ (fun u => (Dw_Dpow 2 2 B g u).symm) (v + c)

theorem step5 (g : Nat → Bool) (hg : Per6 g) (A B c v : Nat) : Red A B c (Dw 5 g) v = Red (A + 1) B (c + 5) g v := by
  show Dpow 1 A (Dpow 2 B (Dw 5 g)) (v + c) = Dpow 1 (A + 1) (Dpow 2 B g) (v + (c + 5))
  rw [Dpow_congr 1 A _ (fun u => Dpow 2 B (Dw 1 g) (u + 5)) (fun u => by
    rw [Dpow_congr 2 B _ (fun u' => Dw 1 g (u' + 5)) (fun u' => Dw5 g hg u') u]
    exact Dpow_shift 2 5 B (Dw 1 g) u) (v + c)]
  rw [Dpow_shift 1 5 A, ← Nat.add_assoc]
  have e := step1 g A B (c + 5) v
  exact e

theorem step4 (g : Nat → Bool) (hg : Per6 g) (A B c v : Nat) : Red A B c (Dw 4 g) v = Red A (B + 1) (c + 4) g v := by
  show Dpow 1 A (Dpow 2 B (Dw 4 g)) (v + c) = Dpow 1 A (Dpow 2 (B + 1) g) (v + (c + 4))
  rw [Dpow_congr 1 A _ (fun u => Dpow 2 B (Dw 2 g) (u + 4)) (fun u => by
    rw [Dpow_congr 2 B _ (fun u' => Dw 2 g (u' + 4)) (fun u' => Dw4 g hg u') u]
    exact Dpow_shift 2 4 B (Dw 2 g) u) (v + c)]
  rw [Dpow_shift 1 4 A, ← Nat.add_assoc]
  have e := step2 g A B (c + 4) v
  exact e

theorem Red_congr (A B c A' B' c' : Nat) (g : Nat → Bool) (v : Nat) (h1 : A = A') (h2 : B = B') (h3 : c = c') :
    Red A B c g v = Red A' B' c' g v := by rw [h1, h2, h3]

/-- **Reduction of iterated differences with steps in {1, 2, 4, 5}.** -/
theorem DL_reduce (g : Nat → Bool) (hg : Per6 g) : ∀ ws : List Nat, (∀ x, x ∈ ws → x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5) →
    ∀ v, DL ws g v = Red (cntW 1 ws + cntW 5 ws) (cntW 2 ws + cntW 4 ws) (5 * cntW 5 ws + 4 * cntW 4 ws) g v
  | [], _, v => rfl
  | x :: xs, hx, v => by
    have ih := DL_reduce g hg xs (fun y hy => hx y (List.Mem.tail x hy))
    rw [DL_cons, Dw_congr x _ _ ih v, Dw_Red]
    generalize e1 : cntW 1 xs = p1 at ⊢
    generalize e2 : cntW 2 xs = p2 at ⊢
    generalize e4 : cntW 4 xs = p4 at ⊢
    generalize e5 : cntW 5 xs = p5 at ⊢
    rcases hx x (List.Mem.head _) with h | h | h | h <;> subst h
    · rw [step1]
      show _ = Red ((1 + cntW 1 xs) + (0 + cntW 5 xs)) ((0 + cntW 2 xs) + (0 + cntW 4 xs)) (5 * (0 + cntW 5 xs) + 4 * (0 + cntW 4 xs)) g v
      rw [e1, e2, e4, e5]
      exact Red_congr _ _ _ _ _ _ g v (by lib_nat) (by lib_nat) (by lib_nat)
    · rw [step2]
      show _ = Red ((0 + cntW 1 xs) + (0 + cntW 5 xs)) ((1 + cntW 2 xs) + (0 + cntW 4 xs)) (5 * (0 + cntW 5 xs) + 4 * (0 + cntW 4 xs)) g v
      rw [e1, e2, e4, e5]
      exact Red_congr _ _ _ _ _ _ g v (by lib_nat) (by lib_nat) (by lib_nat)
    · rw [step4 g hg]
      show _ = Red ((0 + cntW 1 xs) + (0 + cntW 5 xs)) ((0 + cntW 2 xs) + (1 + cntW 4 xs)) (5 * (0 + cntW 5 xs) + 4 * (1 + cntW 4 xs)) g v
      rw [e1, e2, e4, e5]
      exact Red_congr _ _ _ _ _ _ g v (by lib_nat) (by lib_nat) (by lib_nat)
    · rw [step5 g hg]
      show _ = Red ((0 + cntW 1 xs) + (1 + cntW 5 xs)) ((0 + cntW 2 xs) + (0 + cntW 4 xs)) (5 * (1 + cntW 5 xs) + 4 * (0 + cntW 4 xs)) g v
      rw [e1, e2, e4, e5]
      exact Red_congr _ _ _ _ _ _ g v (by lib_nat) (by lib_nat) (by lib_nat)

end LibAccMixDiff

#print axioms LibAccMixDiff.Dw
#print axioms LibAccMixDiff.Dpow
#print axioms LibAccMixDiff.DL_cons
#print axioms LibAccMixDiff.Dw_congr
#print axioms LibAccMixDiff.Dpow_congr
#print axioms LibAccMixDiff.Dw_comm
#print axioms LibAccMixDiff.Dw_Dpow
#print axioms LibAccMixDiff.Dw_shift
#print axioms LibAccMixDiff.Dpow_shift
#print axioms LibAccMixDiff.Per6
#print axioms LibAccMixDiff.Dw_per
#print axioms LibAccMixDiff.Dpow_per
#print axioms LibAccMixDiff.Dw5
#print axioms LibAccMixDiff.Dw4
#print axioms LibAccMixDiff.Red
#print axioms LibAccMixDiff.cntW
#print axioms LibAccMixDiff.Red_per
#print axioms LibAccMixDiff.Dw_Red
#print axioms LibAccMixDiff.step1
#print axioms LibAccMixDiff.step2
#print axioms LibAccMixDiff.step5
#print axioms LibAccMixDiff.step4
#print axioms LibAccMixDiff.Red_congr
#print axioms LibAccMixDiff.DL_reduce
