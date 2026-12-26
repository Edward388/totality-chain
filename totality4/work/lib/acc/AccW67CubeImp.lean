/-
  lib/acc/AccW67CubeImp.lean — T46 shared library, P vs NP cell 5' (round 1399). **The cube statement gives the wire
  gap.** CubeB2 (AccW67Cube, open) implies W67F: every circuit of the w67_cube model that computes the second count bit
  has n^e <= C' (W + 1)^f with f < e, W the wires of weight not 0 mod 6 (cube_w67, C' = 194^f C). The cube bound of
  w67_cube at hh = floor(m/2) gives m m <= 192 W_m + 1 (sq_bound), and W_m <= W (wires_len). W67F is wall W67 in the
  function model. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW67Cube
namespace LibAccW67CubeImp
set_option autoImplicit false
open LibMod (md)
open LibAccSubXorTop (b2f)
open LibAccSubXor (cntB)
open LibAccW65Stmt (wiresM)
open LibAccDep2Sep (gsum)
open LibAccW67Cube (gv onC CubeB2 w67_cube)

/-- **W67F (open statement, not a proof):** wall W67 in the function model of w67_cube. -/
def W67F : Prop := ∃ C e f : Nat, f < e ∧ ∀ (n r : Nat) (a : Nat → Nat → Nat) (c : Nat → Nat) (psi : Nat → Bool),
  (∀ x : Nat → Bool, psi (md 6 (onC (gv a c n) x r)) = b2f (cntB x n)) →
    n ^ e ≤ C * (wiresM (fun g i => md 6 (a g i)) r n + 1) ^ f

theorem gsum_len (f : Nat → Nat) (m : Nat) : ∀ j, gsum f m ≤ gsum f (m + j)
  | 0 => Nat.le_refl _
  | j + 1 => Nat.le_trans (gsum_len f m j) (Nat.le_add_right _ _)

theorem gmono (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) : ∀ r, gsum f r ≤ gsum g r
  | 0 => Nat.le_refl 0
  | r + 1 => Nat.add_le_add (gmono f g h r) (h r)

theorem wires_len (a : Nat → Nat → Nat) (r m n : Nat) (h : m ≤ n) : wiresM a r m ≤ wiresM a r n := by
  obtain ⟨j, hj⟩ := Nat.le.dest h
  rw [← hj]
  exact gmono _ _ (fun g => gsum_len _ m j) r

theorem sq_bound (m W : Nat) (hb : ∀ hh, hh ≤ m → hh * (m - hh) ≤ 48 * W) : m * m ≤ 192 * W + 1 := by
  obtain ⟨k, hk⟩ := LibAccW65Proof.halves m
  match hk with
  | .inl e =>
    have h1 := hb k (by rw [e]; exact Nat.le_add_right k k)
    rw [e, LibAccW65Sum.add_sub_l k k] at h1
    have e2 : (k + k) * (k + k) = 4 * (k * k) := by lib_nat
    have e3 : 4 * (48 * W) = 192 * W := by generalize W = w; lib_nat
    rw [e, e2]
    exact Nat.le_trans (e3 ▸ Nat.mul_le_mul_left 4 h1) (Nat.le_add_right _ 1)
  | .inr e =>
    have h1 := hb k (by rw [e]; exact Nat.le_trans (Nat.le_add_right k k) (Nat.le_succ _))
    rw [e, show k + k + 1 = k + (k + 1) from rfl, LibAccW65Sum.add_sub_l k (k + 1)] at h1
    have e2 : (k + k + 1) * (k + k + 1) = 4 * (k * (k + 1)) + 1 := by lib_nat
    have e3 : 4 * (48 * W) = 192 * W := by generalize W = w; lib_nat
    rw [e, e2]
    exact Nat.add_le_add_right (e3 ▸ Nat.mul_le_mul_left 4 h1) 1

theorem pw_mono (a b : Nat) (h : a ≤ b) : ∀ f, a ^ f ≤ b ^ f
  | 0 => Nat.le_refl 1
  | f + 1 => Nat.mul_le_mul (pw_mono a b h f) h

theorem pw_mul (a b : Nat) : ∀ f, (a * b) ^ f = a ^ f * b ^ f
  | 0 => rfl
  | f + 1 => by
    show (a * b) ^ f * (a * b) = a ^ f * a * (b ^ f * b)
    rw [pw_mul a b f]
    generalize a ^ f = A
    generalize b ^ f = B
    lib_nat

theorem lin_step (m W Wm : Nat) (hsq : m * m ≤ 192 * Wm + 1) (hw : Wm ≤ W) : m * m + W + 1 ≤ 194 * (W + 1) := by
  have h1 : m * m + W + 1 ≤ 192 * W + 1 + W + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans hsq (Nat.add_le_add_right (Nat.mul_le_mul_left 192 hw) 1)) W) 1
  refine Nat.le_trans h1 (Nat.le.intro (k := W + 192) ?_)
  generalize W = w
  lib_nat

/-- **cube_w67**: the open cube statement CubeB2 implies the wire gap W67F. -/
theorem cube_w67 (h : CubeB2) : W67F :=
  match h with
  | ⟨C, e, f, hfe, hc⟩ => ⟨C * 194 ^ f, e, f, hfe, fun n r a c psi hC => by
      obtain ⟨m, r0, x0, hmn, hR, hb⟩ := hc n r a c psi hC
      have hsq := sq_bound m (wiresM (fun g i => md 6 (a g i)) r m)
        (fun hh hhm => w67_cube n m r r0 a c psi x0 hmn hC hR hh hhm)
      have hl := lin_step m (wiresM (fun g i => md 6 (a g i)) r n) _ hsq (wires_len _ r m n hmn)
      refine Nat.le_trans hb (Nat.le_trans (Nat.mul_le_mul_left C (pw_mono _ _ hl f)) ?_)
      rw [pw_mul]
      generalize 194 ^ f = P
      generalize (wiresM (fun g i => md 6 (a g i)) r n + 1) ^ f = Q
      exact Nat.le_of_eq (by lib_nat)⟩

end LibAccW67CubeImp

#print axioms LibAccW67CubeImp.W67F
#print axioms LibAccW67CubeImp.gsum_len
#print axioms LibAccW67CubeImp.gmono
#print axioms LibAccW67CubeImp.wires_len
#print axioms LibAccW67CubeImp.sq_bound
#print axioms LibAccW67CubeImp.pw_mono
#print axioms LibAccW67CubeImp.pw_mul
#print axioms LibAccW67CubeImp.lin_step
#print axioms LibAccW67CubeImp.cube_w67
