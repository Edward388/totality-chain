/-
  T330 piece 3487. found/Pnp3487 -- chain 3, step 18t-11h-20x(c5d-11c): the slot-count term from the slot list.
  The slot-count term tFT (Pnp3050) counts slots by a stack run over the formula tokens, which has no direct value bound.
  The same number is 3 depth(2 (Lm + 1) |S|) for the slot list S itself, since |toSlots n f| = n + slF f (Pnp3050
  len_toSlots): tFS Lm S computes it with the length of S (den_tFS), so the layer list glOfT S ... (tFS Lm S) (Lm + 1)
  has the same value as the one with tFT (den_glS, same right-hand side as Pnp3342 den_glT). Its value bound follows
  from those of S and Lm (vb_tFS): the depth of P is at most P (depth_le, Pnp3486 inv_iter), so all numbers are at
  most M when 2 (l + 1) + 3, 3 P and (P + P + 2) + (P + P + 2) are, with P = 2 (l + 1) s.
    * depth_le (Pnp3088.map_len reused), tFS, den_tFS, den_glS, vb_tFS.
  CIC dependence: none.
-/
import found.Pnp3486
import found.Pnp3342
import found.Pnp3163
import found.Pnp3405
import found.Pnp3003
import found.Pnp3088
import lib.Semi
namespace Found.Pnp3487
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (lenT den_len)
open Found.Pnp3001 (VB)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3048 (mulT den_mulT depthT den_depthT iterS)
open Found.Pnp3304 (slTy encSl)
open Found.Pnp3306 (glTy encGL glOfT den_glOfT)
open Found.Pnp3486 (stc)
open LibAccToLC (toSlots)
open LibAccToLCGL (glOf)
open LibAccSymClosedMD (tF)
open LibAccAmpDepth (depth depthAux)

/-- the depth of P is at most P. -/
theorem depth_le (P : Nat) : depth P <= P := by
  show depthAux P P 0 <= P
  rw [← Found.Pnp3048.iter_depth P P 0]
  exact (Found.Pnp3486.inv_iter P P).2.2

section
variable {G : List Ty}

/-- the slot-count number from the slot list. -/
def tFS (Lm : Tm G .nat) (S : Tm G (.list slTy)) : Tm G .nat :=
  mulT (numT 3) (depthT (mulT (mulT (numT 2) (.succ Lm)) (lenT S)))

theorem den_tFS (n R : Nat) (ps : List Nat) (fac : Nat -> List (Nat × Nat)) (f : Found.Pnp815.AF) (Lm : Tm G .nat)
    (S : Tm G (.list slTy)) (r : Env G) (hS : den S r = (toSlots n R ps fac f).map encSl) :
    den (tFS Lm S) r = tF n R ps fac f (den Lm r) := by
  unfold tFS
  rw [den_mulT, den_numT, den_depthT, den_mulT, den_mulT, den_numT, den_len, hS, Found.Pnp3088.map_len]
  rfl

/-- **the layer list with the slot-count number from the slot list has the value of glT.** -/
theorem den_glS (n R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat)) (S : Tm G (.list slTy)) (r : Env G)
    (fac : Nat -> List (Nat × Nat)) (f : Found.Pnp815.AF)
    (hS : den S r = (toSlots (den n r) (den R r) (den ps r) fac f).map encSl) :
    den (glOfT S R ps kd B (tFS Lm S) (.succ Lm)) r =
      (glOf (toSlots (den n r) (den R r) (den ps r) fac f) (den R r) (den ps r) (den kd r) (den B r)
        (tF (den n r) (den R r) (den ps r) fac f (den Lm r)) (Nat.succ (den Lm r))).map encGL := by
  rw [den_glOfT _ _ _ _ _ _ _ r _ hS, den_tFS (den n r) (den R r) (den ps r) fac f Lm S r hS]
  rfl

theorem e3 (M : Nat) (h : 3 <= M) : 6 * 3 + 2 <= 6 * M + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 2

/-- **the value bound of the slot-count number from the slot list.** -/
theorem vb_tFS (W M : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (hS : stc M <= W) (Lm : Tm G .nat)
    (S : Tm G (.list slTy)) (r : Env G) (hLm : VB W Lm r) (hSv : VB W S r) (l s : Nat) (hl : den Lm r = l)
    (hs : (den S r).length = s) (hlM : 2 * (l + 1) + 3 <= M) (h3P : 3 * (2 * (l + 1) * s) <= M)
    (hPM : (2 * (l + 1) * s + 2 * (l + 1) * s + 2) + (2 * (l + 1) * s + 2 * (l + 1) * s + 2) <= M)
    (hsW : 6 * s + 2 <= W) : VB W (tFS Lm S) r := by
  have hM : 6 * M + 2 <= W := Found.Pnp3159.le3 (6 * M + 2) W h3
  have h2l : 2 * (l + 1) <= M := Nat.le_trans (Nat.le_add_right _ 3) hlM
  have hM3 : 3 <= M := Nat.le_trans (Nat.le_add_left 3 _) hlM
  have hW3 : 6 * 3 + 2 <= W := Nat.le_trans (e3 M hM3) hM
  have hW2 : 6 * 2 + 2 <= W := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_succ 2)) 2) hW3
  have hl1 : l + 1 <= M := Nat.le_trans (Nat.le_trans (Nat.le_add_left (l + 1) (l + 1)) (Nat.le_of_eq (Nat.two_mul (l + 1)).symm)) h2l
  have hP : 2 * (l + 1) * s <= M :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 2)) (Nat.le_trans (Nat.le_add_right _ _) hPM)
  have vs : VB W (Tm.succ Lm) r := by
    refine ⟨?_, hLm⟩
    show (cV (vc .nat (Nat.succ (den Lm r)))).length <= W
    rw [hl]; exact Found.Pnp3002.nb M W hM (l + 1) hl1
  have v2 : VB W (mulT (numT 2) (Tm.succ Lm)) r :=
    Found.Pnp3163.vb_mulT M W h3 _ _ r (Found.Pnp3405.vb_numT W r 2 hW2) vs
      (by rw [den_numT]; exact Nat.le_trans (Nat.le_succ 2) hM3)
      (by show Nat.le (Nat.mul (den (numT (H := G) 2) r) (Nat.succ (den Lm r))) M
          rw [den_numT, hl]; exact h2l)
  have vlen : VB W (lenT S) r := Found.Pnp3003.vb_len W S r hSv (by rw [hs]; exact hsW)
  have eP : den (mulT (mulT (numT 2) (Tm.succ Lm)) (lenT S)) r = 2 * (l + 1) * s := by
    rw [den_mulT, den_mulT, den_numT, den_len, hs]
    show Nat.mul (Nat.mul 2 (Nat.succ (den Lm r))) s = _
    rw [hl]; rfl
  have vP : VB W (mulT (mulT (numT 2) (Tm.succ Lm)) (lenT S)) r :=
    Found.Pnp3163.vb_mulT M W h3 _ _ r v2 vlen
      (by rw [den_mulT, den_numT]; show Nat.le (Nat.mul 2 (Nat.succ (den Lm r))) M; rw [hl]; exact h2l)
      (by have e := eP; rw [den_mulT] at e; rw [e]; exact hP)
  have vD := Found.Pnp3486.vb_depthT W M h8 hM hS _ r vP (2 * (l + 1) * s) eP hPM
  exact Found.Pnp3163.vb_mulT M W h3 _ _ r (Found.Pnp3405.vb_numT W r 3 hW3) vD
    (by rw [den_numT]; exact hM3)
    (by rw [den_numT, den_depthT, eP]
        exact Nat.le_trans (Nat.mul_le_mul_left 3 (depth_le _)) h3P)
end

end Found.Pnp3487

#print axioms Found.Pnp3487.depth_le
#print axioms Found.Pnp3487.den_tFS
#print axioms Found.Pnp3487.den_glS
#print axioms Found.Pnp3487.e3
#print axioms Found.Pnp3487.vb_tFS
