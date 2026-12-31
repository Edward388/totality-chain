/-
  T330 piece 3650. found/Pnp3650 -- chain 3, step c5d-15d: the value bound of the largest-exponent term on the
  inputs RT3.
  On an input z of RT3 (Pnp3489) the formula code is the fourth context entry, so its reversed token list has value
  bound Wsl s with s = |z| + Ct (vb_revToks of Pnp3451, whose width SB s s and 6 s + 2 are parts of Wsl s) and has
  (tkA f []).length <= s entries. Every entry of the constant table tabE fac Mt is at most its code length cE
  (allB_code). So vb_meT (Pnp3647) gives the value bound WmE s = Wsl s + (6 cE + 2) + cE + cL cE s of meT on the
  decoded environment (vb_meP); WmE is linear in s for fixed fac and Mt.
    * allB_of, allB_code, WmE, vb_meP.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3647
import found.Pnp3489
import found.Pnp3451

namespace Found.Pnp3650
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL)
open Found.Pnp3214 (decE decE_ok nat_le_code)
open Found.Pnp3470 (Wsl)
open Found.Pnp3473 (Ct)
open Found.Pnp3489 (GL3 RT3)

theorem allB_of (M : Nat) : forall l : List Nat, (forall x, List.Mem x l -> x <= M) -> allB M l
  | [], _ => True.intro
  | x :: l, h => ⟨h x (List.Mem.head l), allB_of M l (fun y hy => h y (List.Mem.tail x hy))⟩

/-- **every entry of a list of numbers is at most its code length.** -/
theorem allB_code (l : List Nat) : allB (cV (vc (.list .nat) l)).length l :=
  allB_of _ l (fun x hx => Nat.le_trans (nat_le_code x) (Found.Pnp3155.code_mem .nat hx))

/-- the width of the largest-exponent term on RT3, with cE the code length of the constant table. -/
def WmE (fac : Nat -> List (Nat × Nat)) (Mt s : Nat) : Nat :=
  Wsl s + ((6 * (cV (vc (.list .nat) (Found.Pnp3046.tabE fac Mt))).length + 2) +
    ((cV (vc (.list .nat) (Found.Pnp3046.tabE fac Mt))).length + cL (cV (vc (.list .nat) (Found.Pnp3046.tabE fac Mt))).length s))

/-- **the value bound of meT on the inputs RT3.** -/
theorem vb_meP (fac : Nat -> List (Nat × Nat)) (Mt : Nat) (z : List Bool) (hz : RT3 fac Mt z) :
    VB (WmE fac Mt (z.length + Ct fac Mt)) (Found.Pnp3046.meT (Found.Pnp3046.tabE fac Mt) (.var (.s (.s (.s .z)))))
      (decE GL3 z) := by
  have ⟨r, f, K, A, Z, G1, D, Mx, P1, ez, hq, hG, hmx, hmt, hP1, hb, hK, hA, hD, hZ, hMx, hP1s, hG1, htk⟩ := hz
  subst ez
  rw [decE_ok]
  have hz6 : (cV (envCode r)).length <= (cV (envCode r)).length + Ct fac Mt := Nat.le_add_right _ _
  have hs6 : 6 <= (cV (envCode r)).length + Ct fac Mt := Nat.le_trans (Nat.le_add_left 6 _) (Nat.le_add_left _ _)
  have hW1 : Wsl ((cV (envCode r)).length + Ct fac Mt) <= WmE fac Mt ((cV (envCode r)).length + Ct fac Mt) :=
    Nat.le_add_right _ _
  have h8 : 8 <= Wsl ((cV (envCode r)).length + Ct fac Mt) :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans (Nat.le_add_left 1 5) hs6)) 2)
      (Found.Pnp3470.six_le _)) (Nat.le_refl _)
  have hbits : VB (Wsl ((cV (envCode r)).length + Ct fac Mt)) (Tm.var (G := GL3) (.s (.s (.s .z)))) r :=
    Found.Pnp3212.vb_var _ r _ (Nat.le_trans hz6 (Found.Pnp3470.s_le _))
  have hlenb : (den (Found.Pnp2989.revT (Tm.var (G := GL3) (.s (.s (.s .z))))) r).length <= (cV (envCode r)).length + Ct fac Mt := by
    rw [Found.Pnp2989.den_rev]
    exact Nat.le_trans (Nat.le_of_eq (Found.Pnp3005.len_revS _)) (Nat.le_trans (Found.Pnp3489.bnd_len3 r (.s (.s (.s .z)))) hz6)
  have hrt := Found.Pnp3451.vb_revToks (Wsl ((cV (envCode r)).length + Ct fac Mt)) ((cV (envCode r)).length + Ct fac Mt)
    ((cV (envCode r)).length + Ct fac Mt) h8 (Found.Pnp3470.six_le _) hs6 (Nat.le_refl _) (Found.Pnp3470.sb_le _) _ r hbits hlenb
  have hlen : (den (Found.Pnp2989.revT (Found.Pnp3031.toksT (Tm.var (G := GL3) (.s (.s (.s .z)))))) r).length <=
      (cV (envCode r)).length + Ct fac Mt := by
    rw [Found.Pnp2989.den_rev]
    exact Nat.le_trans (Nat.le_of_eq ((Found.Pnp3005.len_revS _).trans (congrArg List.length (Found.Pnp3031.den_toks _ r f hb))))
      (Nat.le_trans htk hz6)
  have hcE : (cV (vc (.list .nat) (Found.Pnp3046.tabE fac Mt))).length <= WmE fac Mt ((cV (envCode r)).length + Ct fac Mt) :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
  exact Found.Pnp3647.vb_meT (Found.Pnp3046.tabE fac Mt) _ r _ _ ((cV (envCode r)).length + Ct fac Mt)
    (Nat.le_trans h8 hW1) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    (allB_code _) hcE
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)))
    (Found.Pnp3248.vb_mono _ _ hW1 _ r hrt) hlen

end Found.Pnp3650

#print axioms Found.Pnp3650.allB_of
#print axioms Found.Pnp3650.allB_code
#print axioms Found.Pnp3650.vb_meP
