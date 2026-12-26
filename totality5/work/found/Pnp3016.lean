/-
  T330 piece 3016. found/Pnp3016 -- cell 3, step C3-7 (s3, TL6s): value bounds for the whole table program tableT.
  tableT L k = zetaT k (insT L k). The insertion pass gives 2^K numbers at most Lc (insLL_allB, insLL_len), and the
  zeta pass doubles the bounds K times; so tableT satisfies VB W when W covers the bounds of vb_ins and of vb_zetaT with
  M0 = Lc, Kb = 2^K (vb_table). Together with tsz_of_VB (Pnp3001) this bounds the size of every value met while
  computing the table.
    * one_le_pow, vb_table.
  CIC dependence: none.
-/
import found.Pnp3015
import found.Pnp2997
namespace Found.Pnp3016
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2994 (zetaT)
open Found.Pnp2995 (insLL)
open Found.Pnp2996 (insT den_ins)
open Found.Pnp2997 (tableT)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3007 (allBB)
open Found.Pnp3008 (cPP)
open Found.Pnp3009 (dbl)
open Found.Pnp3010 (vb_zetaT)
open Found.Pnp3012 (pw_mono)
open Found.Pnp3013 (cB)
open Found.Pnp3015 (insLL_allB insLL_len vb_ins)

theorem one_le_pow (K : Nat) : 1 <= 2 ^ K := pw_mono (Nat.zero_le K)

/-- **value bound for the table program.** -/
theorem vb_table {G : List Ty} (Lc K M' B W : Nat) (h8 : 8 <= W) (hM' : 6 * M' + 2 <= W) (hKM' : K <= M') (hcB : cB K <= W)
    (hL1 : cL 1 (2 ^ K) <= W) (hP : cP Lc (2 ^ K) <= W) (h6 : 6 * Lc + 2 <= W) (hbl : cL M' B <= W)
    (hW1 : cPP (dbl K Lc) (dbl K 1) (2 ^ K) <= W) (hW2 : cP (dbl K Lc) (dbl K 1) <= W) (hW3 : 6 * dbl K Lc + 2 <= W)
    (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (r : Env G) (hLV : VB W L r) (hkV : VB W k r) (hk : den k r = K)
    (hLB : allBB M' B (den L r)) (hLn : (den L r).length <= Lc) : VB W (tableT L k) r := by
  have hi := vb_ins Lc K M' B W h8 hM' hKM' hcB hL1 hP h6 hbl L k r hLV hkV hk hLB hLn
  have e : den (insT L k) r = insLL (den L r) K := (den_ins L k r).trans (congrArg (insLL (den L r)) hk)
  exact vb_zetaT Lc (2 ^ K) W K (one_le_pow K) k (insT L k) r hk hkV hi
    (Eq.mpr (congrArg (allB Lc) e) (allB_mono _ Lc hLn _ (insLL_allB K _)))
    (Eq.mpr (congrArg (fun v => v.length <= 2 ^ K) e) (insLL_len K _)) hW1 hW2 hW3

end Found.Pnp3016

#print axioms Found.Pnp3016.one_le_pow
#print axioms Found.Pnp3016.vb_table
