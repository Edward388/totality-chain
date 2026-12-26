/-
  T330 piece 3017. found/Pnp3017 -- cell 3, step C3-7 (s3, TL6t): one value bound Wt for the table program, and the size
  bound of its computation.
  Wt Lc K M' B is the sum of all code bounds that vb_table needs; each of them is at most Wt (pa, pb), so tableT satisfies
  VB (Wt …) (vb_tableW). By tsz_of_VB (Pnp3001) the computed size of tableT L k is at most
  |envCode r| + bdep (tableT L k) * (2 Wt + 2) + Wt (tsz_table).
    * Wt, pa, pb, vb_tableW, tsz_table.
  CIC dependence: none.
-/
import found.Pnp3016
namespace Found.Pnp3017
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2985 (tsz)
open Found.Pnp2997 (tableT)
open Found.Pnp3001 (VB bdep tsz_of_VB)
open Found.Pnp3005 (cL)
open Found.Pnp3006 (cP)
open Found.Pnp3007 (allBB)
open Found.Pnp3008 (cPP)
open Found.Pnp3009 (dbl)
open Found.Pnp3013 (cB)
open Found.Pnp3016 (vb_table)

/-- one value bound covering every code bound of the table program. -/
def Wt (Lc K M' B : Nat) : Nat := 8 + ((6 * M' + 2) + (cB K + (cL 1 (2 ^ K) + (cP Lc (2 ^ K) + ((6 * Lc + 2) + (cL M' B + (cPP (dbl K Lc) (dbl K 1) (2 ^ K) + (cP (dbl K Lc) (dbl K 1) + ((6 * dbl K Lc + 2))))))))))

theorem pa (a b : Nat) : a <= a + b := Nat.le_add_right a b

theorem pb (a b x : Nat) (h : x <= b) : x <= a + b := Nat.le_trans h (Nat.le_add_left b a)

/-- **the table program satisfies the value bound Wt.** -/
theorem vb_tableW {G : List Ty} (Lc K M' B : Nat) (hKM' : K <= M') (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (r : Env G)
    (hLV : VB (Wt Lc K M' B) L r) (hkV : VB (Wt Lc K M' B) k r) (hk : den k r = K)
    (hLB : allBB M' B (den L r)) (hLn : (den L r).length <= Lc) : VB (Wt Lc K M' B) (tableT L k) r :=
  vb_table Lc K M' B (Wt Lc K M' B) (pa _ _) (pb _ _ _ (pa _ _)) hKM' (pb _ _ _ (pb _ _ _ (pa _ _))) (pb _ _ _ (pb _ _ _ (pb _ _ _ (pa _ _)))) (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pa _ _))))) (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pa _ _)))))) (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pa _ _)))))))
    (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pa _ _)))))))) (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pa _ _))))))))) (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_refl _)))))))))) L k r hLV hkV hk hLB hLn

/-- **the size of the table computation.** -/
theorem tsz_table {G : List Ty} (Lc K M' B : Nat) (hKM' : K <= M') (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (r : Env G)
    (hLV : VB (Wt Lc K M' B) L r) (hkV : VB (Wt Lc K M' B) k r) (hk : den k r = K)
    (hLB : allBB M' B (den L r)) (hLn : (den L r).length <= Lc) :
    tsz (tableT L k) r <= (cV (envCode r)).length + bdep (tableT L k) * (Wt Lc K M' B + Wt Lc K M' B + 2) + Wt Lc K M' B :=
  tsz_of_VB (Wt Lc K M' B) (tableT L k) r _ (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    (vb_tableW Lc K M' B hKM' L k r hLV hkV hk hLB hLn)

end Found.Pnp3017

#print axioms Found.Pnp3017.pa
#print axioms Found.Pnp3017.pb
#print axioms Found.Pnp3017.vb_tableW
#print axioms Found.Pnp3017.tsz_table
