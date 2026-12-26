/-
  T330 piece 3021. found/Pnp3021 -- cell 3, step C3-7 (s3, TL6x): the table program as a computable function.
  If the environment code has length at most N, the computed size of the table program is at most pe Qs N for a fixed
  polynomial expression Qs (tsz_tableN). With the step bound of Pnp3020 and tl_compT (Pnp2985), the map
  z |-> code of tableT L k under rho z is CompF on every input class R whose inputs z satisfy: the environment code is
  computable from z, |envCode (rho z)| <= |z|, and 2^K, Lc, M', B <= |z| (table_comp). The padding 2^K <= |z| is the
  price of the 2^K-entry table: each step runs in time polynomial in its own (padded) input.
    * Qs, tsz_tableN, QT, table_comp.
  CIC dependence: none.
-/
import found.Pnp3020
namespace Found.Pnp3021
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe comp)
open Found.Owf219 (CompF)
open Found.Pnp2985 (tsz tl_compT)
open Found.Pnp2997 (tableT)
open Found.Pnp3001 (VB bdep)
open Found.Pnp3007 (allBB)
open Found.Pnp3017 (Wt tsz_table)
open Found.Pnp3019 (cpe)
open Found.Pnp3020 (QW wt_pe cst_tableN)

/-- the size polynomial: N + bdep * (2 QW + 2) + QW. -/
def Qs (d : Nat) : PE := .add (.add .x (.mul (.c d) (.add (.add QW QW) (.c 2)))) QW

theorem tsz_tableN {G : List Ty} (Lc K M' B N : Nat) (hKM' : K <= M') (h2 : 2 ^ K <= N) (hL : Lc <= N) (hM : M' <= N) (hB : B <= N)
    (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (r : Env G)
    (hLV : VB (Wt Lc K M' B) L r) (hkV : VB (Wt Lc K M' B) k r) (hk : den k r = K)
    (hLB : allBB M' B (den L r)) (hLn : (den L r).length <= Lc) (henv : (cV (envCode r)).length <= N) :
    tsz (tableT L k) r <= pe (Qs (bdep (tableT L k))) N := by
  have hw := wt_pe Lc K M' B N h2 hL hM hB
  exact Nat.le_trans (tsz_table Lc K M' B hKM' L k r hLV hkV hk hLB hLn)
    (Nat.add_le_add (Nat.add_le_add henv (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add hw hw) 2))) hw)

/-- one polynomial for steps and size. -/
def QT {G : List Ty} (L : Tm G (.list (.list .nat))) (k : Tm G .nat) : PE :=
  .add (comp (cpe (tableT L k)) QW) (Qs (bdep (tableT L k)))

/-- **the table program is computable.** -/
theorem table_comp {G : List Ty} (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (R : List Bool -> Prop)
    (X : List Bool -> List Bool) (rho : List Bool -> Env G) (cX : CompF R X) (hX : forall z, R z -> X z = cV (envCode (rho z)))
    (Lc K M' B : List Bool -> Nat)
    (hKM' : forall z, R z -> K z <= M' z) (h2 : forall z, R z -> 2 ^ K z <= z.length) (hL : forall z, R z -> Lc z <= z.length)
    (hM : forall z, R z -> M' z <= z.length) (hB : forall z, R z -> B z <= z.length)
    (hLV : forall z, R z -> VB (Wt (Lc z) (K z) (M' z) (B z)) L (rho z)) (hkV : forall z, R z -> VB (Wt (Lc z) (K z) (M' z) (B z)) k (rho z))
    (hk : forall z, R z -> den k (rho z) = K z) (hLB : forall z, R z -> allBB (M' z) (B z) (den L (rho z)))
    (hLn : forall z, R z -> (den L (rho z)).length <= Lc z) (henv : forall z, R z -> (cV (envCode (rho z))).length <= z.length) :
    CompF R (fun z => cV (vc (.list .nat) (den (tableT L k) (rho z)))) :=
  tl_compT (tableT L k) R X rho (QT L k) cX hX
    (fun z hz => Nat.le_trans (cst_tableN (Lc z) (K z) (M' z) (B z) z.length (hKM' z hz) (h2 z hz) (hL z hz) (hM z hz) (hB z hz)
      L k (rho z) (hLV z hz) (hkV z hz) (hk z hz) (hLB z hz) (hLn z hz)) (Nat.le_add_right _ _))
    (fun z hz => Nat.le_trans (tsz_tableN (Lc z) (K z) (M' z) (B z) z.length (hKM' z hz) (h2 z hz) (hL z hz) (hM z hz) (hB z hz)
      L k (rho z) (hLV z hz) (hkV z hz) (hk z hz) (hLB z hz) (hLn z hz) (henv z hz)) (Nat.le_add_left _ _))

end Found.Pnp3021

#print axioms Found.Pnp3021.tsz_tableN
#print axioms Found.Pnp3021.table_comp
