/-
  T330 piece 2475. found/Pnp2475 -- W37 attack (k1): inner product has full F_3 Walsh support.
  Walls avoided: W44 (the exact measure needs no rigidity: the target IP itself is shown to have full support), B6/W38,
  W41, W8. For the inner product IP_m(x) = sum_i x_(2i) x_(2i+1) mod 2 on 2m bits, the F_3 table of (-1)^IP is
  P_(m+1) = ((P, P), (P, -P)) and its Walsh transform is ((-W, -W), (-W, W)) with W the transform of P_m (w_step), so
  every one of the 4^m coefficients is nonzero (nz_ip). Since (-1)^b = 1 + b over F_3, a formula over sparse atoms
  (Pnp2471) or of the class CF (Pnp2469) that computes IP_m has 2^(2m) <= bnd + 1 (ip_bound, ip_boundG): the exact
  lower bounds of Pnp2469-2472 hold for IP, the target of window 4's line, not only for AND.
    * dbl, ipB, ipT, tab_ip, tadd_zr, tadd_zl, w_pp, w_pn, w_step, ar4, nz_ip, sumF_one, pm_emb, tab_pm, ip_rank, ip_bound, ip_boundG.
  CIC dependence: none.
-/
import found.Pnp2472
import lib.Semi
namespace Found.Pnp2475
set_option autoImplicit false
open Found.Pnp815 (evA)
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (tsc_22 z_a1)
open Found.Pnp2468 (tab tab_congr tab_sc chiF pm emb shx cons pm_xor)
open Found.Pnp2469 (E sumF tab_sumF chiE)

def dbl : Nat -> Nat
  | 0 => 0
  | m + 1 => dbl m + 1 + 1

/-- Inner product of pairs (x_0, x_1), (x_2, x_3), ... -/
def ipB : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => false
  | m + 1, x => xor (x 0 && x 1) (ipB m (shx (shx x)))

def ipT : (m : Nat) -> Tab (dbl m)
  | 0 => a1
  | m + 1 => ((ipT m, ipT m), (ipT m, tsc a2 (dbl m) (ipT m)))

theorem tab_ip : forall m : Nat, tab (dbl m) (fun x => pm (ipB m x)) = ipT m
  | 0 => rfl
  | m + 1 => by
    have e : forall (a c : Bool) (y : Nat -> Bool),
        pm (ipB (m + 1) (cons a (cons c y))) = zmul (pm (a && c)) (pm (ipB m y)) := by
      intro a c y; exact pm_xor (a && c) (ipB m y)
    show ((tab (dbl m) (fun y => pm (ipB (m + 1) (cons false (cons false y)))),
        tab (dbl m) (fun y => pm (ipB (m + 1) (cons false (cons true y))))),
      (tab (dbl m) (fun y => pm (ipB (m + 1) (cons true (cons false y)))),
        tab (dbl m) (fun y => pm (ipB (m + 1) (cons true (cons true y)))))) =
      ((ipT m, ipT m), (ipT m, tsc a2 (dbl m) (ipT m)))
    rw [tab_congr _ _ _ (e false false), tab_congr _ _ _ (e false true), tab_congr _ _ _ (e true false),
      tab_congr _ _ _ (e true true)]
    have e1 : forall y, zmul (pm (false && false)) (pm (ipB m y)) = pm (ipB m y) := fun y => z_a1 _
    have e2 : forall y, zmul (pm (false && true)) (pm (ipB m y)) = pm (ipB m y) := fun y => z_a1 _
    have e3 : forall y, zmul (pm (true && false)) (pm (ipB m y)) = pm (ipB m y) := fun y => z_a1 _
    rw [tab_congr _ _ _ e1, tab_congr _ _ _ e2, tab_congr _ _ _ e3, tab_sc, tab_ip m]
    rfl

theorem tadd_zr : forall (n : Nat) (t : Tab n), tadd n t (zero n) = t
  | 0, a => by cases a <;> rfl
  | n + 1, (a, b) => by show (tadd n a (zero n), tadd n b (zero n)) = (a, b); rw [tadd_zr n a, tadd_zr n b]

theorem tadd_zl : forall (n : Nat) (t : Tab n), tadd n (zero n) t = t
  | 0, _ => rfl
  | n + 1, (a, b) => by show (tadd n (zero n) a, tadd n (zero n) b) = (a, b); rw [tadd_zl n a, tadd_zl n b]

theorem w_pp (n : Nat) (P : Tab n) : W (n + 1) (P, P) = (tsc a2 n (W n P), zero n) := by
  show (tadd n (W n P) (W n P), tadd n (W n P) (tsc a2 n (W n P))) = _
  rw [tadd_dbl, tadd_self]

theorem w_pn (n : Nat) (P : Tab n) : W (n + 1) (P, tsc a2 n P) = (zero n, tsc a2 n (W n P)) := by
  show (tadd n (W n P) (W n (tsc a2 n P)), tadd n (W n P) (tsc a2 n (W n (tsc a2 n P)))) = _
  rw [W_sc, tadd_self, tadd_neg2]

/-- **The Walsh step of IP.** -/
theorem w_step (n : Nat) (P : Tab n) :
    W (n + 1 + 1) ((P, P), (P, tsc a2 n P)) =
      ((tsc a2 n (W n P), tsc a2 n (W n P)), (tsc a2 n (W n P), W n P)) := by
  show (tadd (n + 1) (W (n + 1) (P, P)) (W (n + 1) (P, tsc a2 n P)),
    tadd (n + 1) (W (n + 1) (P, P)) (tsc a2 (n + 1) (W (n + 1) (P, tsc a2 n P)))) = _
  rw [w_pp, w_pn]
  show ((tadd n (tsc a2 n (W n P)) (zero n), tadd n (zero n) (tsc a2 n (W n P))),
    (tadd n (tsc a2 n (W n P)) (tsc a2 n (zero n)), tadd n (zero n) (tsc a2 n (tsc a2 n (W n P))))) = _
  rw [sc_zero, tadd_zr, tadd_zl, tadd_zl, tsc_22]

theorem ar4 (k : Nat) : k + k + (k + k) = k * 2 * 2 := by lib_nat

/-- **Full support**: all 4^m Walsh coefficients of (-1)^IP are nonzero. -/
theorem nz_ip : forall m : Nat, nz (dbl m) (W (dbl m) (ipT m)) = 2 ^ dbl m
  | 0 => rfl
  | m + 1 => by
    show nz (dbl m + 1 + 1) (W (dbl m + 1 + 1) ((ipT m, ipT m), (ipT m, tsc a2 (dbl m) (ipT m)))) = 2 ^ (dbl m + 1 + 1)
    rw [w_step]
    show nz (dbl m) (tsc a2 (dbl m) (W (dbl m) (ipT m))) + nz (dbl m) (tsc a2 (dbl m) (W (dbl m) (ipT m))) +
      (nz (dbl m) (tsc a2 (dbl m) (W (dbl m) (ipT m))) + nz (dbl m) (W (dbl m) (ipT m))) = 2 ^ (dbl m + 1 + 1)
    rw [nz_neg, nz_ip m, ar4, Nat.pow_succ, Nat.pow_succ]

theorem sumF_one (n : Nat) (L : List (Prod Z3 (Nat -> Bool))) (x : Nat -> Bool) :
    sumF n ((a1, E) :: L) x = zadd a1 (sumF n L x) := by
  show zadd (zmul a1 (chiF n E x)) (sumF n L x) = zadd a1 (sumF n L x)
  rw [chiE]; rfl

theorem pm_emb : forall b : Bool, pm b = zadd a1 (emb b) := by intro b; cases b <;> rfl

/-- **Rank form**: a character list whose sum is the table of (-1)^IP has length at least 4^m. -/
theorem ip_rank (m : Nat) (L : List (Prod Z3 (Nat -> Bool))) (h : sumChi (dbl m) L = ipT m) : 2 ^ dbl m <= L.length := by
  have e := nz_sum (dbl m) L
  rw [h, nz_ip] at e
  exact e

theorem tab_pm (n : Nat) (L : List (Prod Z3 (Nat -> Bool))) (g : (Nat -> Bool) -> Bool)
    (h : forall x, emb (g x) = sumF n L x) : tab n (fun x => pm (g x)) = sumChi n ((a1, E) :: L) := by
  rw [← tab_sumF, tab_congr _ _ _ (fun x => by rw [pm_emb, h x, ← sumF_one])]

/-- **IP against MOD_3/AND/OR/NOT over bottom MOD_2 gates** (class CF of Pnp2469). -/
theorem ip_bound (m : Nat) (f : Found.Pnp2469.CF) (hv : Found.Pnp2469.VC (dbl m) f)
    (h : forall x, evA x (Found.Pnp2469.toAF f) = ipB m x) : 2 ^ dbl m <= Found.Pnp2469.bnd f + 1 := by
  have e := tab_pm (dbl m) _ (fun x => evA x (Found.Pnp2469.toAF f)) (fun x => Found.Pnp2469.rep_ok (dbl m) x f hv)
  rw [tab_congr _ _ _ (fun x => by rw [h x]), tab_ip] at e
  exact Nat.le_trans (ip_rank m _ e.symm) (Nat.succ_le_succ (Found.Pnp2469.rep_len f))

/-- **IP over sparse atoms** (class CG of Pnp2471, e.g. MOD_2 o AND_k atoms of Pnp2472). -/
theorem ip_boundG (m : Nat) (f : Found.Pnp2471.CG) (hv : Found.Pnp2471.VG (dbl m) f)
    (h : forall x, evA x (Found.Pnp2471.toAG f) = ipB m x) : 2 ^ dbl m <= Found.Pnp2471.bndG f + 1 := by
  have e := tab_pm (dbl m) _ (fun x => evA x (Found.Pnp2471.toAG f)) (fun x => Found.Pnp2471.repG_ok (dbl m) x f hv)
  rw [tab_congr _ _ _ (fun x => by rw [h x]), tab_ip] at e
  exact Nat.le_trans (ip_rank m _ e.symm) (Nat.succ_le_succ (Found.Pnp2471.repG_len f))

end Found.Pnp2475

#print axioms Found.Pnp2475.tab_ip
#print axioms Found.Pnp2475.tadd_zr
#print axioms Found.Pnp2475.tadd_zl
#print axioms Found.Pnp2475.w_pp
#print axioms Found.Pnp2475.w_pn
#print axioms Found.Pnp2475.w_step
#print axioms Found.Pnp2475.ar4
#print axioms Found.Pnp2475.nz_ip
#print axioms Found.Pnp2475.sumF_one
#print axioms Found.Pnp2475.pm_emb
#print axioms Found.Pnp2475.ip_rank
#print axioms Found.Pnp2475.tab_pm
#print axioms Found.Pnp2475.ip_bound
#print axioms Found.Pnp2475.ip_boundG
