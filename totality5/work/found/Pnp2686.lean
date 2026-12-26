/-
  T330 piece 2686. found/Pnp2686 -- W53s attack (s7), step s7b-3c: Yu's theorem plugged in for gates that read their
  form mod 3. Window 4's AccYuSupp.yu_supp (Yu's Theorem 7 over F_3 with the cube Nullstellensatz; lib_shared/acc)
  solves a system of F_3 linear forms by a 0/1 point with at most 2(m+1) ones, when the m+1 forms are independent and
  every i-dimensional subspace of their span has support at least 4i - 2 (MS). A gate g with weights a_g gives the
  F_3 form wF a_g, whose value at x is lsum a_g x N mod 3 (lin_lsum). If every gate reads its form only mod 3
  (g.2 (v + 3) = g.2 v), solving the forms at their all-ones values gives an input with at most 2(m+1) ones on which
  every gate has its all-ones value; when 2(m+1) < N that input has a zero, so value matching holds (val3) and the
  list does not separate AND_N (Pnp2683.val_not_sep). The gates that read the mod 2 part of their form, and the
  support condition when it fails (window 4's AccYuRed restriction step), are the next steps.
    * wF, formsG, lin_lsum, len_formsG, nth_formsG, ones_cntT, val3, sep3_fail.
  CIC dependence: none.
-/
import found.Pnp2685
import found.Pnp2683
import lib.acc.AccYuSupp
namespace Found.Pnp2686
set_option autoImplicit false
open LibMod (md ZN znR)
open LibAccALMSol (linEv)
open LibAccEch2 (Indep)
open LibAccMS (MS)
open LibAccTower (fld3)
open LibAccYuSol (nthF)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2678 (Sep)
open Found.Pnp2681 (ones)
open Found.Pnp2683 (ValSol)

theorem three_pos : 0 < 3 := Nat.le_of_ble_eq_true rfl

/-- The F_3 form of a weight vector. -/
def wF (a : Nat -> Nat) : Nat -> ZN 2 := fun i => LibMod.mk 2 (a i)

def formsG : List Gate -> List (Nat -> ZN 2)
  | [] => []
  | g :: gs => wF g.1 :: formsG gs

theorem lin_lsum (a : Nat -> Nat) (p : Nat -> Bool) : forall n, (linEv (znR 2) (wF a) p n).val = md 3 (lsum a p n)
  | 0 => rfl
  | n + 1 => by
    show md 3 ((linEv (znR 2) (wF a) p n).val + (cond (p n) (wF a n) (znR 2).zero).val) = md 3 (lsum a p n + cond (p n) (a n) 0)
    rw [lin_lsum a p n]
    cases p n with
    | true => exact (LibMod.md_add three_pos (lsum a p n) (a n)).symm
    | false => exact (LibMod.md_add three_pos (lsum a p n) 0).symm

theorem len_formsG : forall gs : List Gate, (formsG gs).length = gs.length
  | [] => rfl
  | _ :: gs => congrArg (· + 1) (len_formsG gs)

theorem nth_formsG : forall (gs : List Gate) (g : Gate), List.Mem g gs ->
    Exists fun j => j < gs.length /\ nthF (znR 2) (formsG gs) j = wF g.1
  | _ :: _, _, .head _ => ⟨0, Nat.succ_pos _, rfl⟩
  | _ :: gs, g, .tail _ h => match nth_formsG gs g h with
    | ⟨j, hj, e⟩ => ⟨j + 1, Nat.succ_lt_succ hj, e⟩

theorem ones_cntT (x : Nat -> Bool) : forall N, LibAccRm.cntT x N = ones x N
  | 0 => rfl
  | N + 1 => by
    show LibAccRm.cntT x N + cond (x N) 1 0 = ones x N + cond (x N) 1 0
    rw [ones_cntT x N]

/-- **Value matching for gates that read their form mod 3.** -/
theorem val3 (N m : Nat) (gs : List Gate) (hl : gs.length = m + 1)
    (hp3 : forall g, List.Mem g gs -> forall v, g.2 (v + 3) = g.2 v)
    (hi : Indep (znR 2) N (formsG gs)) (hm : MS fld3 N (fun i => 4 * i - 2) (formsG gs)) (hN : 2 * (m + 1) < N) :
    ValSol N gs := by
  obtain ⟨x, hc, hx⟩ := LibAccYuSupp.yu_supp N m (formsG gs) (by rw [len_formsG]; exact hl) hi hm
    (fun j => linEv (znR 2) (nthF (znR 2) (formsG gs) j) (fun _ => true) N)
  refine ⟨x, Found.Pnp2683.zero_of_ones x N (2 * (m + 1)) (by rw [<- ones_cntT]; exact hc) hN, fun g hg => ?_⟩
  obtain ⟨j, hj, e⟩ := nth_formsG gs g hg
  have h1 := congrArg Subtype.val (hx j (by rw [<- hl]; exact hj))
  rw [e, lin_lsum, lin_lsum] at h1
  rw [Found.Pnp2661.per_md 3 g.2 (hp3 g hg) (lsum g.1 x N),
    Found.Pnp2661.per_md 3 g.2 (hp3 g hg) (lsum g.1 (fun _ => true) N), h1]

theorem sep3_fail (N m : Nat) (gs : List Gate) (hl : gs.length = m + 1)
    (hp3 : forall g, List.Mem g gs -> forall v, g.2 (v + 3) = g.2 v)
    (hi : Indep (znR 2) N (formsG gs)) (hm : MS fld3 N (fun i => 4 * i - 2) (formsG gs)) (hN : 2 * (m + 1) < N) :
    Not (Sep N gs) :=
  Found.Pnp2683.val_not_sep N gs (val3 N m gs hl hp3 hi hm hN)

end Found.Pnp2686

#print axioms Found.Pnp2686.three_pos
#print axioms Found.Pnp2686.lin_lsum
#print axioms Found.Pnp2686.len_formsG
#print axioms Found.Pnp2686.nth_formsG
#print axioms Found.Pnp2686.ones_cntT
#print axioms Found.Pnp2686.val3
#print axioms Found.Pnp2686.sep3_fail
