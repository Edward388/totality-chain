/-
  T330 piece 3019. found/Pnp3019 -- cell 3, step C3-7 (s3, TL6v): the step-count bound as a polynomial expression,.
  cpe tm is a polynomial expression (Pnp3.PE) with pe (cpe tm) W = cbd W tm (cbd_pe), so cbd is monotone in W
  (cbd_mono). If the value bound Wt Lc K M' B is at most pe QW N, the step count of the table program is at most
  pe (comp (cpe (tableT L k)) QW) N (cst_table).
    * cpe, cbd_pe, cbd_mono, cst_table.
  CIC dependence: none.
-/
import found.Pnp3018
namespace Found.Pnp3019
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3 (PE pe comp pe_comp pe_mono)
open Found.Pnp2971 (cst)
open Found.Pnp2997 (tableT)
open Found.Pnp3001 (VB)
open Found.Pnp3007 (allBB)
open Found.Pnp3009 (dbl)
open Found.Pnp3017 (Wt vb_tableW)
open Found.Pnp3018 (cbd cst_of_VB)

/-- the step-count bound as a polynomial expression in W. -/
def cpe : {G : List Ty} -> {t : Ty} -> Tm G t -> PE
  | _, _, .var v => .c (Found.Pnp2971.cst.ctl0 (Found.Pnp2969.Var.idx v) + 2)
  | _, _, .zero => .c 1
  | _, _, .succ n => .add (.add (.c 1) (cpe n)) (.c 2)
  | _, _, .tt => .c (1 + 1 + 2)
  | _, _, .ff => .c 1
  | _, _, .ite c x y => .add (.add (cpe c) (.c 2)) (.add (cpe x) (cpe y))
  | _, _, .nil => .c 1
  | _, _, .cons a l => .add (.add (cpe a) (cpe l)) (.c 2)
  | _, _, .pair a l => .add (.add (cpe a) (cpe l)) (.c 2)
  | _, _, .fst p => .add (cpe p) (.c 2)
  | _, _, .snd p => .add (cpe p) (.c 2)
  | _, _, .lett a t => .add (.add (.add (.add (cpe a) (.c 1)) (.c 2)) (.c 2)) (cpe t)
  | _, _, .natcase n z s => .add (.add (.add (.add (cpe n) (.c 1)) (.c 2)) (.c 2)) (.add (.add (cpe z) (cpe s)) (.c 26))
  | _, _, .listcase l z s => .add (.add (.add (.add (cpe l) (.c 1)) (.c 2)) (.c 2)) (.add (.add (cpe z) (cpe s)) (.c 30))
  | _, _, .natrec n z s => .add (.add (.add (.add (cpe n) (.c 1)) (.c 2)) (.c 2))
      (.add (.add (.c (1 + 2 + 2)) (.add (.c (1 + 2 + 2)) (cpe z))) (.mul .x (.add (.c 31) (cpe s))))
  | _, _, .listrec l z s => .add (.add (.add (.add (cpe l) (.c 1)) (.c 2)) (.c 2))
      (.add (.add (.c (1 + 2 + 2)) (.add (.c (1 + 2 + 2)) (cpe z))) (.mul .x (.add (.c 38) (cpe s))))

theorem cbd_pe (W : Nat) : forall {G : List Ty} {t : Ty} (tm : Tm G t), pe (cpe tm) W = cbd W tm
  | _, _, .var _ => rfl
  | _, _, .zero => rfl
  | _, _, .succ n => by
    show 1 + pe (cpe n) W + 2 = 1 + cbd W n + 2
    rw [cbd_pe W n]
  | _, _, .tt => rfl
  | _, _, .ff => rfl
  | _, _, .ite c x y => by
    show pe (cpe c) W + 2 + (pe (cpe x) W + pe (cpe y) W) = cbd W c + 2 + (cbd W x + cbd W y)
    rw [cbd_pe W c, cbd_pe W x, cbd_pe W y]
  | _, _, .nil => rfl
  | _, _, .cons a l => by
    show pe (cpe a) W + pe (cpe l) W + 2 = cbd W a + cbd W l + 2
    rw [cbd_pe W a, cbd_pe W l]
  | _, _, .pair a l => by
    show pe (cpe a) W + pe (cpe l) W + 2 = cbd W a + cbd W l + 2
    rw [cbd_pe W a, cbd_pe W l]
  | _, _, .fst p => by
    show pe (cpe p) W + 2 = cbd W p + 2
    rw [cbd_pe W p]
  | _, _, .snd p => by
    show pe (cpe p) W + 2 = cbd W p + 2
    rw [cbd_pe W p]
  | _, _, .lett a t => by
    show pe (cpe a) W + 1 + 2 + 2 + pe (cpe t) W = cbd W a + 1 + 2 + 2 + cbd W t
    rw [cbd_pe W a, cbd_pe W t]
  | _, _, .natcase n z s => by
    show pe (cpe n) W + 1 + 2 + 2 + (pe (cpe z) W + pe (cpe s) W + 26) = cbd W n + 1 + 2 + 2 + (cbd W z + cbd W s + 26)
    rw [cbd_pe W n, cbd_pe W z, cbd_pe W s]
  | _, _, .listcase l z s => by
    show pe (cpe l) W + 1 + 2 + 2 + (pe (cpe z) W + pe (cpe s) W + 30) = cbd W l + 1 + 2 + 2 + (cbd W z + cbd W s + 30)
    rw [cbd_pe W l, cbd_pe W z, cbd_pe W s]
  | _, _, .natrec n z s => by
    show pe (cpe n) W + 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2 + 2 + pe (cpe z) W)) + W * (31 + pe (cpe s) W))
      = cbd W n + 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2 + 2 + cbd W z)) + Nat.mul W (31 + cbd W s))
    rw [cbd_pe W n, cbd_pe W z, cbd_pe W s]
    rfl
  | _, _, .listrec l z s => by
    show pe (cpe l) W + 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2 + 2 + pe (cpe z) W)) + W * (38 + pe (cpe s) W))
      = cbd W l + 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2 + 2 + cbd W z)) + Nat.mul W (38 + cbd W s))
    rw [cbd_pe W l, cbd_pe W z, cbd_pe W s]
    rfl

theorem cbd_mono {G : List Ty} {t : Ty} (tm : Tm G t) {W W' : Nat} (h : W <= W') : cbd W tm <= cbd W' tm :=
  Nat.le_trans (Nat.le_of_eq (cbd_pe W tm).symm) (Nat.le_trans (pe_mono W W' h (cpe tm)) (Nat.le_of_eq (cbd_pe W' tm)))

/-- **the step count of the table program.** -/
theorem cst_table {G : List Ty} (Lc K M' B : Nat) (hKM' : K <= M') (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (r : Env G)
    (hLV : VB (Wt Lc K M' B) L r) (hkV : VB (Wt Lc K M' B) k r) (hk : den k r = K)
    (hLB : allBB M' B (den L r)) (hLn : (den L r).length <= Lc) (QW : PE) (N : Nat) (hQ : Wt Lc K M' B <= pe QW N) :
    cst (tableT L k) r <= pe (comp (cpe (tableT L k)) QW) N :=
  Nat.le_trans (cst_of_VB _ (tableT L k) r (vb_tableW Lc K M' B hKM' L k r hLV hkV hk hLB hLn))
    (Nat.le_trans (cbd_mono (tableT L k) hQ) (Nat.le_trans (Nat.le_of_eq (cbd_pe _ (tableT L k)).symm)
      (Nat.le_of_eq (pe_comp QW N (cpe (tableT L k))).symm)))

end Found.Pnp3019

#print axioms Found.Pnp3019.cbd_pe
#print axioms Found.Pnp3019.cbd_mono
#print axioms Found.Pnp3019.cst_table
