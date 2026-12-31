/-
  T330 piece 3493. found/Pnp3493 -- S5 link, part (3): the 25 output formulas of W5-STCONN from an ACC0 family.
  W5L z: the length of z is 25 q (dmB 24 counts quotient and remainder without division, dm_eq) and 0 reaches 0 in the
  q-layer graph read from z (rch of Pnp3492). If W5L is in InAccD (Pnp2329: polynomial code length, bounded depth,
  moduli at most M), then for every n there are formulas F k (k < 25) with code length at most 2 pe e (25 n + 50),
  depth at most d + 1, moduli at most M, and evA x (F (5 c + d')) = rch x n c d' for all c, d' < 5 and all x
  (forms_of_accD): F (5 c + d') substitutes into the formula f for length 25 (n + 2) the bits of pre x n c d'
  (Pnp3492: one layer in front with the edge 0 -> c, one behind with the edge d' -> 0; constants outside the middle,
  var (i - 25) inside), and rch_pre turns 0 -> 0 over n + 2 layers into c -> d' over n layers. This is the hypothesis
  hv/hd/hm of window 4's comp_of_formsM (lib/acc/AccFmSize).
    * stp, dmB, dm_in, dm_q, dm_eq (gen, evA_ext from Pnp2454, Pnp2287), W5L,
      sg, sgm, ev_sg, ev_sgm, dp_sgm, mod_sgm, ln_sgm, FW, e50, pe_EW, forms_of_accD.
  CIC dependence: none.
-/
import found.Pnp3491
import found.Pnp3492
import found.Pnp2329
import found.Pnp2287
import found.Pnp2454
namespace Found.Pnp3493
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA anyA cntM dpA dpL)
open Found.Pnp821 (encA encAL)
open Found.Pnp827 (modLe)
open Found.Pnp191 (asg)
open Found.Pnp3 (PE pe)
open Found.Pnp3491 (substA cst ev_sub ev_cst)
open Found.Pnp3492 (rch pre)

/-- one counting step: quotient and remainder modulo B + 1. -/
def stp (B : Nat) (p : Nat × Nat) : Nat × Nat :=
  match Nat.beq p.2 B with
  | true => (p.1 + 1, 0)
  | false => (p.1, p.2 + 1)

/-- quotient and remainder of N modulo B + 1, counted without division. -/
def dmB (B : Nat) : Nat -> Nat × Nat
  | 0 => (0, 0)
  | N + 1 => stp B (dmB B N)

theorem dm_in (B q : Nat) (h0 : dmB B ((B + 1) * q) = (q, 0)) : forall r, r <= B -> dmB B ((B + 1) * q + r) = (q, r)
  | 0, _ => h0
  | r + 1, h => by
    show stp B (dmB B ((B + 1) * q + r)) = (q, r + 1)
    rw [dm_in B q h0 r (Nat.le_of_succ_le h)]
    show (match Nat.beq r B with | true => (q + 1, 0) | false => (q, r + 1)) = (q, r + 1)
    rw [Found.Pnp3492.beq_gt r B h]

theorem e1 (B q : Nat) : (B + 1) * (q + 1) = ((B + 1) * q + B) + 1 := by lib_nat

theorem dm_q (B : Nat) : forall q, dmB B ((B + 1) * q) = (q, 0)
  | 0 => rfl
  | q + 1 => by
    rw [e1]
    show stp B (dmB B ((B + 1) * q + B)) = (q + 1, 0)
    rw [dm_in B q (dm_q B q) B (Nat.le_refl B)]
    show (match Nat.beq B B with | true => (q + 1, 0) | false => (q, B + 1)) = (q + 1, 0)
    rw [Found.Pnp2484.beq_self]

theorem dm_eq (B q r : Nat) (hr : r <= B) : dmB B ((B + 1) * q + r) = (q, r) := dm_in B q (dm_q B q) r hr

/-- W5-STCONN: the length is 25 q and 0 reaches 0 in the q-layer graph read from the input. -/
def W5L (z : List Bool) : Bool :=
  Nat.beq (dmB 24 z.length).2 0 && rch (asg z) (dmB 24 z.length).1 0 0

/-- the formula for bit i of pre x n c d. -/
def sg (n c d i : Nat) : AF :=
  if i < 25 then cst (Nat.beq i c) else if i < 25 * (n + 1) then .var (i - 25) else cst (Nat.beq i (25 * (n + 1) + 5 * d))

/-- the substitution: bit i of pre x n c d below 25 (n + 2), the constant false above. -/
def sgm (n c d i : Nat) : AF := if i < 25 * (n + 2) then sg n c d i else cst false

theorem ev_sg (x : Nat -> Bool) (n c d i : Nat) : evA x (sg n c d i) = pre x n c d i := by
  unfold sg pre
  cases Nat.decLt i 25 with
  | isTrue h1 => rw [ite_eq_left h1, ite_eq_left h1, ev_cst]
  | isFalse h1 =>
    rw [ite_eq_right h1, ite_eq_right h1]
    cases Nat.decLt i (25 * (n + 1)) with
    | isTrue h2 => rw [ite_eq_left h2, ite_eq_left h2]; rfl
    | isFalse h2 => rw [ite_eq_right h2, ite_eq_right h2, ev_cst]

theorem ev_sgm (x : Nat -> Bool) (n c d i : Nat) :
    evA x (sgm n c d i) = asg (Found.Pnp2454.gen (25 * (n + 2)) (pre x n c d)) i := by
  unfold sgm
  cases Nat.decLt i (25 * (n + 2)) with
  | isTrue h => rw [ite_eq_left h, ev_sg, Found.Pnp2454.asg_gen _ _ _ h]
  | isFalse h => rw [ite_eq_right h, ev_cst, Found.Pnp2454.asg_gen_ge _ _ _ (Nat.ge_of_not_lt h)]

theorem dp_cst1 (b : Bool) : dpA (cst b) <= 1 := Nat.le_of_eq (Found.Pnp3491.dp_cst b)

theorem dp_sgm (n c d i : Nat) : dpA (sgm n c d i) <= 1 := by
  unfold sgm sg
  cases Nat.decLt i (25 * (n + 2)) with
  | isFalse h => rw [ite_eq_right h]; exact dp_cst1 false
  | isTrue h =>
    rw [ite_eq_left h]
    cases Nat.decLt i 25 with
    | isTrue h1 => rw [ite_eq_left h1]; exact dp_cst1 _
    | isFalse h1 =>
      rw [ite_eq_right h1]
      cases Nat.decLt i (25 * (n + 1)) with
      | isTrue h2 => rw [ite_eq_left h2]; exact Nat.zero_le 1
      | isFalse h2 => rw [ite_eq_right h2]; exact dp_cst1 _

theorem mod_sgm (M n c d i : Nat) : modLe M (sgm n c d i) := by
  unfold sgm sg
  cases Nat.decLt i (25 * (n + 2)) with
  | isFalse h => rw [ite_eq_right h]; exact Found.Pnp3491.mod_cst M false
  | isTrue h =>
    rw [ite_eq_left h]
    cases Nat.decLt i 25 with
    | isTrue h1 => rw [ite_eq_left h1]; exact Found.Pnp3491.mod_cst M _
    | isFalse h1 =>
      rw [ite_eq_right h1]
      cases Nat.decLt i (25 * (n + 1)) with
      | isTrue h2 => rw [ite_eq_left h2]; exact True.intro
      | isFalse h2 => rw [ite_eq_right h2]; exact Found.Pnp3491.mod_cst M _

theorem four_le (i : Nat) : 4 <= 2 * (i + 3) :=
  Nat.le_trans (Nat.le_of_ble_eq_true rfl : 4 <= 2 * 3) (Nat.mul_le_mul_left 2 (Nat.le_add_left 3 i))

theorem ln_sgm (n c d i : Nat) : (encA (sgm n c d i) []).length <= 2 * (encA (.var i) []).length := by
  rw [Found.Pnp3491.ln_var i]
  unfold sgm sg
  cases Nat.decLt i (25 * (n + 2)) with
  | isFalse h => rw [ite_eq_right h, Found.Pnp3491.ln_cst]; exact four_le i
  | isTrue h =>
    rw [ite_eq_left h]
    cases Nat.decLt i 25 with
    | isTrue h1 => rw [ite_eq_left h1, Found.Pnp3491.ln_cst]; exact four_le i
    | isFalse h1 =>
      rw [ite_eq_right h1]
      cases Nat.decLt i (25 * (n + 1)) with
      | isTrue h2 =>
        rw [ite_eq_left h2, Found.Pnp3491.ln_var]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.sub_le i 25) 3) (Nat.le_trans (Nat.le_add_left _ (i + 3))
          (Nat.le_of_eq (by lib_nat)))
      | isFalse h2 => rw [ite_eq_right h2, Found.Pnp3491.ln_cst]; exact four_le i

/-- the output formula k = 5 c + d of the family: substitute pre x n c d into f. -/
def FW (n : Nat) (f : AF) (k : Nat) : AF := substA (sgm n (dmB 4 k).1 (dmB 4 k).2) f

theorem e50 (n : Nat) : 25 * (n + 2) = 25 * n + 50 := by lib_nat

def EW (e : PE) : PE := .mul (.c 2) (Found.Pnp3.comp e (.add (.mul (.c 25) .x) (.c 50)))

theorem pe_EW (e : PE) (n : Nat) : pe (EW e) n = 2 * pe e (25 * n + 50) := by
  show 2 * pe (Found.Pnp3.comp e (.add (.mul (.c 25) .x) (.c 50))) n = 2 * pe e (25 * n + 50)
  rw [Found.Pnp3.pe_comp]; rfl

/-- **the 25 output formulas of W5-STCONN from an ACC0 (code-length) family.** -/
theorem forms_of_accD (hW : Found.Pnp2329.InAccD W5L) :
    Exists fun e : PE => Exists fun dd : Nat => Exists fun M : Nat => forall n : Nat, Exists fun F : Nat -> AF =>
      (forall k, k < 25 -> (encA (F k) []).length <= pe e n /\ dpA (F k) <= dd /\ modLe M (F k)) /\
      forall c d, c < 5 -> d < 5 -> forall x : Nat -> Bool, evA x (F (5 * c + d)) = rch x n c d :=
  match hW with
  | ⟨e, d0, M, h⟩ => ⟨EW e, d0 + 1, M, fun n => match h (25 * (n + 2)) with
    | ⟨f, hl, hd, hm, hv⟩ => ⟨FW n f, fun k _ => ⟨by
        rw [pe_EW, ← e50]
        exact Nat.le_trans (Found.Pnp3491.len_sub _ (ln_sgm n _ _) f) (Nat.mul_le_mul_left 2 hl),
      Nat.le_trans (Found.Pnp3491.dp_sub _ 1 (dp_sgm n _ _) f) (Nat.add_le_add_right hd 1),
      Found.Pnp3491.mod_sub M _ (mod_sgm M n _ _) f hm⟩,
      fun c d hc hd5 x => by
        have hk : dmB 4 (5 * c + d) = (c, d) := dm_eq 4 c d (Nat.le_of_lt_succ hd5)
        show evA x (substA (sgm n (dmB 4 (5 * c + d)).1 (dmB 4 (5 * c + d)).2) f) = rch x n c d
        rw [hk, ev_sub]
        show evA (fun i => evA x (sgm n c d i)) f = rch x n c d
        rw [Found.Pnp2287.evA_ext _ _ (fun i => ev_sgm x n c d i) f,
          hv _ (Found.Pnp2454.len_gen _ _)]
        show (Nat.beq (dmB 24 (Found.Pnp2454.gen (25 * (n + 2)) (pre x n c d)).length).2 0 &&
          rch (asg (Found.Pnp2454.gen (25 * (n + 2)) (pre x n c d))) (dmB 24 (Found.Pnp2454.gen (25 * (n + 2)) (pre x n c d)).length).1 0 0) = _
        rw [Found.Pnp2454.len_gen, show dmB 24 (25 * (n + 2)) = (n + 2, 0) from dm_eq 24 (n + 2) 0 (Nat.zero_le 24)]
        show rch (asg (Found.Pnp2454.gen (25 * (n + 2)) (pre x n c d))) (n + 2) 0 0 = rch x n c d
        rw [Found.Pnp3492.rch_loc _ (pre x n c d) (n + 2) (fun i hi => Found.Pnp2454.asg_gen _ _ i hi) 0 0 (Nat.zero_lt_succ 4)]
        exact Found.Pnp3492.rch_pre x n c d hc hd5⟩⟩

end Found.Pnp3493

#print axioms Found.Pnp3493.dm_in
#print axioms Found.Pnp3493.e1
#print axioms Found.Pnp3493.dm_q
#print axioms Found.Pnp3493.dm_eq
#print axioms Found.Pnp3493.ev_sg
#print axioms Found.Pnp3493.ev_sgm
#print axioms Found.Pnp3493.dp_cst1
#print axioms Found.Pnp3493.dp_sgm
#print axioms Found.Pnp3493.mod_sgm
#print axioms Found.Pnp3493.four_le
#print axioms Found.Pnp3493.ln_sgm
#print axioms Found.Pnp3493.e50
#print axioms Found.Pnp3493.pe_EW
#print axioms Found.Pnp3493.forms_of_accD
