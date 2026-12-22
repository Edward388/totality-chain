/-
  T330 piece 2549. found/Pnp2549 -- chain 6-7, RedPP step 5h: the size of the templates.
  The weight cw f = sum over clauses of (length + 1) bounds the length of the binary template encoding:
  |tCnfB W f| <= 1 + (2 + 2W) cw f (len_tcnf). Weights: one Tseitin gate at most 10 (cw_ts), the circuit translation
  at most 16 per size unit (cw_tsC), KC at most 16 size + 4 (cw_KC), the unit clauses at most 2 per input (cw_units),
  the pattern template at most 16 size + 4 + 2N (cw_tmplK); maps keep the weight (cw_map), guarding at most doubles it
  (cw_guard), and the OR template weighs at most |Ts| + 2 + 2 sum of the block weights (cw_orT). Also |encF n| = 2n + 2
  (len_encF) and n < 2^n (lt_pow2), which fix the width.
    * cw, cw_app, cw_map, len_lc, len_tcnf, cw_ts, cw_tsC, cw_KC, cw_units, cw_tmplK, cw_guard, sumW, cw_glT,
      len_selT, cw_orT, len_dblT, len_encF, one_le_pow2, lt_pow2; arithmetic b10, b16.
  CIC dependence: none.
-/
import found.Pnp2547
import lib.Semi
namespace Found.Pnp2549
set_option autoImplicit false
open LibAccCoEdCnf (Lit)
open LibAccMcsp (mapB)
open LibAccBinCnf (TLit cLit tCnfB lenCl sumL len_tmpl)
open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2527 (ts)
open Found.Pnp2529 (clip tsC eqCl)
open Found.Pnp2533 (unitsT tmplK map_app')
open Found.Pnp2545 (ts_cnt gates_clip)
open Found.Pnp2547 (guardT glT selT orT renT len_mapB)
open Found.Pnp2537 (dblT encF)

/-- Total weight: clause lengths plus one per clause. -/
def cw {A : Type} : List (List A) -> Nat
  | [] => 0
  | c :: f => c.length + 1 + cw f

theorem cw_app {A : Type} : forall a b : List (List A), cw (a ++ b) = cw a + cw b
  | [], b => (Nat.zero_add _).symm
  | c :: a, b => by
    show c.length + 1 + cw (a ++ b) = c.length + 1 + cw a + cw b
    rw [cw_app a b]; generalize c.length = x; generalize cw a = y; generalize cw b = z; lib_nat

theorem cw_map {A B : Type} (g : A -> B) : forall f : List (List A), cw (mapB (mapB g) f) = cw f
  | [] => rfl
  | c :: f => by
    show (mapB g c).length + 1 + cw (mapB (mapB g) f) = c.length + 1 + cw f
    rw [len_mapB, cw_map g f]

theorem len_lc (W k : Nat) : 2 + k * (2 + 2 * W) <= (2 + 2 * W) * (k + 1) := by
  rw [show (2 + 2 * W) * (k + 1) = 2 + k * (2 + 2 * W) + 2 * W by lib_nat]; exact Nat.le_add_right _ _

theorem len_tcnf (W : Nat) (f : List (List TLit)) : (tCnfB W f).length <= 1 + (2 + 2 * W) * cw f := by
  rw [len_tmpl]
  refine Nat.add_le_add_left ?_ 1
  induction f with
  | nil => exact Nat.zero_le _
  | cons c f ih =>
    show lenCl W c + sumL (lenCl W) f <= (2 + 2 * W) * (c.length + 1 + cw f)
    rw [show (2 + 2 * W) * (c.length + 1 + cw f) = (2 + 2 * W) * (c.length + 1) + (2 + 2 * W) * cw f by lib_nat]
    exact Nat.add_le_add (len_lc W c.length) ih

theorem b10 (a b c d : Nat) (ha : a <= 10 * c) (hb : b <= 10 * d) : a + (b + 10) <= 10 * (c + d + 1) := by
  rw [show 10 * (c + d + 1) = 10 * c + (10 * d + 10) by lib_nat]
  exact Nat.add_le_add ha (Nat.add_le_add_right hb 10)

theorem cw_ts : forall (f : FmV (Sum Nat Nat)) (k : Nat), cw (ts f k).1 <= 10 * gatesV f
  | .var _, _ => Nat.zero_le _
  | .cst _, _ => Nat.zero_le _
  | .neg f, k => cw_ts f k
  | .and f g, k => by
    show cw ((ts f k).1 ++ ((ts g (ts f k).2.2).1 ++ [[(false, (1, (ts g (ts f k).2.2).2.2)), (ts f k).2.1],
       [(false, (1, (ts g (ts f k).2.2).2.2)), (ts g (ts f k).2.2).2.1],
       [(true, (1, (ts g (ts f k).2.2).2.2)), Found.Pnp2527.ng (ts f k).2.1, Found.Pnp2527.ng (ts g (ts f k).2.2).2.1]])) <= _
    rw [cw_app, cw_app]
    exact b10 _ _ _ _ (cw_ts f k) (cw_ts g _)
  | .or f g, k => by
    show cw ((ts f k).1 ++ ((ts g (ts f k).2.2).1 ++ [[(true, (1, (ts g (ts f k).2.2).2.2)), Found.Pnp2527.ng (ts f k).2.1],
       [(true, (1, (ts g (ts f k).2.2).2.2)), Found.Pnp2527.ng (ts g (ts f k).2.2).2.1],
       [(false, (1, (ts g (ts f k).2.2).2.2)), (ts f k).2.1, (ts g (ts f k).2.2).2.1]])) <= _
    rw [cw_app, cw_app]
    exact b10 _ _ _ _ (cw_ts f k) (cw_ts g _)

theorem b16 (a g s r : Nat) (ha : a <= 10 * g) (hr : r <= 16 * s) : a + (6 + r) <= 16 * (g + 1 + s) := by
  rw [show 16 * (g + 1 + s) = 10 * g + (6 * g + (16 + 16 * s)) by lib_nat]
  refine Nat.add_le_add ha (Nat.le_trans (Nat.add_le_add_left hr 6) ?_)
  rw [show 6 * g + (16 + 16 * s) = (6 + 16 * s) + (6 * g + 10) by lib_nat]; exact Nat.le_add_right _ _

theorem cw_tsC : forall (C : Circ) (w k : Nat), cw (tsC C w k) <= 16 * sizeC C
  | [], _, _ => Nat.zero_le _
  | f :: C, w, k => by
    show cw ((ts (clip w f) k).1 ++ (eqCl w (ts (clip w f) k).2.1 ++ tsC C (w + 1) (ts (clip w f) k).2.2)) <=
      16 * (gatesV f + 1 + sizeC C)
    rw [cw_app, cw_app]
    have h := cw_ts (clip w f) k
    rw [gates_clip] at h
    exact b16 _ _ _ _ h (cw_tsC C (w + 1) _)

theorem cw_KC (C : Circ) (o : Nat) : cw (Found.Pnp2531.KC C o) <= 16 * sizeC C + 4 := by
  show cw (tsC C 0 0 ++ [[(true, (2, o))], [(false, (3, 0))]]) <= _
  rw [cw_app]; exact Nat.add_le_add_right (cw_tsC C 0 0) 4

theorem cw_units (p : Nat -> Option (Sum Bool Nat)) : forall N : Nat, cw (unitsT p N) <= 2 * N
  | 0 => Nat.zero_le _
  | i + 1 => by
    show cw (match p i with | none => unitsT p i | some s => [(s, (0, i))] :: unitsT p i) <= 2 * (i + 1)
    have ih := cw_units p i
    have e : 2 * (i + 1) = 2 * i + 2 := by lib_nat
    cases p i with
    | none => rw [e]; exact Nat.le_trans ih (Nat.le_add_right _ 2)
    | some _ =>
      show 1 + 1 + cw (unitsT p i) <= 2 * (i + 1)
      rw [e, Nat.add_comm 2]; exact Nat.add_le_add_right ih 2

theorem cw_tmplK (C : Circ) (o : Nat) (p : Nat -> Option (Sum Bool Nat)) (N : Nat) :
    cw (tmplK C o p N) <= 16 * sizeC C + 4 + 2 * N := by
  show cw (mapB (mapB cLit) (Found.Pnp2531.KC C o) ++ unitsT p N) <= _
  rw [cw_app, cw_map]; exact Nat.add_le_add (cw_KC C o) (cw_units p N)

theorem cw_guard (t j : Nat) : forall f : List (List TLit), cw (guardT t j f) <= 2 * cw f
  | [] => Nat.zero_le _
  | c :: f => by
    show c.length + 1 + 1 + cw (guardT t j f) <= 2 * (c.length + 1 + cw f)
    rw [show 2 * (c.length + 1 + cw f) = (c.length + 1 + 1) + (c.length + 2 * cw f) by lib_nat]
    exact Nat.add_le_add_left (Nat.le_trans (cw_guard t j f) (Nat.le_add_left _ _)) _

def sumW : List (List (List TLit)) -> Nat
  | [] => 0
  | T :: Ts => cw T + sumW Ts

theorem cw_glT (t : Nat) : forall (Ts : List (List (List TLit))) (j : Nat), cw (glT t j Ts) <= 2 * sumW Ts
  | [], _ => Nat.zero_le _
  | T :: Ts, j => by
    show cw (guardT t j (mapB (mapB (renT (4 * j))) T) ++ glT t (j + 1) Ts) <= 2 * (cw T + sumW Ts)
    rw [cw_app, show 2 * (cw T + sumW Ts) = 2 * cw T + 2 * sumW Ts by lib_nat]
    refine Nat.add_le_add ?_ (cw_glT t Ts (j + 1))
    have h := cw_guard t j (mapB (mapB (renT (4 * j))) T)
    rw [cw_map] at h; exact h

theorem len_selT (t : Nat) : forall (m j : Nat), (selT t j m).length = m
  | 0, _ => rfl
  | m + 1, j => congrArg Nat.succ (len_selT t m (j + 1))

theorem cw_orT (t : Nat) (Ts : List (List (List TLit))) : cw (orT t Ts) <= Ts.length + 1 + 2 * sumW Ts := by
  show (selT t 0 Ts.length).length + 1 + cw (glT t 0 Ts) <= _
  rw [len_selT]; exact Nat.add_le_add_left (cw_glT t Ts 0) _

theorem len_dblT : forall (n k : Nat), (dblT k n).length = 2 * n
  | 0, _ => rfl
  | n + 1, k => by
    show (dblT (k + 1) n).length + 1 + 1 = 2 * (n + 1)
    rw [len_dblT n (k + 1)]; lib_nat

theorem len_encF (n : Nat) : (encF n).length = 2 * n + 2 := by
  show (dblT 0 n ++ [Sum.inl true, Sum.inl true]).length = 2 * n + 2
  rw [Found.Pnp650.len_app, len_dblT]; rfl

theorem one_le_pow2 : forall n : Nat, 1 <= 2 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    show 1 <= 2 ^ n * 2
    exact Nat.le_trans (one_le_pow2 n) (by rw [show 2 ^ n * 2 = 2 ^ n + 2 ^ n by lib_nat]; exact Nat.le_add_right _ _)

theorem lt_pow2 : forall n : Nat, n < 2 ^ n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => by
    show n + 1 < 2 ^ n * 2
    rw [show 2 ^ n * 2 = 2 ^ n + 2 ^ n by lib_nat]
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ (lt_pow2 n)) (Nat.add_le_add_left (one_le_pow2 n) _)

end Found.Pnp2549

#print axioms Found.Pnp2549.cw_app
#print axioms Found.Pnp2549.cw_map
#print axioms Found.Pnp2549.len_lc
#print axioms Found.Pnp2549.len_tcnf
#print axioms Found.Pnp2549.b10
#print axioms Found.Pnp2549.cw_ts
#print axioms Found.Pnp2549.b16
#print axioms Found.Pnp2549.cw_tsC
#print axioms Found.Pnp2549.cw_KC
#print axioms Found.Pnp2549.cw_units
#print axioms Found.Pnp2549.cw_tmplK
#print axioms Found.Pnp2549.cw_guard
#print axioms Found.Pnp2549.cw_glT
#print axioms Found.Pnp2549.len_selT
#print axioms Found.Pnp2549.cw_orT
#print axioms Found.Pnp2549.len_dblT
#print axioms Found.Pnp2549.len_encF
#print axioms Found.Pnp2549.one_le_pow2
#print axioms Found.Pnp2549.lt_pow2
