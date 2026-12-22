/-
  lib/acc/AccMagPar.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md): the upper-bound shape of CHOPRS
  Theorem 49 (a lower bound above the magnification threshold that does not localize): L x = g (PARITY of block 1, …,
  PARITY of block m). noO counts oracle gates (q of CHOPRS Def 11), wiO the total oracle input wires (the measure of
  CHOPRS Prop 50 (E3)).
    cnt_vars, ev_par    a MOD 2 gate over a block of variables computes the parity of the block
    val_pg              the m parity gates give the list of block parities parL
    par_up              L x = g (parL x l m 0) has an oracle formula with size + leaves ≤ m + 1 + m·l, adaptivity ≤ 1,
                        fan-in ≤ m (UpLoc' of AccMagUp), one oracle gate (no_pg) and m oracle wires (wi_pg)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagUp

namespace LibAccMagPar
open Found.Pnp815 LibAccMagLocal LibAccMagDnf2 LibAccMagUp

def parB : List Bool → Bool
  | [] => false
  | b :: u => cond b (!parB u) (parB u)

theorem cnt_vars (O : List Bool → Bool) (x : Nat → Bool) : ∀ l o,
    cntO O x 2 (varsF o l) = cond (parB (blk x o l)) 1 0
  | 0, _ => rfl
  | l + 1, o => by
    show (match x o with
      | true => wrapM 2 (cntO O x 2 (varsF (o + 1) l) + 1)
      | false => cntO O x 2 (varsF (o + 1) l)) = cond (cond (x o) (!parB (blk x (o + 1) l)) (parB (blk x (o + 1) l))) 1 0
    rw [cnt_vars O x l (o + 1)]
    generalize x o = b
    generalize parB (blk x (o + 1) l) = p
    cases b <;> cases p <;> rfl

theorem ev_par (O : List Bool → Bool) (x : Nat → Bool) (l o : Nat) :
    evO O x (.modG 2 (varsF o l)) = parB (blk x o l) := by
  show (match cntO O x 2 (varsF o l) with | 0 => false | _ + 1 => true) = _
  rw [cnt_vars]
  cases parB (blk x o l) <;> rfl

/-- the m parity gates over blocks of length l from offset o. -/
def pgF (l : Nat) : Nat → Nat → OFL
  | 0, _ => .nil
  | m + 1, o => .cons (.modG 2 (varsF o l)) (pgF l m (o + l))

def parL (x : Nat → Bool) (l : Nat) : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, o => parB (blk x o l) :: parL x l m (o + l)

theorem val_pg (O : List Bool → Bool) (x : Nat → Bool) (l : Nat) : ∀ m o, valO O x (pgF l m o) = parL x l m o
  | 0, _ => rfl
  | m + 1, o => by
    show evO O x (.modG 2 (varsF o l)) :: valO O x (pgF l m (o + l)) = parL x l (m + 1) o
    rw [ev_par, val_pg O x l m (o + l)]; rfl

theorem lv_vars : ∀ l o, lvOL (varsF o l) = l
  | 0, _ => rfl
  | l + 1, o => by show 1 + lvOL (varsF (o + 1) l) = l + 1; rw [lv_vars l (o + 1)]; exact Nat.add_comm 1 l

theorem od_vars : ∀ l o, odOL (varsF o l) = 0
  | 0, _ => rfl
  | l + 1, o => by show Nat.max 0 (odOL (varsF (o + 1) l)) = 0; rw [od_vars l (o + 1)]; rfl

theorem sz_pg (l : Nat) : ∀ m o, szOL (pgF l m o) = m
  | 0, _ => rfl
  | m + 1, o => by
    show (szOL (varsF o l) + 1) + szOL (pgF l m (o + l)) = m + 1
    rw [sz_vars, sz_pg l m (o + l)]; exact Nat.add_comm 1 m

theorem lv_pg (l : Nat) : ∀ m o, lvOL (pgF l m o) = m * l
  | 0, _ => (Nat.zero_mul l).symm
  | m + 1, o => by
    show lvOL (varsF o l) + lvOL (pgF l m (o + l)) = (m + 1) * l
    rw [lv_vars, lv_pg l m (o + l)]
    lib_nat

theorem od_pg (l : Nat) : ∀ m o, odOL (pgF l m o) = 0
  | 0, _ => rfl
  | m + 1, o => by
    show Nat.max (odOL (varsF o l)) (odOL (pgF l m (o + l))) = 0
    rw [od_vars, od_pg l m (o + l)]; rfl

theorem fi_pg (l : Nat) : ∀ m o, fiOL (pgF l m o) = 0
  | 0, _ => rfl
  | m + 1, o => by
    show Nat.max (fiOL (varsF o l)) (fiOL (pgF l m (o + l))) = 0
    rw [fi_vars, fi_pg l m (o + l)]; rfl

theorem len_pg (l : Nat) : ∀ m o, lenOL (pgF l m o) = m
  | 0, _ => rfl
  | m + 1, o => congrArg (· + 1) (len_pg l m (o + l))

mutual
/-- the number of oracle gates. -/
def noO : OF → Nat
  | .var _ => 0
  | .neg f => noO f
  | .andG l => noOL l
  | .orG l => noOL l
  | .modG _ l => noOL l
  | .orc l => noOL l + 1
def noOL : OFL → Nat
  | .nil => 0
  | .cons f l => noO f + noOL l
end

mutual
/-- the total number of oracle input wires. -/
def wiO : OF → Nat
  | .var _ => 0
  | .neg f => wiO f
  | .andG l => wiOL l
  | .orG l => wiOL l
  | .modG _ l => wiOL l
  | .orc l => wiOL l + lenOL l
def wiOL : OFL → Nat
  | .nil => 0
  | .cons f l => wiO f + wiOL l
end

theorem no_vars : ∀ l o, noOL (varsF o l) = 0
  | 0, _ => rfl
  | l + 1, o => by show 0 + noOL (varsF (o + 1) l) = 0; rw [no_vars l (o + 1)]

theorem wi_vars : ∀ l o, wiOL (varsF o l) = 0
  | 0, _ => rfl
  | l + 1, o => by show 0 + wiOL (varsF (o + 1) l) = 0; rw [wi_vars l (o + 1)]

theorem no_pgs (l : Nat) : ∀ m o, noOL (pgF l m o) = 0
  | 0, _ => rfl
  | m + 1, o => by show noOL (varsF o l) + noOL (pgF l m (o + l)) = 0; rw [no_vars, no_pgs l m (o + l)]

theorem wi_pgs (l : Nat) : ∀ m o, wiOL (pgF l m o) = 0
  | 0, _ => rfl
  | m + 1, o => by show wiOL (varsF o l) + wiOL (pgF l m (o + l)) = 0; rw [wi_vars, wi_pgs l m (o + l)]

/-- the formula of CHOPRS Theorem 49's shape: one oracle gate over m parity gates. -/
def parF (l m : Nat) : OF := .orc (pgF l m 0)

theorem no_pg (l m : Nat) : noO (parF l m) = 1 := by
  show noOL (pgF l m 0) + 1 = 1; rw [no_pgs]

theorem wi_pg (l m : Nat) : wiO (parF l m) = m := by
  show wiOL (pgF l m 0) + lenOL (pgF l m 0) = m; rw [wi_pgs, len_pg]; exact Nat.zero_add m

/-- **The oracle formula of CHOPRS Theorem 49's shape.** -/
theorem par_up (g : List Bool → Bool) (l m : Nat) : UpLoc' (fun x => g (parL x l m 0)) (m + 1 + m * l) 1 m := by
  refine ⟨g, parF l m, Nat.le_of_eq ?_, Nat.le_of_eq ?_, Nat.le_of_eq ?_, fun x => ?_⟩
  · show szOL (pgF l m 0) + 1 + lvOL (pgF l m 0) = m + 1 + m * l
    rw [sz_pg, lv_pg]
  · show odOL (pgF l m 0) + 1 = 1
    rw [od_pg]
  · show Nat.max (lenOL (pgF l m 0)) (fiOL (pgF l m 0)) = m
    rw [len_pg, fi_pg]
    exact Nat.le_antisymm (LibAccModelTr.max_le' (Nat.le_refl m) (Nat.zero_le m)) (LibAccToLC.max_le_l m 0)
  · show g (valO g x (pgF l m 0)) = g (parL x l m 0)
    rw [val_pg]

end LibAccMagPar

#print axioms LibAccMagPar.cnt_vars
#print axioms LibAccMagPar.ev_par
#print axioms LibAccMagPar.val_pg
#print axioms LibAccMagPar.lv_vars
#print axioms LibAccMagPar.od_vars
#print axioms LibAccMagPar.sz_pg
#print axioms LibAccMagPar.lv_pg
#print axioms LibAccMagPar.od_pg
#print axioms LibAccMagPar.fi_pg
#print axioms LibAccMagPar.len_pg
#print axioms LibAccMagPar.no_vars
#print axioms LibAccMagPar.wi_vars
#print axioms LibAccMagPar.no_pgs
#print axioms LibAccMagPar.wi_pgs
#print axioms LibAccMagPar.no_pg
#print axioms LibAccMagPar.wi_pg
#print axioms LibAccMagPar.par_up
