/-
  T330 piece 1151. found/Pnp1151 -- the count-ones loop with a potential bound (route (a)-2, PNP_MAP
  note 91 (c): Pnp810 cnt_run bounds every INC of the position i by 6 |i| + 3, so counting d ones
  costs d (6 B + 6) + 1 with B above the length of i; here the run is bounded with the potential
  6 ones (i) of Pnp1142: counting d ones costs at most 12 d + 1 plus the drop of the potential, with
  no bound B).

  cntA: the arithmetic. cnt_runP.
    * cntA, cnt_runP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp810
import found.Pnp1142

namespace Found.Pnp1151

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp801 (irun1_push irun1_jmp)
open Found.Pnp779 (incL binV_inc)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp810 (CntAt trs trs_snoc)
open Found.Pnp819 (ones ones_inc)

theorem cntA (N3 N5 o0 o3 o5 d : Nat) (c3 : N3 + o3 <= 9 + o0) (b5 : N5 + o5 <= d * 12 + 1 + o3) :
    1 + 1 + N3 + 1 + N5 + o5 <= (d + 1) * 12 + 1 + o0 := by
  have p := Found.Pnp1142.pot2 N3 N5 _ _ _ _ _ c3 b5
  rw [show 1 + 1 + N3 + 1 + N5 + o5 = 3 + (N3 + N5 + o5) by lib_nat,
    show (d + 1) * 12 + 1 + o0 = 3 + (9 + (d * 12 + 1) + o0) by lib_nat]
  exact Nat.add_le_add_left p 3

theorem cnt_runP (xs : List (List Bool)) (q : List IIns) (o k i c t z : Nat) (h : CntAt q o k i c t z)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false) (base : Nat) :
    forall (d j : Nat) (x : Nat -> List Bool), binV (x i) = base + j -> x t = [] ->
      (forall e, e < d -> strAt xs k (base + j + e) = some true) -> strAt xs k (base + j + d) = some false ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= d * 12 + 1 + 6 * ones (x i) /\ IRuns xs q N o x z y /\
        binV (y i) = base + j + d /\ y c = trs d ++ x c /\ y t = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r
  | 0, j, x, hx, ht, _, hf => by
    have r1 := irun1_rdx xs q o k i o z (o + 1) h.rd x
    rw [hx] at r1
    rw [show base + j + 0 = base + j from rfl] at hf
    rw [hf] at r1
    exact ⟨1, x, by rw [Nat.zero_mul, Nat.zero_add]; exact Nat.le_refl _, r1, hx, rfl, ht, fun _ _ _ _ => rfl⟩
  | d + 1, j, x, hx, ht, hb, hf => by
    -- read a true bit
    have r1 := irun1_rdx xs q o k i o z (o + 1) h.rd x
    rw [hx, show base + j = base + j + 0 from rfl, hb 0 (Nat.succ_pos d)] at r1
    -- push true on c
    have r2 := irun1_push xs q (o + 1) c true h.ps x
    let x2 := upd x c (true :: x c)
    have x2i : x2 i = x i := upd_other x c i _ hic
    have x2t : x2 t = [] := (upd_other x c t _ htc).trans ht
    -- INC on i
    obtain ⟨N3, y3, b3, r3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc hit (x i) x2 x2i x2t
    -- jump back
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.jb y3
    -- the rest
    have hx' : binV (y3 i) = base + (j + 1) := by
      rw [a3, binV_inc, hx]; rfl
    have hb' : forall e, e < d -> strAt xs k (base + (j + 1) + e) = some true := fun e he => by
      have := hb (e + 1) (Nat.succ_lt_succ he)
      rw [show base + (j + 1) + e = base + j + (e + 1) by
        rw [← Nat.add_assoc, Nat.add_right_comm (base + j) 1 e, Nat.add_assoc (base + j) e 1]]
      exact this
    have hf' : strAt xs k (base + (j + 1) + d) = some false := by
      rw [show base + (j + 1) + d = base + j + (d + 1) by
        rw [← Nat.add_assoc, Nat.add_right_comm (base + j) 1 d, Nat.add_assoc (base + j) d 1]]
      exact hf
    obtain ⟨N5, y5, b5, r5, a5, c5, t5, k5⟩ := cnt_runP xs q o k i c t z h hic htc hit base d (j + 1) y3 hx' t3 hb' hf'
    have y3c : y3 c = true :: x c := by
      have hci : Nat.beq c i = false := by
        cases e : Nat.beq c i with
        | false => rfl
        | true => rw [Nat.eq_of_beq_eq_true e] at hic; rw [Found.Pnp10.beq_refl] at hic; cases hic
      have hct : Nat.beq c t = false := by
        cases e : Nat.beq c t with
        | false => rfl
        | true => rw [Nat.eq_of_beq_eq_true e] at htc; rw [Found.Pnp10.beq_refl] at htc; cases htc
      rw [k3 c hci hct]
      exact upd_same x c _
    refine ⟨1 + 1 + N3 + 1 + N5, y5, ?_, ?_, ?_, ?_, t5, ?_⟩
    · have c3 : N3 + 6 * ones (y3 i) <= 9 + 6 * ones (x i) := by
        rw [a3]; exact Found.Pnp1142.incP N3 _ _ _ b3 (ones_inc (x i))
      exact cntA N3 N5 _ _ _ d c3 b5
    · exact iruns_seq xs q _ _ o o z x y3 y5
        (iruns_seq xs q _ _ o (o + 2 + 7) o x y3 y3
          (iruns_seq xs q _ _ o (o + 2) (o + 2 + 7) x x2 y3
            (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x x2 r1 r2) r3) r4) r5
    · rw [a5]
      rw [show base + (j + 1) + d = base + j + (d + 1) by
        rw [← Nat.add_assoc, Nat.add_right_comm (base + j) 1 d, Nat.add_assoc (base + j) d 1]]
    · rw [c5, y3c, trs_snoc]
    · intro r ri rc rt
      rw [k5 r ri rc rt, k3 r ri rt]
      exact upd_other x c r _ rc

end Found.Pnp1151

#print axioms Found.Pnp1151.cntA
#print axioms Found.Pnp1151.cnt_runP
