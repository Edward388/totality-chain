/-
  T330 piece 1205. found/Pnp1205 -- the clock prefix (route (a)-2, PNP_MAP note 91 progress 17,
  step (iv), clock C3b: a fixed program of 67 instructions in front of any program t puts one bit into
  the clock register 200, adds one bit per position of string 0 (the length loop of Pnp1100 with index
  202 and carry 203) and doubles 14 times (seven pairs of Pnp1204 with the spare register 201); it reaches
  67 with the clock trs (16384 (|s0| + 1)) after at most 65548 |s0| + 65552 steps, s0 the first input
  string (empty if there is none), and leaves every register outside 200..203 as it was).

  pre, s0, XC; xc_ne, pre_len, pre_dbl, pre_tail, pre_run.
    * pre, s0, XC; xc_ne, pre_len, pre_dbl, pre_tail, pre_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1204
import found.Pnp1202
import found.Pnp778
import lib.Semi

namespace Found.Pnp1205

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp778 (emp)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_push)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp1100 (LenAt len_loop)
open Found.Pnp1204 (DblAt Dbl2At Dbl2Chain dbl2_chain app_nil')

/-- The clock prefix. -/
def pre : List IIns := [
  .base (.push 200 true),
  .rdx 0 202 11 2 2,
  .base (.push 200 true),
  .base (.pop 202 6 6 4),
  .base (.push 203 true),
  .base (.jmp 3),
  .base (.push 202 true),
  .base (.pop 203 10 8 8),
  .base (.push 202 false),
  .base (.jmp 7),
  .base (.jmp 1),
  .base (.pop 200 15 12 12),
  .base (.push 201 true),
  .base (.push 201 true),
  .base (.jmp 11),
  .base (.pop 201 19 16 16),
  .base (.push 200 true),
  .base (.push 200 true),
  .base (.jmp 15),
  .base (.pop 200 23 20 20),
  .base (.push 201 true),
  .base (.push 201 true),
  .base (.jmp 19),
  .base (.pop 201 27 24 24),
  .base (.push 200 true),
  .base (.push 200 true),
  .base (.jmp 23),
  .base (.pop 200 31 28 28),
  .base (.push 201 true),
  .base (.push 201 true),
  .base (.jmp 27),
  .base (.pop 201 35 32 32),
  .base (.push 200 true),
  .base (.push 200 true),
  .base (.jmp 31),
  .base (.pop 200 39 36 36),
  .base (.push 201 true),
  .base (.push 201 true),
  .base (.jmp 35),
  .base (.pop 201 43 40 40),
  .base (.push 200 true),
  .base (.push 200 true),
  .base (.jmp 39),
  .base (.pop 200 47 44 44),
  .base (.push 201 true),
  .base (.push 201 true),
  .base (.jmp 43),
  .base (.pop 201 51 48 48),
  .base (.push 200 true),
  .base (.push 200 true),
  .base (.jmp 47),
  .base (.pop 200 55 52 52),
  .base (.push 201 true),
  .base (.push 201 true),
  .base (.jmp 51),
  .base (.pop 201 59 56 56),
  .base (.push 200 true),
  .base (.push 200 true),
  .base (.jmp 55),
  .base (.pop 200 63 60 60),
  .base (.push 201 true),
  .base (.push 201 true),
  .base (.jmp 59),
  .base (.pop 201 67 64 64),
  .base (.push 200 true),
  .base (.push 200 true),
  .base (.jmp 63)]

/-- The first input string, empty if there is none. -/
def s0 : List (List Bool) -> List Bool
  | [] => []
  | s :: _ => s

/-- The registers of the prefix and the clock. -/
def XC (r : Nat) : Bool := Nat.beq r 200 || (Nat.beq r 201 || (Nat.beq r 202 || Nat.beq r 203))

theorem xc_ne (r : Nat) (h : XC r = false) :
    Nat.beq r 200 = false /\ Nat.beq r 201 = false /\ Nat.beq r 202 = false /\ Nat.beq r 203 = false := by
  cases h0 : Nat.beq r 200 with
  | true => rw [XC, h0] at h; exact Bool.noConfusion h
  | false =>
    cases h1 : Nat.beq r 201 with
    | true => rw [XC, h0, h1] at h; exact Bool.noConfusion h
    | false =>
      cases h2 : Nat.beq r 202 with
      | true => rw [XC, h0, h1, h2] at h; exact Bool.noConfusion h
      | false =>
        cases h3 : Nat.beq r 203 with
        | true => rw [XC, h0, h1, h2, h3] at h; exact Bool.noConfusion h
        | false => exact ⟨rfl, rfl, rfl, rfl⟩

theorem pre_len (t : List IIns) : LenAt (pre ++ t) 1 0 202 203 200 11 :=
  ⟨rfl, rfl, fun m hm => by
    cases m with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ m => exact absurd (Nat.le_of_succ_le_succ hm) (Nat.not_succ_le_zero m), rfl⟩

theorem pre_dbl (t : List IIns) : Dbl2Chain (pre ++ t) 200 201 67 11 7 :=
  ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩, rfl⟩⟩⟩⟩⟩⟩⟩

theorem e_gen (d P : Nat) : (12 + 4 * P) * d + (4 * P + 16) = 1 + (12 * d + 1) + (4 * (P * (d + 1)) + 2 * 7) := by lib_nat

theorem e_big (d : Nat) : 65548 * d + 65552 = 1 + (12 * d + 1) + (4 * (16384 * (d + 1)) + 2 * 7) := e_gen d 16384

/-- After the first push and the length loop: the doubling chain. -/
theorem pre_tail (xs : List (List Bool)) (t : List IIns) (d N1 : Nat) (x : Nat -> List Bool)
    (R1 : IRuns xs (pre ++ t) (1 + N1) 0 emp 11 x) (hN1 : N1 <= 12 * d + 1)
    (hx : x 200 = trs (d + 1)) (hb : x 201 = []) (hk : forall j, XC j = false -> x j = []) :
    Exists fun N => Exists fun y => N <= 65548 * d + 65552 /\ IRuns xs (pre ++ t) N 0 emp 67 y /\
      y 200 = trs (16384 * (d + 1)) /\ forall j, XC j = false -> y j = [] := by
  obtain ⟨N2, y, h2, R2, ya, _, yk⟩ := dbl2_chain xs (pre ++ t) 200 201 67 rfl 7 11 (d + 1) x (pre_dbl t) hx hb
  refine ⟨1 + N1 + N2, y, ?_, iruns_seq xs _ _ _ 0 11 67 emp x y R1 R2, ya, fun j hj => ?_⟩
  · have a2 : N2 <= 4 * (16384 * (d + 1)) + 2 * 7 := Nat.le_trans (Nat.le_add_right _ _) h2
    rw [e_big d]
    exact Nat.add_le_add (Nat.add_le_add_left hN1 1) a2
  · have k := xc_ne j hj
    rw [yk j k.1 k.2.1]
    exact hk j hj

theorem pre_run (xs : List (List Bool)) (t : List IIns) :
    Exists fun N => Exists fun y => N <= 65548 * (s0 xs).length + 65552 /\ IRuns xs (pre ++ t) N 0 emp 67 y /\
      y 200 = trs (16384 * ((s0 xs).length + 1)) /\ forall j, XC j = false -> y j = [] := by
  have r0 := irun1_push xs (pre ++ t) 0 200 true rfl emp
  have h1b : forall j, Nat.beq j 200 = false -> (upd emp 200 (true :: emp 200)) j = [] := fun j h => upd_other emp 200 j _ h
  match xs with
  | [] =>
    have r1 := irun1_rdx [] (pre ++ t) 1 0 202 11 2 2 rfl (upd emp 200 (true :: emp 200))
    have R1 : IRuns [] (pre ++ t) (1 + 1) 0 emp 11 (upd emp 200 (true :: emp 200)) := iruns_seq [] _ 1 1 0 1 11 emp (upd emp 200 (true :: emp 200)) (upd emp 200 (true :: emp 200)) r0 r1
    exact pre_tail [] t 0 1 (upd emp 200 (true :: emp 200)) R1 (Nat.le_refl _) (upd_same emp 200 _) (h1b 201 rfl)
      (fun j hj => h1b j (xc_ne j hj).1)
  | s :: rest =>
    obtain ⟨N1, y1, hN1, R1, y1r, _, y1t, y1k⟩ := len_loop (s :: rest) (pre ++ t) 1 0 202 203 200 11 (pre_len t) s rfl
      rfl rfl rfl s.length (upd emp 200 (true :: emp 200)) (by show binV (upd emp 200 _ 202) + s.length = s.length; rw [upd_other emp 200 202 _ rfl]; exact Nat.zero_add _)
      (h1b 203 rfl)
    have a1 : N1 <= 12 * s.length + 1 := Nat.le_trans (Nat.le_add_right _ _) hN1
    have hy : y1 200 = trs (s.length + 1) := by
      rw [y1r]
      show trs s.length ++ upd emp 200 (true :: []) 200 = _
      rw [upd_same, Found.Pnp1100.trs_snoc, app_nil']
    have hb : y1 201 = [] := by rw [y1k 201 rfl rfl rfl]; exact h1b 201 rfl
    exact pre_tail (s :: rest) t s.length N1 y1 (iruns_seq _ _ 1 N1 0 1 11 emp (upd emp 200 (true :: emp 200)) y1 r0 R1) a1 hy hb
      (fun j hj => by
        have k := xc_ne j hj
        rw [y1k j k.1 k.2.2.1 k.2.2.2]; exact h1b j k.1)

end Found.Pnp1205

#print axioms Found.Pnp1205.xc_ne
#print axioms Found.Pnp1205.pre_len
#print axioms Found.Pnp1205.pre_dbl
#print axioms Found.Pnp1205.e_gen
#print axioms Found.Pnp1205.e_big
#print axioms Found.Pnp1205.pre_tail
#print axioms Found.Pnp1205.pre_run
