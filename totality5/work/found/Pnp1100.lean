/-
  T330 piece 1100. found/Pnp1100 -- the length of an input string in unary (route (a)-2, route R1,
  the setup of the universal check: a loop reads string k at the binary index i, pushes one bit
  into register r for every position and increments i, and leaves at e when the index passes the
  end; with the amortized counter of Pnp819 the loop takes at most 12 d + 1 steps plus the counter
  potential for d remaining positions).

  LenAt: the four instructions of the loop. trs_snoc: one more bit at the end of trs d.
  bitAt_none: no bit past the end. len_loop: the run of the loop.
    * LenAt; trs_snoc, bitAt_none, bitAt_lt, bsel_some, arith, len_loop.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp819
import found.Pnp957

namespace Found.Pnp1100

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV bitAt strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx bsel3)
open Found.Pnp801 (irun1_push irun1_jmp)
open Found.Pnp804 (IIncChain)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)

structure LenAt (q : List IIns) (o k i t r e : Nat) : Prop where
  rd : Found.Pnp774.inthI q o = some (.rdx k i e (o + 1) (o + 1))
  ps : Found.Pnp774.inthI q (o + 1) = some (.base (.push r true))
  inc : IIncChain q (o + 2) i t 1
  jb : Found.Pnp774.inthI q (o + 9) = some (.base (.jmp o))

theorem trs_snoc : forall (d : Nat) (l : List Bool), trs d ++ true :: l = trs (d + 1) ++ l
  | 0, _ => rfl
  | d + 1, l => by
    show true :: (trs d ++ true :: l) = true :: (trs (d + 1) ++ l)
    rw [trs_snoc d l]

theorem bitAt_none : forall (l : List Bool) (p : Nat), l.length <= p -> bitAt l p = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, p + 1, h => bitAt_none l p (Nat.le_of_succ_le_succ h)

theorem bitAt_lt : forall (l : List Bool) (p : Nat), p < l.length -> Exists fun b => bitAt l p = some b
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | b :: _, 0, _ => ⟨b, rfl⟩
  | _ :: l, p + 1, h => bitAt_lt l p (Nat.le_of_succ_le_succ h)

theorem bsel_some (b : Bool) (e o : Nat) : bsel3 (some b) e o o = o := by
  cases b <;> rfl

theorem arith (N3 N5 A B C d : Nat) (h5 : N5 + A <= 12 * d + 1 + B) (h3 : N3 + B <= 9 * 1 + C) :
    1 + 1 + N3 + 1 + N5 + A <= 12 * (d + 1) + 1 + C := by
  have e1 : 1 + 1 + N3 + 1 + N5 + A = (N5 + A) + (N3 + 3) := by
    rw [Nat.add_assoc _ N5 A, Nat.add_comm _ (N5 + A), Nat.add_comm (1 + 1) N3, Nat.add_assoc N3 (1 + 1) 1]
  have e2 : (12 * d + 1 + B) + (N3 + 3) = (N3 + B) + (12 * d + 4) := by
    rw [Nat.add_comm (12 * d + 1 + B) (N3 + 3), Nat.add_assoc N3 3, Nat.add_assoc N3 B,
      Nat.add_comm (12 * d + 1) B, <- Nat.add_assoc 3 B, Nat.add_comm 3 B, Nat.add_assoc B 3,
      Nat.add_comm 3 (12 * d + 1), Nat.add_assoc (12 * d) 1 3]
  have e3 : (9 * 1 + C) + (12 * d + 4) = 12 * (d + 1) + 1 + C := by
    rw [Nat.add_right_comm (9 * 1) C (12 * d + 4), Nat.mul_succ, Nat.add_comm (9 * 1) (12 * d + 4),
      Nat.add_assoc (12 * d) 4]
    rw [Nat.mul_succ 12 d, Nat.add_assoc (12 * d) 12 1]
  rw [e1]
  refine Nat.le_trans (Nat.add_le_add_right h5 _) ?_
  rw [e2, ← e3]
  exact Nat.add_le_add_right h3 _

theorem len_loop (xs : List (List Bool)) (q : List IIns) (o k i t r e : Nat) (h : LenAt q o k i t r e)
    (s : List Bool) (hs : nthS xs k = some s) (hit : Nat.beq i t = false) (hri : Nat.beq r i = false)
    (hrt : Nat.beq r t = false) :
    forall (d : Nat) (x : Nat -> List Bool), binV (x i) + d = s.length -> x t = [] ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= 12 * d + 1 + 6 * ones (x i) /\
        IRuns xs q N o x e y /\ y r = trs d ++ x r /\ binV (y i) = s.length /\ y t = [] /\
        forall j, Nat.beq j r = false -> Nat.beq j i = false -> Nat.beq j t = false -> y j = x j
  | 0, x, hd, ht => by
    have hn : strAt xs k (binV (x i)) = none := by
      rw [Found.Pnp805.strAt_nthS xs k s hs]
      exact bitAt_none s _ (Nat.le_of_eq hd.symm)
    have R := irun1_rdx xs q o k i e (o + 1) (o + 1) h.rd x
    rw [hn] at R
    exact ⟨1, x, Nat.le_refl _, R, rfl, hd, ht, fun _ _ _ _ => rfl⟩
  | d + 1, x, hd, ht => by
    have hlt : binV (x i) < s.length := by
      rw [← hd]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) _)
    obtain ⟨b, hb⟩ := bitAt_lt s _ hlt
    have hsb : strAt xs k (binV (x i)) = some b := by
      rw [Found.Pnp805.strAt_nthS xs k s hs]
      exact hb
    have R1 := irun1_rdx xs q o k i e (o + 1) (o + 1) h.rd x
    rw [hsb, bsel_some] at R1
    have R2 := irun1_push xs q (o + 1) r true h.ps x
    let x2 := upd x r (true :: x r)
    have x2i : x2 i = x i := upd_other x r i _ (Found.Pnp831.beq_symm r i hri)
    have x2t : x2 t = [] := (upd_other x r t _ (Found.Pnp831.beq_symm r t hrt)).trans ht
    obtain ⟨N3, y3, b3, R3, v3, t3, k3⟩ := Found.Pnp819.iinc_chainA xs q i t hit 1 (o + 2) (x i) x2 h.inc x2i x2t
    have R4 := irun1_jmp xs q (o + 2 + 7 * 1) o h.jb y3
    have hd' : binV (y3 i) + d = s.length := by
      rw [v3, Nat.add_assoc, Nat.add_comm 1 d]
      exact hd
    obtain ⟨N5, y5, b5, R5, r5, v5, t5, k5⟩ := len_loop xs q o k i t r e h s hs hit hri hrt d y3 hd' t3
    have y3r : y3 r = true :: x r := by
      rw [k3 r hri hrt]
      exact upd_same x r _
    refine ⟨1 + 1 + N3 + 1 + N5, y5, ?_,
      iruns_seq xs q _ N5 o o e x y3 y5 (iruns_seq xs q _ 1 o (o + 2 + 7 * 1) o x y3 y3
        (iruns_seq xs q _ N3 o (o + 2) (o + 2 + 7 * 1) x x2 y3
          (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x x2 R1 R2) R3) R4) R5,
      by rw [r5, y3r, trs_snoc], v5, t5, fun j jr ji jt => ?_⟩
    · exact arith N3 N5 (6 * ones (y5 i)) (6 * ones (y3 i)) (6 * ones (x i)) d b5 b3
    · rw [k5 j jr ji jt, k3 j ji jt]
      exact upd_other x r j _ jr

end Found.Pnp1100
#print axioms Found.Pnp1100.trs_snoc
#print axioms Found.Pnp1100.bitAt_none
#print axioms Found.Pnp1100.bitAt_lt
#print axioms Found.Pnp1100.bsel_some
#print axioms Found.Pnp1100.arith
#print axioms Found.Pnp1100.len_loop
