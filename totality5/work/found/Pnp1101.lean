/-
  T330 piece 1101. found/Pnp1101 -- the length of an input string against a unary cap (route (a)-2,
  route R1, the setup of the universal check: as in Pnp1100, but every counted position also pops
  one bit of the cap register c; if the string ends first the loop leaves at e with the count in
  r and the rest of the cap in c, and if the cap runs out first it leaves at f -- so a string of
  any length costs at most 13 (cap) + 2 steps plus the counter potential, which keeps the checker
  linear when the last-phase string is arbitrary).

  LenCapAt: the five instructions. gsum, cnt4, b13: arithmetic. cap_ok, cap_over: the two exits.
    * LenCapAt; gsum, cnt4, b13, cap_step, cap_ok, cap_over.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1100

namespace Found.Pnp1101

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV bitAt strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx bsel3)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp804 (IIncChain)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp1100 (trs_snoc bitAt_none bitAt_lt bsel_some)

structure LenCapAt (q : List IIns) (o k i t r c e f : Nat) : Prop where
  rd : Found.Pnp774.inthI q o = some (.rdx k i e (o + 1) (o + 1))
  pc : Found.Pnp774.inthI q (o + 1) = some (.base (.pop c f (o + 2) (o + 2)))
  ps : Found.Pnp774.inthI q (o + 2) = some (.base (.push r true))
  inc : IIncChain q (o + 3) i t 1
  jb : Found.Pnp774.inthI q (o + 10) = some (.base (.jmp o))

theorem gsum (P N3 N5 A B C D : Nat) (h5 : N5 + A <= D + B) (h3 : N3 + B <= 9 + C) :
    P + N3 + N5 + A <= (P + 9 + D) + C := by
  rw [Nat.add_assoc (P + N3) N5 A]
  refine Nat.le_trans (Nat.add_le_add_left h5 _) ?_
  rw [Nat.add_assoc P N3, Nat.add_left_comm N3 D B, <- Nat.add_assoc P D]
  refine Nat.le_trans (Nat.add_le_add_left h3 _) ?_
  rw [<- Nat.add_assoc (P + D) 9 C, Nat.add_right_comm P D 9]
  exact Nat.le_refl _

theorem cnt4 (N3 N5 : Nat) : 1 + 1 + 1 + N3 + 1 + N5 = 4 + N3 + N5 := by
  rw [Nat.add_right_comm (1 + 1 + 1) N3 1]

theorem b13 (d E C : Nat) : 4 + 9 + (13 * d + E) + C = 13 * (d + 1) + E + C := by
  rw [Nat.add_comm (4 + 9) (13 * d + E), Nat.mul_succ, Nat.add_assoc (13 * d) E (4 + 9),
    Nat.add_assoc (13 * d) 13 E, Nat.add_comm E (4 + 9)]

section
variable (xs : List (List Bool)) (q : List IIns) (o k i t r c e f : Nat) (h : LenCapAt q o k i t r c e f)
  (s : List Bool) (hs : nthS xs k = some s) (hit : Nat.beq i t = false) (hri : Nat.beq r i = false)
  (hrt : Nat.beq r t = false) (hci : Nat.beq c i = false) (hct : Nat.beq c t = false) (hrc : Nat.beq r c = false)

include h hs hit hri hrt hci hct hrc in
/-- One counted position: read, pop the cap, push, increment, jump back. -/
theorem cap_step (x : Nat -> List Bool) (hlt : binV (x i) < s.length) (l : List Bool) (hc : x c = true :: l)
    (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 9 + 6 * ones (x i) /\
      IRuns xs q (1 + 1 + 1 + N + 1) o x o y /\ y r = true :: x r /\ y c = l /\ binV (y i) = binV (x i) + 1 /\
      y t = [] /\ forall j, Nat.beq j r = false -> Nat.beq j c = false -> Nat.beq j i = false -> Nat.beq j t = false ->
        y j = x j := by
  obtain ⟨b, hb⟩ := bitAt_lt s _ hlt
  have hsb : strAt xs k (binV (x i)) = some b := by
    rw [Found.Pnp805.strAt_nthS xs k s hs]
    exact hb
  have R1 := irun1_rdx xs q o k i e (o + 1) (o + 1) h.rd x
  rw [hsb, bsel_some] at R1
  have R2 := irun1_pop_cons xs q (o + 1) c f (o + 2) (o + 2) h.pc x true l hc
  let x2 := upd x c l
  have R3 := irun1_push xs q (o + 2) r true h.ps x2
  let x3 := upd x2 r (true :: x2 r)
  have x3i : x3 i = x i := by
    show upd x2 r _ i = x i
    rw [upd_other x2 r i _ (Found.Pnp831.beq_symm r i hri)]
    exact upd_other x c i _ (Found.Pnp831.beq_symm c i hci)
  have x3t : x3 t = [] := by
    show upd x2 r _ t = []
    rw [upd_other x2 r t _ (Found.Pnp831.beq_symm r t hrt)]
    exact (upd_other x c t _ (Found.Pnp831.beq_symm c t hct)).trans ht
  obtain ⟨N4, y4, b4, R4, v4, t4, k4⟩ := Found.Pnp819.iinc_chainA xs q i t hit 1 (o + 3) (x i) x3 h.inc x3i x3t
  have R5 := irun1_jmp xs q (o + 3 + 7 * 1) o h.jb y4
  refine ⟨N4, y4, b4, iruns_seq xs q _ 1 o (o + 3 + 7 * 1) o x y4 y4
    (iruns_seq xs q _ N4 o (o + 3) (o + 3 + 7 * 1) x x3 y4
      (iruns_seq xs q _ 1 o (o + 2) (o + 3) x x2 x3 (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x x2 R1 R2) R3) R4) R5,
    ?_, ?_, v4, t4, fun j jr jc ji jt => ?_⟩
  · rw [k4 r hri hrt]
    show upd x2 r _ r = _
    rw [upd_same, show x2 r = x r from upd_other x c r _ hrc]
  · rw [k4 c hci hct]
    show upd x2 r _ c = l
    rw [upd_other x2 r c _ (Found.Pnp831.beq_symm r c hrc)]
    exact upd_same x c l
  · rw [k4 j ji jt]
    show upd x2 r _ j = x j
    rw [upd_other x2 r j _ jr]
    exact upd_other x c j _ jc

include h hs hit hri hrt hci hct hrc in
/-- The string ends before the cap: the loop leaves at e with the count and the rest of the cap. -/
theorem cap_ok : forall (d m : Nat) (x : Nat -> List Bool), binV (x i) + d = s.length -> x c = trs (d + m) ->
    x t = [] ->
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 13 * d + 1 + 6 * ones (x i) /\
      IRuns xs q N o x e y /\ y r = trs d ++ x r /\ y c = trs m /\ binV (y i) = s.length /\ y t = [] /\
      forall j, Nat.beq j r = false -> Nat.beq j c = false -> Nat.beq j i = false -> Nat.beq j t = false -> y j = x j
  | 0, m, x, hd, hc, ht => by
    have hn : strAt xs k (binV (x i)) = none := by
      rw [Found.Pnp805.strAt_nthS xs k s hs]
      exact bitAt_none s _ (Nat.le_of_eq hd.symm)
    have R := irun1_rdx xs q o k i e (o + 1) (o + 1) h.rd x
    rw [hn] at R
    exact ⟨1, x, Nat.le_refl _, R, rfl, by rw [hc, Nat.zero_add], hd, ht, fun _ _ _ _ _ => rfl⟩
  | d + 1, m, x, hd, hc, ht => by
    have hlt : binV (x i) < s.length := by
      rw [<- hd]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) _)
    have hc' : x c = true :: trs (d + m) := by
      rw [hc, Nat.add_right_comm d 1 m]
      rfl
    obtain ⟨N3, y3, b3, R3, r3, c3, v3, t3, k3⟩ := cap_step xs q o k i t r c e f h s hs hit hri hrt hci hct hrc x hlt _ hc' ht
    have hd' : binV (y3 i) + d = s.length := by
      rw [v3, Nat.add_assoc, Nat.add_comm 1 d]
      exact hd
    obtain ⟨N5, y5, b5, R5, r5, c5, v5, t5, k5⟩ := cap_ok d m y3 hd' c3 t3
    refine ⟨1 + 1 + 1 + N3 + 1 + N5, y5, ?_, iruns_seq xs q _ N5 o o e x y3 y5 R3 R5,
      by rw [r5, r3, trs_snoc], c5, v5, t5, fun j jr jc ji jt => by rw [k5 j jr jc ji jt, k3 j jr jc ji jt]⟩
    rw [cnt4, <- b13]
    exact gsum 4 N3 N5 (6 * ones (y5 i)) (6 * ones (y3 i)) (6 * ones (x i)) (13 * d + 1) b5 b3

include h hs hit hri hrt hci hct hrc in
/-- The cap runs out before the string ends: the loop leaves at f. -/
theorem cap_over : forall (n : Nat) (x : Nat -> List Bool), binV (x i) + n < s.length -> x c = trs n -> x t = [] ->
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 13 * n + 2 + 6 * ones (x i) /\ IRuns xs q N o x f y
  | 0, x, hd, hc, _ => by
    obtain ⟨b, hb⟩ := bitAt_lt s _ hd
    have hsb : strAt xs k (binV (x i)) = some b := by
      rw [Found.Pnp805.strAt_nthS xs k s hs]
      exact hb
    have R1 := irun1_rdx xs q o k i e (o + 1) (o + 1) h.rd x
    rw [hsb, bsel_some] at R1
    have R2 := irun1_pop_nil xs q (o + 1) c f (o + 2) (o + 2) h.pc x hc
    refine ⟨1 + 1, x, ?_, iruns_seq xs q 1 1 o (o + 1) f x x x R1 R2⟩
    rw [Nat.mul_zero, Nat.zero_add]
    exact Nat.le_refl _
  | n + 1, x, hd, hc, ht => by
    have hlt : binV (x i) < s.length :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hd
    obtain ⟨N3, y3, b3, R3, _, c3, v3, t3, _⟩ := cap_step xs q o k i t r c e f h s hs hit hri hrt hci hct hrc x hlt _ hc ht
    have hd' : binV (y3 i) + n < s.length := by
      rw [v3, Nat.add_assoc, Nat.add_comm 1 n]
      exact hd
    obtain ⟨N5, y5, b5, R5⟩ := cap_over n y3 hd' c3 t3
    refine ⟨1 + 1 + 1 + N3 + 1 + N5, y5, ?_, iruns_seq xs q _ N5 o o f x y3 y5 R3 R5⟩
    rw [cnt4, <- b13]
    exact gsum 4 N3 N5 (6 * ones (y5 i)) (6 * ones (y3 i)) (6 * ones (x i)) (13 * n + 2) b5 b3

end

end Found.Pnp1101

#print axioms Found.Pnp1101.gsum
#print axioms Found.Pnp1101.cnt4
#print axioms Found.Pnp1101.b13
#print axioms Found.Pnp1101.cap_step
#print axioms Found.Pnp1101.cap_ok
#print axioms Found.Pnp1101.cap_over
