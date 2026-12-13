/-
  T330 piece 1113. found/Pnp1113 -- a unary multiple of a string length (route (a)-2, the setup of
  the diagonal simulator, PNP_MAP note 89 (S2): the time budget a * |x| + c is built in unary by a
  passes of the length loop of Pnp1100, each pass clearing the position register, counting the
  string and taking one bit off the pass counter A; a passes cost at most a * (24 |s| + 4) steps
  plus the first clear, so the budget costs time linear in |x| for a fixed a).

  MulAt: the pass counter test, the clear and the length loop. trs_app, mul_ar: the sums. mul_run.
    * MulAt; trs_app, mul_ar, mul_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1112
import found.Pnp1016

namespace Found.Pnp1113

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1100 (LenAt len_loop trs_snoc)

structure MulAt (q : List IIns) (o A k i t r E : Nat) : Prop where
  pa : inthI q o = some (.base (.pop A E (o + 1) (o + 1)))
  cl : ClrAt q (o + 1) i (o + 2)
  ln : LenAt q (o + 2) k i t r o

theorem trs_app (n : Nat) : forall (m : Nat) (l : List Bool), trs n ++ (trs m ++ l) = trs (n + m) ++ l
  | 0, _ => rfl
  | m + 1, l => by
    show trs n ++ (true :: (trs m ++ l)) = trs (n + (m + 1)) ++ l
    rw [trs_snoc n (trs m ++ l), trs_app (n + 1) m l, Nat.succ_add]
    rfl

theorem mul_ar (a S L L' N3 N5 : Nat) (h3 : N3 <= 12 * S + 1) (hL' : L' <= 12 * S + 1)
    (h5 : N5 <= a * (24 * S + 4) + L' + 1) :
    1 + (L + 1) + N3 + N5 <= (a + 1) * (24 * S + 4) + L + 1 := by
  have e1 : (a + 1) * (24 * S + 4) + L + 1 = (12 * S + 1) + (12 * S + 1) + (a * (24 * S + 4) + 1) + (L + 1) + 1 := by
    rw [Nat.succ_mul]
    lib_nat
  rw [e1]
  have e2 : 1 + (L + 1) + N3 + N5 = N3 + N5 + (L + 1) + 1 := by lib_nat
  rw [e2]
  refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
  rw [Nat.add_assoc (12 * S + 1) (12 * S + 1)]
  refine Nat.add_le_add h3 (Nat.le_trans h5 ?_)
  rw [Nat.add_right_comm (a * (24 * S + 4)) L' 1, Nat.add_comm (12 * S + 1) (a * (24 * S + 4) + 1)]
  exact Nat.add_le_add_left hL' _

theorem mul_run (xs : List (List Bool)) (q : List IIns) (o A k i t r E : Nat) (h : MulAt q o A k i t r E)
    (s : List Bool) (hs : nthS xs k = some s) (hit : Nat.beq i t = false) (hri : Nat.beq r i = false)
    (hrt : Nat.beq r t = false) (hAi : Nat.beq A i = false) (hAt : Nat.beq A t = false) (hAr : Nat.beq A r = false) :
    forall (a : Nat) (x : Nat -> List Bool), x A = trs a -> x t = [] ->
      Exists fun N => Exists fun y => N <= a * (24 * s.length + 4) + (x i).length + 1 /\ IRuns xs q N o x E y /\
        y r = trs (a * s.length) ++ x r /\ y A = [] /\ y t = [] /\
        forall j, Nat.beq j A = false -> Nat.beq j r = false -> Nat.beq j i = false -> Nat.beq j t = false -> y j = x j
  | 0, x, hA, ht => ⟨1, x, Nat.le_add_left 1 _, irun1_pop_nil xs q o A E (o + 1) (o + 1) h.pa x hA,
      by rw [Nat.zero_mul]; rfl, hA, ht, fun _ _ _ _ _ => rfl⟩
  | a + 1, x, hA, ht => by
    have R1 := irun1_pop_cons xs q o A E (o + 1) (o + 1) h.pa x true (trs a) hA
    let x1 := upd x A (trs a)
    have k1 : forall j, Nat.beq j A = false -> x1 j = x j := fun j hj => upd_other x A j _ hj
    have x1i : x1 i = x i := k1 i (Found.Pnp831.beq_symm A i hAi)
    obtain ⟨x2, R2, a2, k2⟩ := clr_run xs q (o + 1) i (o + 2) h.cl (x1 i) x1 rfl
    have x2t : x2 t = [] := by
      rw [k2 t (Found.Pnp831.beq_symm i t hit), k1 t (Found.Pnp831.beq_symm A t hAt)]
      exact ht
    have x2A : x2 A = trs a := by rw [k2 A hAi]; exact upd_same x A _
    obtain ⟨N3, x3, b3, R3, r3, _, t3, k3⟩ := len_loop xs q (o + 2) k i t r o h.ln s hs hit hri hrt s.length x2
      (by rw [a2]; exact Nat.zero_add _) x2t
    have N3b : N3 <= 12 * s.length + 1 := by
      have := Nat.le_trans (Nat.le_add_right N3 _) b3
      rw [a2] at this
      exact this
    have L3 : (x3 i).length <= 12 * s.length + 1 := by
      have := Found.Pnp1016.iruns_len xs q N3 (o + 2) o x2 x3 R3 i
      rw [a2] at this
      have h0 : (x3 i).length <= 0 + N3 := this
      rw [Nat.zero_add] at h0
      exact Nat.le_trans h0 N3b
    have x3A : x3 A = trs a := by rw [k3 A hAr hAi hAt]; exact x2A
    obtain ⟨N5, y, b5, R5, r5, a5, t5, k5⟩ := mul_run xs q o A k i t r E h s hs hit hri hrt hAi hAt hAr a x3 x3A t3
    refine ⟨1 + ((x1 i).length + 1) + N3 + N5, y, ?_, iruns_seq xs q _ N5 o o E x x3 y
      (iruns_seq xs q _ N3 o (o + 2) o x x2 x3 (iruns_seq xs q 1 _ o (o + 1) (o + 2) x x1 x2 R1 R2) R3) R5,
      ?_, a5, t5, fun j jA jr ji jt => ?_⟩
    · rw [x1i]
      exact mul_ar a s.length (x i).length (x3 i).length N3 N5 N3b L3 b5
    · rw [r5, r3, trs_app, k2 r hri, k1 r (Found.Pnp831.beq_symm A r hAr), Nat.succ_mul]
    · rw [k5 j jA jr ji jt, k3 j jr ji jt, k2 j ji]
      exact k1 j jA

end Found.Pnp1113

#print axioms Found.Pnp1113.trs_app
#print axioms Found.Pnp1113.mul_ar
#print axioms Found.Pnp1113.mul_run
