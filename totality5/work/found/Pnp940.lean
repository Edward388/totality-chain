/-
  T330 piece 940. found/Pnp940 -- reading an output field of any string (route (a)-2, route R1:
  the reads of Pnp855 and Pnp864 look only at the two bits after the pc field; so they run on any
  string, with the output value decoded from those bits, not only on encLog strings).

  out_runG: if the bit at bs + w is the first bit of encO2 ov and, when ov is some b, the bit at
  bs + w + 1 is b, the read of Pnp855 reaches the exit chosen by ov with the position at
  bs + w + 2. outreg_runG: the same for the read that pushes encOut ov on R. dec_bits: any two bits
  a, b at those places satisfy these conditions with ov = decO2 a b.
    * out_runG, outreg_runG, dec_bits.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp864

namespace Found.Pnp940

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt bitAt)
open Found.Pnp795 (encO2 decO2)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_jmp irun1_push)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp831 (beq_symm)
open Found.Pnp855 (OutAt outX cost_two)
open Found.Pnp864 (OutRegAt encOut)

theorem dec_bits (xs : List (List Bool)) (k p : Nat) (a b : Bool) (h0 : strAt xs k p = some a)
    (h1 : strAt xs k (p + 1) = some b) :
    strAt xs k p = bitAt (encO2 (decO2 a b)) 0 /\
      forall c, decO2 a b = some c -> strAt xs k (p + 1) = some c := by
  cases a with
  | false =>
    refine ⟨h0, fun c e => ?_⟩
    have e' : none = some c := e
    cases e'
  | true =>
    refine ⟨h0, fun c e => ?_⟩
    have e' : some b = some c := e
    cases e'; exact h1

theorem out_runG (xs : List (List Bool)) (q : List IIns) (o k i t Z O F T1 eN eF eT : Nat)
    (h : OutAt q o k i t Z O F T1 eN eF eT) (hit : Nat.beq i t = false) (w bs : Nat) (ov : Option Bool)
    (hb0 : strAt xs k (bs + w) = bitAt (encO2 ov) 0)
    (hb1 : forall b, ov = some b -> strAt xs k (bs + (w + 1)) = some b)
    (x : Nat -> List Bool) (hx : binV (x i) = bs + w) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 21 + 6 * ones (x i) /\
      IRuns xs q N o x (outX eN eF eT ov) y /\ binV (y i) = bs + w + 2 /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  have R0 := irun1_rdx xs q o k i o Z O h.rd0 x
  rw [hx, hb0] at R0
  cases e : ov with
  | none =>
    rw [e] at R0
    obtain ⟨N1, y, b1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 2 Z (x i) x h.cz rfl ht
    have R2 := irun1_jmp xs q (Z + 7 * 2) eN h.jz y
    refine ⟨1 + N1 + 1, y, ?_, iruns_seq xs q _ 1 o (Z + 7 * 2) eN x y y (iruns_seq xs q 1 _ o Z _ x x y R0 R1) R2, ?_, t1, k1⟩
    · have e2 : 1 + N1 + 1 + 6 * ones (y i) = N1 + 6 * ones (y i) + 2 := by lib_nat
      rw [e2]
      have e3 : 21 + 6 * ones (x i) = 9 * 2 + 6 * ones (x i) + 3 := by lib_nat
      rw [e3]
      exact Nat.le_trans (Nat.add_le_add_right b1 2) (Nat.add_le_add_left (Nat.le_succ 2) _)
    · rw [i1, hx]
  | some b =>
    rw [e] at R0
    have hb := hb1 b e
    obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 O (x i) x h.co rfl ht
    have R2 := irun1_rdx xs q (O + 7 * 1) k i (O + 7 * 1) F T1 h.rd1 y1
    rw [i1, hx, Nat.add_assoc, hb] at R2
    cases b with
    | false =>
      obtain ⟨N2, y, b2, R3, i3, t3, k3⟩ := iinc_chainA xs q i t hit 1 F (y1 i) y1 h.cf rfl t1
      have R4 := irun1_jmp xs q (F + 7 * 1) eF h.jf y
      refine ⟨1 + N1 + 1 + N2 + 1, y, ?_, ?_, ?_, t3, ?_⟩
      · exact cost_two N1 N2 _ _ _ b1 b2
      · exact iruns_seq xs q _ 1 o (F + 7 * 1) eF x y y
          (iruns_seq xs q _ _ o F _ x y1 y (iruns_seq xs q _ 1 o (O + 7 * 1) F x y1 y1
            (iruns_seq xs q 1 _ o O _ x x y1 R0 R1) R2) R3) R4
      · rw [i3, i1, hx]
      · intro r ri rt; rw [k3 r ri rt]; exact k1 r ri rt
    | true =>
      obtain ⟨N2, y, b2, R3, i3, t3, k3⟩ := iinc_chainA xs q i t hit 1 T1 (y1 i) y1 h.ct rfl t1
      have R4 := irun1_jmp xs q (T1 + 7 * 1) eT h.jt y
      refine ⟨1 + N1 + 1 + N2 + 1, y, ?_, ?_, ?_, t3, ?_⟩
      · exact cost_two N1 N2 _ _ _ b1 b2
      · exact iruns_seq xs q _ 1 o (T1 + 7 * 1) eT x y y
          (iruns_seq xs q _ _ o T1 _ x y1 y (iruns_seq xs q _ 1 o (O + 7 * 1) T1 x y1 y1
            (iruns_seq xs q 1 _ o O _ x x y1 R0 R1) R2) R3) R4
      · rw [i3, i1, hx]
      · intro r ri rt; rw [k3 r ri rt]; exact k1 r ri rt

theorem outreg_runG (xs : List (List Bool)) (q : List IIns) (o k i t Z O F T1 R eF eT X : Nat)
    (h : OutRegAt q o k i t Z O F T1 R eF eT X) (hit : Nat.beq i t = false) (hRi : Nat.beq R i = false)
    (hRt : Nat.beq R t = false) (w bs : Nat) (ov : Option Bool)
    (hb0 : strAt xs k (bs + w) = bitAt (encO2 ov) 0)
    (hb1 : forall b, ov = some b -> strAt xs k (bs + (w + 1)) = some b)
    (x : Nat -> List Bool) (hx : binV (x i) = bs + w) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 23 + 6 * ones (x i) /\ IRuns xs q N o x X y /\
      binV (y i) = bs + w + 2 /\ y t = [] /\ y R = encOut ov ++ x R /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r R = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := out_runG xs q o k i t Z O F T1 X eF eT h.ot hit w bs ov hb0 hb1 x hx ht
  have y1R : y1 R = x R := k1 R hRi hRt
  cases e : ov with
  | none =>
    rw [e] at R1
    refine ⟨N1, y1, Nat.le_trans b1 (Nat.add_le_add_right (Nat.le_add_right 21 2) _), R1, i1, t1, by rw [y1R]; rfl,
      fun r ri rt _ => k1 r ri rt⟩
  | some b =>
    rw [e] at R1
    cases b with
    | false =>
      have r2 := irun1_push xs q eF R false h.pf y1
      have r3 := irun1_jmp xs q (eF + 1) X h.jf (upd y1 R (false :: y1 R))
      refine ⟨N1 + 1 + 1, upd y1 R (false :: y1 R), ?_, iruns_seq xs q _ 1 o (eF + 1) X x _ _
        (iruns_seq xs q N1 1 o eF (eF + 1) x y1 _ R1 r2) r3, ?_, ?_, ?_, ?_⟩
      · rw [upd_other y1 R i _ (beq_symm R i hRi)]
        have e2 : N1 + 1 + 1 + 6 * ones (y1 i) = N1 + 6 * ones (y1 i) + 2 := by lib_nat
        have e3 : 23 + 6 * ones (x i) = 21 + 6 * ones (x i) + 2 := by lib_nat
        rw [e2, e3]
        exact Nat.add_le_add_right b1 2
      · rw [upd_other y1 R i _ (beq_symm R i hRi)]; exact i1
      · rw [upd_other y1 R t _ (beq_symm R t hRt)]; exact t1
      · rw [upd_same, y1R]; rfl
      · intro r ri rt rR; rw [upd_other y1 R r _ rR]; exact k1 r ri rt
    | true =>
      have r2 := irun1_push xs q eT R true h.pt y1
      have r3 := irun1_jmp xs q (eT + 1) X h.jt (upd y1 R (true :: y1 R))
      refine ⟨N1 + 1 + 1, upd y1 R (true :: y1 R), ?_, iruns_seq xs q _ 1 o (eT + 1) X x _ _
        (iruns_seq xs q N1 1 o eT (eT + 1) x y1 _ R1 r2) r3, ?_, ?_, ?_, ?_⟩
      · rw [upd_other y1 R i _ (beq_symm R i hRi)]
        have e2 : N1 + 1 + 1 + 6 * ones (y1 i) = N1 + 6 * ones (y1 i) + 2 := by lib_nat
        have e3 : 23 + 6 * ones (x i) = 21 + 6 * ones (x i) + 2 := by lib_nat
        rw [e2, e3]
        exact Nat.add_le_add_right b1 2
      · rw [upd_other y1 R i _ (beq_symm R i hRi)]; exact i1
      · rw [upd_other y1 R t _ (beq_symm R t hRt)]; exact t1
      · rw [upd_same, y1R]; rfl
      · intro r ri rt rR; rw [upd_other y1 R r _ rR]; exact k1 r ri rt

end Found.Pnp940

#print axioms Found.Pnp940.dec_bits
#print axioms Found.Pnp940.out_runG
#print axioms Found.Pnp940.outreg_runG
