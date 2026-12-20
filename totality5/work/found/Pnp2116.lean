/-
  T330 piece 2116. found/Pnp2116 -- the first two bits of the front string (route (a)-2, concrete checker
  H10 step (v), part (E6) F1): the gadget HeadAt q o k2 p t H oL oC reads the first bits of string k2 at
  the binary position in p. When the string there starts 1 0 it moves p past the two bits and goes to oL
  (head_two false); when it starts 1 1 it moves p past them and goes to oC (head_two true); when it is
  empty, starts with 0, or is the single bit 1, it goes to H (head_hdr). These are the three branches of
  dZ2 (Pnp2115): the last-toucher test, the cone test and the header test. Each run keeps t empty and
  every register other than p, within 12 B + 30 steps when |p| + 2 <= B.

  HeadAt, e_pass, head_two, head_hdr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2114

namespace Found.Pnp2116

set_option autoImplicit false

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt bitAt)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp779 (lead incL binV_inc Keep keep_trans)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp804 (lead_le len_incL)
open Found.Pnp2114 (Pos pos_tail)

structure HeadAt (q : List IIns) (o k2 p t H oL oC : Nat) : Prop where
  i0 : inthI q o = some (.rdx k2 p H H (o + 1))
  inc1 : IIncAt q (o + 1) p t
  i8 : inthI q (o + 8) = some (.rdx k2 p H (o + 9) (o + 17))
  inc2 : IIncAt q (o + 9) p t
  i16 : inthI q (o + 16) = some (.base (.jmp oL))
  inc3 : IIncAt q (o + 17) p t
  i24 : inthI q (o + 24) = some (.base (.jmp oC))

theorem e_pass (a c B : Nat) (ha : a <= 6 * B + 3) (hc : c <= 6 * B + 3) : 1 + (a + (1 + (c + 1))) <= 12 * B + 30 := by
  have h := Nat.add_le_add_left (Nat.add_le_add ha (Nat.add_le_add_left (Nat.add_le_add_right hc 1) 1)) 1
  refine Nat.le_trans h ?_
  have e : 12 * B + 30 = 1 + ((6 * B + 3) + (1 + ((6 * B + 3) + 1))) + 21 := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

section
variable (xs : List (List Bool)) (q : List IIns) (o k2 p t H oL oC : Nat) (he : HeadAt q o k2 p t H oL oC)
  (hpt : Nat.beq p t = false)
include he hpt

theorem head_two (B : Nat) (b : Bool) (z : List Bool) (x : Nat -> List Bool) (l : List Bool)
    (hp : x p = l) (ht : x t = []) (hP : Pos xs k2 (binV l) (true :: b :: z)) (hB : l.length + 2 <= B) :
    Exists fun N => Exists fun y => N <= 12 * B + 30 /\
      IRuns xs q N o x (match b with | false => oL | true => oC) y /\
      y p = incL (incL l) /\ Pos xs k2 (binV (incL (incL l))) z /\ (incL (incL l)).length <= B /\
      y t = [] /\ Keep p t x y := by
  have s := irun1_rdx xs q o k2 p H H (o + 1) he.i0 x
  have h0 : strAt xs k2 (binV l) = some true := hP 0
  rw [hp, h0] at s
  obtain ⟨N1, y1, h1, R1, p1, t1, k1⟩ := iinc_run xs q (o + 1) p t he.inc1 hpt l x hp ht
  have hP1 := pos_tail xs k2 (binV l) true (b :: z) hP
  have hP2 := pos_tail xs k2 (binV l + 1) b z hP1
  have s1 := irun1_rdx xs q (o + 1 + 7) k2 p H (o + 9) (o + 17) he.i8 y1
  have h1' : strAt xs k2 (binV l + 1) = some b := hP1 0
  rw [p1, binV_inc, h1'] at s1
  have hl1 : lead l <= B := Nat.le_trans (lead_le l) (Nat.le_trans (Nat.le_add_right _ _) hB)
  have hLl : (incL l).length <= l.length + 1 := len_incL l
  have hl2 : lead (incL l) <= B := Nat.le_trans (lead_le _) (Nat.le_trans hLl
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ 1) l.length) hB))
  have hL2 : (incL (incL l)).length <= B :=
    Nat.le_trans (len_incL (incL l)) (Nat.le_trans (Nat.add_le_add_right hLl 1) hB)
  have hPf : Pos xs k2 (binV (incL (incL l))) z := by rw [binV_inc, binV_inc]; exact hP2
  cases b with
  | false =>
    obtain ⟨N2, y2, h2, R2, p2, t2, k2'⟩ := iinc_run xs q (o + 9) p t he.inc2 hpt (incL l) y1 p1 t1
    have s2 := irun1_jmp xs q (o + 9 + 7) oL he.i16 y2
    exact ⟨1 + (N1 + (1 + (N2 + 1))), y2,
      e_pass N1 N2 B (Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl1) 3))
        (Nat.le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl2) 3)),
      iruns_seq xs q 1 _ _ _ _ _ _ _ s (iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s1
        (iruns_seq xs q N2 1 _ _ _ _ _ _ R2 s2))), p2, hPf, hL2, t2, keep_trans p t _ _ _ k1 k2'⟩
  | true =>
    obtain ⟨N2, y2, h2, R2, p2, t2, k2'⟩ := iinc_run xs q (o + 17) p t he.inc3 hpt (incL l) y1 p1 t1
    have s2 := irun1_jmp xs q (o + 17 + 7) oC he.i24 y2
    exact ⟨1 + (N1 + (1 + (N2 + 1))), y2,
      e_pass N1 N2 B (Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl1) 3))
        (Nat.le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl2) 3)),
      iruns_seq xs q 1 _ _ _ _ _ _ _ s (iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s1
        (iruns_seq xs q N2 1 _ _ _ _ _ _ R2 s2))), p2, hPf, hL2, t2, keep_trans p t _ _ _ k1 k2'⟩

theorem head_hdr (B : Nat) (z2 : List Bool) (x : Nat -> List Bool) (l : List Bool)
    (hp : x p = l) (ht : x t = []) (hP : Pos xs k2 (binV l) z2) (hB : l.length + 2 <= B)
    (hz : z2 = [] \/ (Exists fun z => z2 = false :: z) \/ z2 = [true]) :
    Exists fun N => Exists fun y => N <= 12 * B + 30 /\ IRuns xs q N o x H y /\ y t = [] /\ Keep p t x y := by
  have s := irun1_rdx xs q o k2 p H H (o + 1) he.i0 x
  have hC : 1 <= 12 * B + 30 := Nat.le_add_left 1 (12 * B + 29)
  cases hz with
  | inl e =>
    have h0 : strAt xs k2 (binV l) = none := by rw [e] at hP; exact hP 0
    rw [hp, h0] at s
    exact ⟨1, x, hC, s, ht, fun _ _ _ => rfl⟩
  | inr hz' =>
    cases hz' with
    | inl ex =>
      obtain ⟨z, e⟩ := ex
      have h0 : strAt xs k2 (binV l) = some false := by rw [e] at hP; exact hP 0
      rw [hp, h0] at s
      exact ⟨1, x, hC, s, ht, fun _ _ _ => rfl⟩
    | inr e =>
      rw [e] at hP
      have h0 : strAt xs k2 (binV l) = some true := hP 0
      rw [hp, h0] at s
      obtain ⟨N1, y1, h1, R1, p1, t1, k1⟩ := iinc_run xs q (o + 1) p t he.inc1 hpt l x hp ht
      have s1 := irun1_rdx xs q (o + 1 + 7) k2 p H (o + 9) (o + 17) he.i8 y1
      have hP1 := pos_tail xs k2 (binV l) true [] hP
      have h1' : strAt xs k2 (binV l + 1) = none := hP1 0
      rw [p1, binV_inc, h1'] at s1
      have hl1 : lead l <= B := Nat.le_trans (lead_le l) (Nat.le_trans (Nat.le_add_right _ _) hB)
      have hn : 1 + (N1 + 1) <= 12 * B + 30 := by
        have a := Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl1) 3)
        have b := e_pass N1 0 B a (Nat.zero_le _)
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_left 1 1) N1) 1) b
      exact ⟨1 + (N1 + 1), y1, hn, iruns_seq xs q 1 _ _ _ _ _ _ _ s (iruns_seq xs q N1 1 _ _ _ _ _ _ R1 s1), t1, k1⟩

end

end Found.Pnp2116

#print axioms Found.Pnp2116.e_pass
#print axioms Found.Pnp2116.head_two
#print axioms Found.Pnp2116.head_hdr
