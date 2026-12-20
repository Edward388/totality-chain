/-
  T330 piece 2114. found/Pnp2114 -- reading one number of the front string (route (a)-2, concrete checker
  H10 step (v), part (E6) F2): the gadget DecBAt q o k2 p d t E reads, from string k2 at the binary
  position in p, a number written as in Pnp2109 (a continue bit before each bit, a stop bit at the end;
  running past the end of the string also ends it). With Pos: string k2 from position n on reads z, it
  pushes the bits of (decB z).1 on d (last bit on top, revOnto), leaves p at a position from which the
  string reads (decB z).2, keeps t empty and every other register, and ends at E within
  (|z| + 1) (12 B + 30) steps when |p| + |z| <= B (decb_run).

  DecBAt, Pos, revOnto, le_mulC, e_two', e_rec, pos_tail, decb_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1289
import found.Pnp2109

namespace Found.Pnp2114

set_option autoImplicit false

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt bitAt)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp801 (irun1_push irun1_jmp)
open Found.Pnp779 (lead incL binV_inc Keep)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp804 (lead_le len_incL)
open Found.Pnp1289 (Keep4)
open Found.Pnp2109 (decB)

structure DecBAt (q : List IIns) (o k2 p d t E : Nat) : Prop where
  i0 : inthI q o = some (.rdx k2 p E (o + 20) (o + 1))
  inc1 : IIncAt q (o + 1) p t
  i8 : inthI q (o + 8) = some (.rdx k2 p E (o + 9) (o + 11))
  i9 : inthI q (o + 9) = some (.base (.push d false))
  i10 : inthI q (o + 10) = some (.base (.jmp (o + 12)))
  i11 : inthI q (o + 11) = some (.base (.push d true))
  inc2 : IIncAt q (o + 12) p t
  i19 : inthI q (o + 19) = some (.base (.jmp o))
  inc3 : IIncAt q (o + 20) p t
  i27 : inthI q (o + 27) = some (.base (.jmp E))

/-- String k2 reads z from position n on. -/
def Pos (xs : List (List Bool)) (k2 n : Nat) (z : List Bool) : Prop := forall i, strAt xs k2 (n + i) = bitAt z i

/-- The bits pushed one by one onto acc. -/
def revOnto : List Bool -> List Bool -> List Bool
  | [], a => a
  | b :: l, a => revOnto l (b :: a)

theorem le_mulC (C : Nat) : forall m : Nat, C <= (m + 1) * C
  | 0 => Nat.le_of_eq (Nat.one_mul C).symm
  | m + 1 => by
    rw [Nat.succ_mul]
    exact Nat.le_trans (le_mulC C m) (Nat.le_add_right _ _)

theorem e_rec (r C : Nat) : C + (r + 1) * C <= (r + 2 + 1) * C := by
  have e : (r + 2 + 1) * C = (C + (r + 1) * C) + C := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem pos_tail (xs : List (List Bool)) (k2 n : Nat) (b : Bool) (z : List Bool) (h : Pos xs k2 n (b :: z)) :
    Pos xs k2 (n + 1) z := by
  intro i
  rw [Found.Pnp1289.e_pos n i]
  exact h (i + 1)

/-- An increment of p inside the gadget keeps d. -/
theorem inc_d (xs : List (List Bool)) (q : List IIns) (p d t : Nat) (hpt : Nat.beq p t = false) (hdp : Nat.beq d p = false)
    (hdt : Nat.beq d t = false) (o' : Nat) (hi : IIncAt q o' p t) (x : Nat -> List Bool) (l : List Bool) (hp : x p = l) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 6 * lead l + 3 /\ IRuns xs q N o' x (o' + 7) y /\
      y p = incL l /\ y t = [] /\ y d = x d /\ Keep p t x y := by
  obtain ⟨N, y, h1, R, a, b, k⟩ := iinc_run xs q o' p t hi hpt l x hp ht
  exact ⟨N, y, h1, R, a, b, k d hdp hdt, k⟩

section
variable (xs : List (List Bool)) (q : List IIns) (o k2 p d t E : Nat) (he : DecBAt q o k2 p d t E)
  (hpt : Nat.beq p t = false) (hdp : Nat.beq d p = false) (hdt : Nat.beq d t = false)
  (hpd : Nat.beq p d = false) (htd : Nat.beq t d = false)
include he hpt hdp hdt hpd htd

theorem decb_run (B : Nat) : forall (z : List Bool) (x : Nat -> List Bool) (l acc : List Bool),
    x p = l -> x t = [] -> x d = acc -> Pos xs k2 (binV l) z -> l.length + z.length <= B ->
    Exists fun N => Exists fun y => Exists fun l' : List Bool => N <= (z.length + 1) * (12 * B + 30) /\
      IRuns xs q N o x E y /\ y p = l' /\ Pos xs k2 (binV l') (decB z).2 /\ l'.length + (decB z).2.length <= B /\
      y t = [] /\ y d = revOnto (decB z).1 acc /\ Keep4 p t d d x y
  | [], x, l, acc, hp, ht, hd, hP, hB => by
    have s := irun1_rdx xs q o k2 p E (o + 20) (o + 1) he.i0 x
    have h0 : strAt xs k2 (binV l) = none := hP 0
    rw [hp, h0] at s
    exact ⟨1, x, l, le_mulC _ 0 |> Nat.le_trans (Nat.le_add_left 1 (12 * B + 29)), s, hp, hP, hB, ht, hd,
      fun _ _ _ _ _ => rfl⟩
  | false :: r, x, l, acc, hp, ht, hd, hP, hB => by
    have s := irun1_rdx xs q o k2 p E (o + 20) (o + 1) he.i0 x
    have h0 : strAt xs k2 (binV l) = some false := hP 0
    rw [hp, h0] at s
    obtain ⟨N1, y1, h1, R1, p1, t1, d1, k1⟩ := inc_d xs q p d t hpt hdp hdt (o + 20) he.inc3 x l hp ht
    have s2 := irun1_jmp xs q (o + 20 + 7) E he.i27 y1
    have hl : lead l <= B := Nat.le_trans (lead_le l) (Nat.le_trans (Nat.le_add_right _ _) hB)
    refine ⟨1 + (N1 + 1), y1, incL l, ?_, iruns_seq xs q 1 _ _ _ _ _ _ _ s (iruns_seq xs q N1 1 _ _ _ _ _ _ R1 s2), p1,
      ?_, ?_, t1, ?_, ?_⟩
    · have a : 1 + (N1 + 1) <= 12 * B + 30 := by
        have b : 1 + (N1 + 1) <= 1 + ((6 * lead l + 3) + 1) := Nat.add_le_add_left (Nat.add_le_add_right h1 1) 1
        refine Nat.le_trans b ?_
        have c : 1 + ((6 * lead l + 3) + 1) = 6 * lead l + 5 := by lib_nat
        rw [c]
        have d' : 6 * lead l + 5 <= 6 * B + 5 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl) 5
        refine Nat.le_trans d' ?_
        have f : 12 * B + 30 = (6 * B + 5) + (6 * B + 25) := by lib_nat
        rw [f]; exact Nat.le_add_right _ _
      exact Nat.le_trans a (le_mulC _ _)
    · rw [binV_inc]; exact pos_tail xs k2 (binV l) false r hP
    · have a := Nat.add_le_add_right (len_incL l) r.length
      refine Nat.le_trans a (Nat.le_trans (Nat.le_of_eq (Found.Pnp1289.e_len l.length r.length)) hB)
    · rw [d1, hd]; rfl
    · intro i a b _ _; exact k1 i a b
  | true :: [], x, l, acc, hp, ht, hd, hP, hB => by
    have s := irun1_rdx xs q o k2 p E (o + 20) (o + 1) he.i0 x
    have h0 : strAt xs k2 (binV l) = some true := hP 0
    rw [hp, h0] at s
    obtain ⟨N1, y1, h1, R1, p1, t1, d1, k1⟩ := inc_d xs q p d t hpt hdp hdt (o + 1) he.inc1 x l hp ht
    have s2 := irun1_rdx xs q (o + 1 + 7) k2 p E (o + 9) (o + 11) he.i8 y1
    have hP1 := pos_tail xs k2 (binV l) true [] hP
    have h1' : strAt xs k2 (binV l + 1) = none := hP1 0
    rw [p1, binV_inc, h1'] at s2
    have hl : lead l <= B := Nat.le_trans (lead_le l) (Nat.le_trans (Nat.le_add_right _ _) hB)
    refine ⟨1 + (N1 + 1), y1, incL l, ?_, iruns_seq xs q 1 _ _ _ _ _ _ _ s (iruns_seq xs q N1 1 _ _ _ _ _ _ R1 s2), p1,
      ?_, ?_, t1, ?_, ?_⟩
    · have a : 1 + (N1 + 1) <= 12 * B + 30 := by
        have b : 1 + (N1 + 1) <= 1 + ((6 * lead l + 3) + 1) := Nat.add_le_add_left (Nat.add_le_add_right h1 1) 1
        refine Nat.le_trans b ?_
        have c : 1 + ((6 * lead l + 3) + 1) = 6 * lead l + 5 := by lib_nat
        rw [c]
        have d' : 6 * lead l + 5 <= 6 * B + 5 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl) 5
        refine Nat.le_trans d' ?_
        have f : 12 * B + 30 = (6 * B + 5) + (6 * B + 25) := by lib_nat
        rw [f]; exact Nat.le_add_right _ _
      exact Nat.le_trans a (le_mulC _ _)
    · rw [binV_inc]; exact hP1
    · have a := Nat.add_le_add_right (len_incL l) 0
      exact Nat.le_trans a (Nat.le_trans (Nat.le_of_eq rfl) hB)
    · rw [d1, hd]; rfl
    · intro i a b _ _; exact k1 i a b
  | true :: b :: r, x, l, acc, hp, ht, hd, hP, hB => by
    have s := irun1_rdx xs q o k2 p E (o + 20) (o + 1) he.i0 x
    have h0 : strAt xs k2 (binV l) = some true := hP 0
    rw [hp, h0] at s
    obtain ⟨N1, y1, h1, R1, p1, t1, d1, k1⟩ := inc_d xs q p d t hpt hdp hdt (o + 1) he.inc1 x l hp ht
    have hP1 := pos_tail xs k2 (binV l) true (b :: r) hP
    have hP2 := pos_tail xs k2 (binV l + 1) b r hP1
    let y2 := upd y1 d (b :: y1 d)
    have mid : Exists fun N2 => N2 <= 3 /\ IRuns xs q N2 (o + 1 + 7) y1 (o + 12) y2 := by
      have s2 := irun1_rdx xs q (o + 1 + 7) k2 p E (o + 9) (o + 11) he.i8 y1
      have h1' : strAt xs k2 (binV l + 1) = some b := hP1 0
      rw [p1, binV_inc, h1'] at s2
      cases b with
      | false =>
        have a1 := irun1_push xs q (o + 9) d false he.i9 y1
        have a2 := irun1_jmp xs q (o + 9 + 1) (o + 12) he.i10 (upd y1 d (false :: y1 d))
        exact ⟨1 + (1 + 1), Nat.le_refl 3, iruns_seq xs q 1 _ _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ a1 a2)⟩
      | true =>
        have a1 := irun1_push xs q (o + 11) d true he.i11 y1
        exact ⟨1 + 1, Nat.le_succ 2, iruns_seq xs q 1 1 _ _ _ _ _ _ s2 a1⟩
    obtain ⟨N2, h2, R2⟩ := mid
    have y2p : y2 p = incL l := by show upd y1 d _ p = incL l; rw [upd_other y1 d p _ hpd]; exact p1
    have y2t : y2 t = [] := by show upd y1 d _ t = []; rw [upd_other y1 d t _ htd]; exact t1
    obtain ⟨N3, y3, h3, R3, p3, t3, d3, k3⟩ := inc_d xs q p d t hpt hdp hdt (o + 12) he.inc2 y2 (incL l) y2p y2t
    have s4 := irun1_jmp xs q (o + 12 + 7) o he.i19 y3
    have y3d : y3 d = b :: acc := by rw [d3]; show upd y1 d _ d = _; rw [upd_same, d1, hd]
    have hPr : Pos xs k2 (binV (incL (incL l))) r := by rw [binV_inc, binV_inc]; exact hP2
    have hLl : (incL l).length <= l.length + 1 := len_incL l
    have hLr : (incL (incL l)).length + r.length <= B := by
      have a := Nat.add_le_add_right (Nat.le_trans (len_incL (incL l)) (Nat.add_le_add_right hLl 1)) r.length
      refine Nat.le_trans a (Nat.le_trans (Nat.le_of_eq ?_) hB)
      show l.length + 1 + 1 + r.length = l.length + (r.length + 1 + 1)
      lib_nat
    obtain ⟨NR, yR, l', hR, RR, pR, PR, LR, tR, dR, kR⟩ :=
      decb_run B r y3 (incL (incL l)) (b :: acc) p3 t3 y3d hPr hLr
    have hl1 : lead l <= B := Nat.le_trans (lead_le l) (Nat.le_trans (Nat.le_add_right _ _) hB)
    have hl2 : lead (incL l) <= B := Nat.le_trans (lead_le _) (Nat.le_trans hLl
      (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le (r.length + 1))) l.length) hB))
    refine ⟨1 + (N1 + (N2 + (N3 + (1 + NR)))), yR, l', ?_,
      iruns_seq xs q 1 _ _ _ _ _ _ _ s (iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 _ _ _ _ _ _ _ R2
        (iruns_seq xs q N3 _ _ _ _ _ _ _ R3 (iruns_seq xs q 1 NR _ _ _ _ _ _ s4 RR)))), pR, PR, LR, tR, dR, ?_⟩
    · have a : 1 + (N1 + (N2 + (N3 + (1 + NR)))) <= 1 + ((6 * B + 3) + (3 + ((6 * B + 3) + (1 + (r.length + 1) * (12 * B + 30))))) :=
        Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl1) 3))
          (Nat.add_le_add h2 (Nat.add_le_add (Nat.le_trans h3 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl2) 3))
            (Nat.add_le_add_left hR 1)))) 1
      refine Nat.le_trans a (Nat.le_trans ?_ (e_rec r.length (12 * B + 30)))
      have e : 1 + ((6 * B + 3) + (3 + ((6 * B + 3) + (1 + (r.length + 1) * (12 * B + 30))))) + 19 =
        (12 * B + 30) + (r.length + 1) * (12 * B + 30) := by lib_nat
      rw [<- e]
      exact Nat.le_add_right _ _
    · intro i a b' c _
      rw [kR i a b' c c, k3 i a b']
      show upd y1 d _ i = x i
      rw [upd_other y1 d i _ c]
      exact k1 i a b'

end

end Found.Pnp2114

#print axioms Found.Pnp2114.le_mulC
#print axioms Found.Pnp2114.e_rec
#print axioms Found.Pnp2114.pos_tail
#print axioms Found.Pnp2114.inc_d
#print axioms Found.Pnp2114.decb_run
