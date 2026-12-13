/-
  T330 piece 1289. found/Pnp1289 -- reading a field of a string at a binary position (route (a)-2,
  step (viii), part (b2), PNP_MAP note 91 progress 37: the gadget RdAt q o k p d c t sits at o in an
  indexed program. With w ones in the counter c, position register p holding l (binV l = pos), t
  empty, it reads the w bits of string k at pos, pos + 1, ..., pushing each on d (a missing bit
  reads as false; rb), leaves p at pos + w and ends at o + 13 within w (6 B + 8) steps for any
  B >= |l| + w (rd_run); other registers are kept).

  RdAt, rb, rdL, Keep4; bsel3_rb, hcd', e_steps, e12, rd_tail, rd_one, e_cnt, e_len, e_pos, rd_run.
    * RdAt, rdL; rd_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp804
import found.Pnp1279
import lib.Semi

namespace Found.Pnp1289

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL lead incL binV_inc Keep)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp804 (lead_le len_incL)

structure RdAt (q : List IIns) (o k p d c t : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c (o + 13) (o + 1) (o + 1)))
  i1 : inthI q (o + 1) = some (.rdx k p (o + 2) (o + 2) (o + 4))
  i2 : inthI q (o + 2) = some (.base (.push d false))
  i3 : inthI q (o + 3) = some (.base (.jmp (o + 5)))
  i4 : inthI q (o + 4) = some (.base (.push d true))
  inc : IIncAt q (o + 5) p t
  i12 : inthI q (o + 12) = some (.base (.jmp o))

/-- The bit read at a position: a missing bit reads as false. -/
def rb (xs : List (List Bool)) (k pos : Nat) : Bool :=
  match strAt xs k pos with
  | none => false
  | some false => false
  | some true => true

/-- The bits at pos, ..., pos + w - 1 pushed on acc in order. -/
def rdL (xs : List (List Bool)) (k : Nat) : Nat -> Nat -> List Bool -> List Bool
  | _, 0, acc => acc
  | pos, w + 1, acc => rdL xs k (pos + 1) w (rb xs k pos :: acc)

/-- Registers other than the four used are kept. -/
def Keep4 (a b c d : Nat) (x y : Nat -> List Bool) : Prop :=
  forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i c = false -> Nat.beq i d = false -> y i = x i

theorem bsel3_rb (xs : List (List Bool)) (k pos o : Nat) :
    (bsel3 (strAt xs k pos) (o + 2) (o + 2) (o + 4) = o + 2 /\ rb xs k pos = false) \/
    (bsel3 (strAt xs k pos) (o + 2) (o + 2) (o + 4) = o + 4 /\ rb xs k pos = true) := by
  show (bsel3 (strAt xs k pos) (o + 2) (o + 2) (o + 4) = o + 2 /\
      (match strAt xs k pos with | none => false | some false => false | some true => true) = false) \/
    (bsel3 (strAt xs k pos) (o + 2) (o + 2) (o + 4) = o + 4 /\
      (match strAt xs k pos with | none => false | some false => false | some true => true) = true)
  cases strAt xs k pos with
  | none => exact Or.inl (And.intro rfl rfl)
  | some v =>
    cases v with
    | false => exact Or.inl (And.intro rfl rfl)
    | true => exact Or.inr (And.intro rfl rfl)

theorem hcd' (c d : Nat) (h : Nat.beq d c = false) : Nat.beq c d = false := by
  cases e : Nat.beq c d with
  | false => rfl
  | true => rw [Found.Pnp1279.eq_of_beq c d e, Found.Pnp1279.beq_self] at h; exact h

theorem e_steps (L : Nat) : 1 + (3 + (6 * L + 4)) = 6 * L + 8 := by lib_nat

theorem e12 (o : Nat) : o + 5 + 7 = o + 12 := rfl

/-- The tail of a pass: INC on p and the jump back. -/
theorem rd_tail (xs : List (List Bool)) (q : List IIns) (o k p d c t : Nat) (he : RdAt q o k p d c t)
    (hpt : Nat.beq p t = false) (x2 : Nat -> List Bool) (l : List Bool) (hp : x2 p = l) (ht : x2 t = []) :
    Exists fun N => Exists fun y => N <= 6 * lead l + 4 /\ IRuns xs q N (o + 5) x2 o y /\
      y p = incL l /\ y t = [] /\ Keep p t x2 y := by
  obtain ⟨N1, y1, h1, R1, a1, b1, k1⟩ := iinc_run xs q (o + 5) p t he.inc hpt l x2 hp ht
  rw [e12] at R1
  have R2 := irun1_jmp xs q (o + 12) o he.i12 y1
  exact ⟨N1 + 1, y1, Nat.succ_le_succ h1, iruns_seq xs q N1 1 _ _ _ _ _ _ R1 R2, a1, b1, k1⟩

/-- One pass of the loop: one bit read, the position moved by one. -/
theorem rd_one (xs : List (List Bool)) (q : List IIns) (o k p d c t : Nat) (he : RdAt q o k p d c t)
    (hpt : Nat.beq p t = false) (hdp : Nat.beq d p = false) (hdt : Nat.beq d t = false)
    (hdc : Nat.beq d c = false) (hpc : Nat.beq p c = false) (htc : Nat.beq t c = false) (htd : Nat.beq t d = false)
    (hpd : Nat.beq p d = false) (hcp : Nat.beq c p = false) (hct : Nat.beq c t = false)
    (x : Nat -> List Bool) (cs l acc : List Bool) (hc : x c = true :: cs) (hp : x p = l) (ht : x t = []) (hd : x d = acc) :
    Exists fun N => Exists fun y => N <= 6 * lead l + 8 /\ IRuns xs q N o x o y /\
      y c = cs /\ y p = incL l /\ y t = [] /\ y d = rb xs k (binV l) :: acc /\ Keep4 c p t d x y := by
  have s1 := irun1_pop_cons xs q o c (o + 13) (o + 1) (o + 1) he.i0 x true cs hc
  let x1 := upd x c cs
  have h1p : x1 p = l := by show upd x c cs p = l; rw [upd_other x c p cs hpc]; exact hp
  have h1t : x1 t = [] := by show upd x c cs t = []; rw [upd_other x c t cs htc]; exact ht
  have h1d : x1 d = acc := by show upd x c cs d = acc; rw [upd_other x c d cs hdc]; exact hd
  have h1c : x1 c = cs := upd_same x c cs
  have s2 := irun1_rdx xs q (o + 1) k p (o + 2) (o + 2) (o + 4) he.i1 x1
  rw [h1p] at s2
  let v := rb xs k (binV l)
  let x2 := upd x1 d (v :: acc)
  have h2p : x2 p = l := by show upd x1 d _ p = l; rw [upd_other x1 d p _ hpd]; exact h1p
  have h2t : x2 t = [] := by show upd x1 d _ t = []; rw [upd_other x1 d t _ htd]; exact h1t
  -- the read and the push, in two cases, reach o + 5 with x2
  have mid : Exists fun N2 => N2 <= 3 /\ IRuns xs q N2 (o + 1) x1 (o + 5) x2 := by
    cases bsel3_rb xs k (binV l) o with
    | inl q0 =>
      rw [q0.1] at s2
      have a1 := irun1_push xs q (o + 2) d false he.i2 x1
      have a2 := irun1_jmp xs q (o + 3) (o + 5) he.i3 (upd x1 d (false :: x1 d))
      have ev : x2 = upd x1 d (false :: x1 d) := by show upd x1 d (rb xs k (binV l) :: acc) = _; rw [q0.2, h1d]
      rw [ev]
      exact ⟨3, Nat.le_refl 3, iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ a1 a2)⟩
    | inr q0 =>
      rw [q0.1] at s2
      have a1 := irun1_push xs q (o + 4) d true he.i4 x1
      have ev : x2 = upd x1 d (true :: x1 d) := by show upd x1 d (rb xs k (binV l) :: acc) = _; rw [q0.2, h1d]
      rw [ev]
      exact ⟨2, Nat.le_succ 2, iruns_seq xs q 1 1 _ _ _ _ _ _ s2 a1⟩
  obtain ⟨N2, hN2, R2⟩ := mid
  obtain ⟨N3, y, hN3, R3, yp, yt, yk⟩ := rd_tail xs q o k p d c t he hpt x2 l h2p h2t
  refine ⟨1 + (N2 + N3), y, ?_, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q N2 N3 _ _ _ _ _ _ R2 R3), ?_, yp, yt, ?_, ?_⟩
  · have k1 : 1 + (N2 + N3) <= 1 + (3 + (6 * lead l + 4)) := Nat.add_le_add_left (Nat.add_le_add hN2 hN3) 1
    refine Nat.le_trans k1 (Nat.le_of_eq ?_)
    exact e_steps (lead l)
  · rw [yk c hcp hct]
    show upd x1 d _ c = cs
    rw [upd_other x1 d c _ (hcd' c d hdc)]
    exact h1c
  · rw [yk d hdp hdt]
    exact upd_same x1 d _
  · intro i hic hip hit hid
    rw [yk i hip hit]
    show upd x1 d _ i = x i
    rw [upd_other x1 d i _ hid]
    show upd x c cs i = x i
    exact upd_other x c i cs hic

theorem e_cnt (w B L : Nat) (h : L <= 6 * B + 8) (N : Nat) (hN : N <= w * (6 * B + 8) + 1) :
    L + N <= (w + 1) * (6 * B + 8) + 1 := by
  have e : (w + 1) * (6 * B + 8) + 1 = (6 * B + 8) + (w * (6 * B + 8) + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add h hN

theorem e_len (n w : Nat) : n + 1 + w = n + (w + 1) := by lib_nat

theorem e_pos (v w : Nat) : v + 1 + w = v + (w + 1) := by lib_nat

/-- The loop: w bits read from pos on, p moved to pos + w. -/
theorem rd_run (xs : List (List Bool)) (q : List IIns) (o k p d c t : Nat) (he : RdAt q o k p d c t)
    (hpt : Nat.beq p t = false) (hdp : Nat.beq d p = false) (hdt : Nat.beq d t = false)
    (hdc : Nat.beq d c = false) (hpc : Nat.beq p c = false) (htc : Nat.beq t c = false) (htd : Nat.beq t d = false)
    (hpd : Nat.beq p d = false) (hcp : Nat.beq c p = false) (hct : Nat.beq c t = false) (B : Nat) :
    forall (w : Nat) (x : Nat -> List Bool) (l acc : List Bool), x c = onesL w -> x p = l -> x t = [] -> x d = acc ->
      l.length + w <= B ->
      Exists fun N => Exists fun y => N <= w * (6 * B + 8) + 1 /\ IRuns xs q N o x (o + 13) y /\
        y c = [] /\ binV (y p) = binV l + w /\ (y p).length <= l.length + w /\ y t = [] /\
        y d = rdL xs k (binV l) w acc /\ Keep4 c p t d x y
  | 0, x, l, acc, hc, hp, ht, hd, _ =>
    ⟨1, x, Nat.le_of_eq (by rw [Nat.zero_mul]), irun1_pop_nil xs q o c (o + 13) (o + 1) (o + 1) he.i0 x hc, hc,
      by rw [hp]; rfl, by rw [hp]; exact Nat.le_refl _, ht, hd, fun _ _ _ _ _ => rfl⟩
  | w + 1, x, l, acc, hc, hp, ht, hd, hB => by
    obtain ⟨N1, y1, h1, R1, c1, p1, t1, d1, k1⟩ :=
      rd_one xs q o k p d c t he hpt hdp hdt hdc hpc htc htd hpd hcp hct x (onesL w) l acc hc hp ht hd
    have hB' : (incL l).length + w <= B :=
      Nat.le_trans (Nat.add_le_add_right (len_incL l) w) (by rw [e_len]; exact hB)
    obtain ⟨N2, y, h2, R2, c2, p2, l2, t2, d2, k2⟩ :=
      rd_run xs q o k p d c t he hpt hdp hdt hdc hpc htc htd hpd hcp hct B w y1 (incL l) _ c1 p1 t1 d1 hB'
    refine ⟨N1 + N2, y, ?_, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, c2, ?_, ?_, t2, ?_, ?_⟩
    · have hl : 6 * lead l + 8 <= 6 * B + 8 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans (lead_le l)
          (Nat.le_trans (Nat.le_add_right _ _) hB))) 8
      exact e_cnt w B N1 (Nat.le_trans h1 hl) N2 h2
    · rw [p2, binV_inc, e_pos]
    · exact Nat.le_trans l2 (Nat.le_trans (Nat.add_le_add_right (len_incL l) w) (Nat.le_of_eq (e_len _ w)))
    · rw [d2, binV_inc]; rfl
    · intro i a b e f
      rw [k2 i a b e f, k1 i a b e f]

end Found.Pnp1289

#print axioms Found.Pnp1289.bsel3_rb
#print axioms Found.Pnp1289.hcd'
#print axioms Found.Pnp1289.e_steps
#print axioms Found.Pnp1289.e12
#print axioms Found.Pnp1289.rd_tail
#print axioms Found.Pnp1289.rd_one
#print axioms Found.Pnp1289.e_cnt
#print axioms Found.Pnp1289.e_len
#print axioms Found.Pnp1289.e_pos
#print axioms Found.Pnp1289.rd_run
