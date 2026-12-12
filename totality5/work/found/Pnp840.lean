/-
  T330 piece 840. found/Pnp840 -- testing two unary registers for equality (route (a)-2,
  route R1: the local check compares the pc of the next record with the expected one as unary
  counts).

  EqAt: the lockstep loop of Pnp832 at o (c against W; W empty first goes to no) and at o + 5 a
  pop of W (empty goes to yes, a bit goes to no). From c = d ones and W = d' ones the run reaches
  yes when d' = d (eq_yes) and no when d' > d (eq_gt) or d' < d (eq_lt), every time within
  5 d + 3 steps and keeping the registers outside c, W, s1, s2. lk_short is the lockstep loop when
  W runs out first.
    * EqAt, Keeps; lk_short, eq_yes, eq_gt, eq_lt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp832

namespace Found.Pnp840

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp832 (LkAt lk_run)

structure EqAt (q : List IIns) (o c W s1 s2 yes no : Nat) : Prop where
  lk : LkAt q o c W s1 s2 (o + 5) no
  p5 : inthI q (o + 5) = some (.base (.pop W yes no no))

/-- Registers outside the four named ones are kept. -/
def Keeps (x y : Nat -> List Bool) (c W s1 s2 : Nat) : Prop :=
  forall r, Nat.beq r c = false -> Nat.beq r W = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r

theorem lk_short (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 e f : Nat) (h : LkAt q o c W s1 s2 e f)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false) (m : Nat) :
    forall (d : Nat) (x : Nat -> List Bool), x c = trs (d + m + 1) -> x W = trs d ->
      Exists fun y => IRuns xs q (5 * d + 3) o x f y /\ Keeps x y c W s1 s2
  | 0, x, hc, hW => by
    have hc' : x c = true :: trs (0 + m) := by rw [hc]; rfl
    have r0 := irun1_pop_cons xs q o c e (o + 1) (o + 1) h.p0 x true (trs (0 + m)) hc'
    let x1 := upd x c (trs (0 + m))
    have r1 := irun1_push xs q (o + 1) s1 true h.p1 x1
    let x2 := upd x1 s1 (true :: x1 s1)
    have x2W : x2 W = [] := by
      show upd x1 s1 (true :: x1 s1) W = []
      rw [upd_other x1 s1 W _ hW1]
      show upd x c (trs (0 + m)) W = []
      rw [upd_other x c W _ (beq_symm c W hcW)]
      exact hW
    have r2 := irun1_pop_nil xs q (o + 2) W f (o + 3) (o + 3) h.p2 x2 x2W
    refine ⟨x2, iruns_seq xs q 2 1 o (o + 2) f x x2 x2 (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 r0 r1) r2, ?_⟩
    intro r rc _ r1' _
    show upd x1 s1 (true :: x1 s1) r = x r
    rw [upd_other x1 s1 r _ r1']
    exact upd_other x c r _ rc
  | d + 1, x, hc, hW => by
    have hc' : x c = true :: trs (d + m + 1) := by
      rw [hc, Nat.add_right_comm d 1 m]
      rfl
    have r0 := irun1_pop_cons xs q o c e (o + 1) (o + 1) h.p0 x true (trs (d + m + 1)) hc'
    let x1 := upd x c (trs (d + m + 1))
    have r1 := irun1_push xs q (o + 1) s1 true h.p1 x1
    let x2 := upd x1 s1 (true :: x1 s1)
    have x2W : x2 W = true :: trs d := by
      show upd x1 s1 (true :: x1 s1) W = _
      rw [upd_other x1 s1 W _ hW1]
      show upd x c (trs (d + m + 1)) W = _
      rw [upd_other x c W _ (beq_symm c W hcW), hW]
      rfl
    have r2 := irun1_pop_cons xs q (o + 2) W f (o + 3) (o + 3) h.p2 x2 true (trs d) x2W
    let x3 := upd x2 W (trs d)
    have r3 := irun1_push xs q (o + 3) s2 true h.p3 x3
    let x4 := upd x3 s2 (true :: x3 s2)
    have r4 := irun1_jmp xs q (o + 3 + 1) o h.p4 x4
    have x4c : x4 c = trs (d + m + 1) := by
      show upd x3 s2 (true :: x3 s2) c = _
      rw [upd_other x3 s2 c _ hc2]
      show upd x2 W (trs d) c = _
      rw [upd_other x2 W c _ hcW]
      show upd x1 s1 (true :: x1 s1) c = _
      rw [upd_other x1 s1 c _ hc1]
      exact upd_same x c _
    have x4W : x4 W = trs d := by
      show upd x3 s2 (true :: x3 s2) W = _
      rw [upd_other x3 s2 W _ hW2]
      exact upd_same x2 W _
    obtain ⟨y, R, yk⟩ := lk_short xs q o c W s1 s2 e f h hcW hc1 hc2 hW1 hW2 h12 m d x4 x4c x4W
    have e5 : 5 * (d + 1) + 3 = 1 + 1 + 1 + 1 + 1 + (5 * d + 3) := by
      rw [Nat.mul_succ, Nat.add_comm (5 * d) 5, Nat.add_assoc]
    refine ⟨y, ?_, ?_⟩
    · rw [e5]
      exact iruns_seq xs q _ _ o o f x x4 y
        (iruns_seq xs q _ _ o (o + 3 + 1) o x x4 x4
          (iruns_seq xs q _ _ o (o + 3) (o + 3 + 1) x x3 x4
            (iruns_seq xs q _ _ o (o + 2) (o + 3) x x2 x3
              (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 r0 r1) r2) r3) r4) R
    · intro r rc rW r1' r2'
      rw [yk r rc rW r1' r2']
      show upd x3 s2 (true :: x3 s2) r = x r
      rw [upd_other x3 s2 r _ r2']
      show upd x2 W (trs d) r = x r
      rw [upd_other x2 W r _ rW]
      show upd x1 s1 (true :: x1 s1) r = x r
      rw [upd_other x1 s1 r _ r1']
      exact upd_other x c r _ rc

theorem eq_yes (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no : Nat) (h : EqAt q o c W s1 s2 yes no)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (d : Nat) (x : Nat -> List Bool) (hc : x c = trs d) (hW : x W = trs d) :
    Exists fun y => IRuns xs q (5 * d + 2) o x yes y /\ Keeps x y c W s1 s2 := by
  obtain ⟨y, R, _, yW, _, _, yk⟩ := lk_run xs q o c W s1 s2 (o + 5) no h.lk hcW hc1 hc2 hW1 hW2 h12 0 d x hc hW
  exact ⟨y, iruns_seq xs q _ 1 o (o + 5) yes x y y R (irun1_pop_nil xs q (o + 5) W yes no no h.p5 y yW), yk⟩

theorem eq_gt (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no : Nat) (h : EqAt q o c W s1 s2 yes no)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (d m : Nat) (x : Nat -> List Bool) (hc : x c = trs d) (hW : x W = trs (d + (m + 1))) :
    Exists fun y => IRuns xs q (5 * d + 2) o x no y /\ Keeps x y c W s1 s2 := by
  obtain ⟨y, R, _, yW, _, _, yk⟩ := lk_run xs q o c W s1 s2 (o + 5) no h.lk hcW hc1 hc2 hW1 hW2 h12 (m + 1) d x hc hW
  have r := irun1_pop_cons xs q (o + 5) W yes no no h.p5 y true (trs m) yW
  refine ⟨upd y W (trs m), iruns_seq xs q _ 1 o (o + 5) no x y _ R r, ?_⟩
  intro r' rc rW r1 r2
  rw [upd_other y W r' _ rW]
  exact yk r' rc rW r1 r2

theorem eq_lt (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no : Nat) (h : EqAt q o c W s1 s2 yes no)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (d m : Nat) (x : Nat -> List Bool) (hc : x c = trs (d + m + 1)) (hW : x W = trs d) :
    Exists fun y => IRuns xs q (5 * d + 3) o x no y /\ Keeps x y c W s1 s2 :=
  lk_short xs q o c W s1 s2 (o + 5) no h.lk hcW hc1 hc2 hW1 hW2 h12 m d x hc hW

end Found.Pnp840

#print axioms Found.Pnp840.lk_short
#print axioms Found.Pnp840.eq_yes
#print axioms Found.Pnp840.eq_gt
#print axioms Found.Pnp840.eq_lt
