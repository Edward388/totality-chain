/-
  T330 piece 1294. found/Pnp1294 -- copying a bit list (route (a)-2, step (viii), part (b2): the
  checker keeps a field it has read (a block number, a pointer) and also consumes a copy of it, for
  example in a comparison by CmpAt, which empties both registers. The gadget CopyAt q o a b t e is
  twelve instructions: pass one moves a onto t reversed (mv1_run), pass two pops t and pushes each bit
  on both a and b (mv2_run). copy_run: from la in a, lb in b and t empty it ends at e with a = la,
  b = la ++ lb, t empty, within 7 |la| + 2 steps, keeping the other registers).

  rA, CopyAt; rA_rA, len_rA, app_nil2, e3, e4, mv1_run, mv2_run, e_all, copy_run.
    * CopyAt; copy_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1293

namespace Found.Pnp1294

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')

/-- Reverse-append. -/
def rA : List Bool -> List Bool -> List Bool
  | [], m => m
  | c :: l, m => rA l (c :: m)

theorem rA_rA : forall (l m n : List Bool), rA (rA l m) n = rA m (l ++ n)
  | [], _, _ => rfl
  | c :: l, m, n => rA_rA l (c :: m) n

theorem len_rA : forall (l m : List Bool), (rA l m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show (rA l _).length = _
    rw [len_rA l]
    show l.length + (m.length + 1) = l.length + 1 + m.length
    rw [Nat.add_comm m.length 1, Nat.add_assoc]

theorem app_nil2 : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | c :: l => congrArg (List.cons c) (app_nil2 l)

structure CopyAt (q : List IIns) (o a b t e : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop a (o + 5) (o + 1) (o + 3)))
  i1 : inthI q (o + 1) = some (.base (.push t false))
  i2 : inthI q (o + 2) = some (.base (.jmp o))
  i3 : inthI q (o + 3) = some (.base (.push t true))
  i4 : inthI q (o + 4) = some (.base (.jmp o))
  i5 : inthI q (o + 5) = some (.base (.pop t e (o + 6) (o + 9)))
  i6 : inthI q (o + 6) = some (.base (.push a false))
  i7 : inthI q (o + 7) = some (.base (.push b false))
  i8 : inthI q (o + 8) = some (.base (.jmp (o + 5)))
  i9 : inthI q (o + 9) = some (.base (.push a true))
  i10 : inthI q (o + 10) = some (.base (.push b true))
  i11 : inthI q (o + 11) = some (.base (.jmp (o + 5)))

theorem e3 (n N : Nat) (h : N <= 3 * n + 1) : 1 + (1 + (1 + N)) <= 3 * (n + 1) + 1 := by
  have e : 3 * (n + 1) + 1 = 1 + (1 + (1 + (3 * n + 1))) := by lib_nat
  rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left h 1) 1) 1

theorem e4 (n N : Nat) (h : N <= 4 * n + 1) : 1 + (1 + (1 + (1 + N))) <= 4 * (n + 1) + 1 := by
  have e : 4 * (n + 1) + 1 = 1 + (1 + (1 + (1 + (4 * n + 1)))) := by lib_nat
  rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left h 1) 1) 1) 1

/-- Pass one: a moved onto t reversed. -/
theorem mv1_run (xs : List (List Bool)) (q : List IIns) (o a b t e : Nat) (he : CopyAt q o a b t e)
    (hta : Nat.beq t a = false) :
    forall (la lt : List Bool) (x : Nat -> List Bool), x a = la -> x t = lt ->
      Exists fun N => Exists fun y => N <= 3 * la.length + 1 /\ IRuns xs q N o x (o + 5) y /\
        y a = [] /\ y t = rA la lt /\ forall i, Nat.beq i a = false -> Nat.beq i t = false -> y i = x i
  | [], lt, x, ha, ht => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q o a (o + 5) (o + 1) (o + 3) he.i0 x ha, ha, ht,
      fun _ _ _ => rfl⟩
  | c :: la, lt, x, ha, ht => by
    have s1 := irun1_pop_cons xs q o a (o + 5) (o + 1) (o + 3) he.i0 x c la ha
    let x1 := upd x a la
    have t1 : x1 t = lt := by show upd x a la t = lt; rw [upd_other x a t la hta]; exact ht
    let x2 := upd x1 t (c :: lt)
    have a2 : x2 a = la := by show upd x1 t _ a = la; rw [upd_other x1 t a _ (hcd' a t hta)]; exact upd_same x a la
    have t2 : x2 t = c :: lt := upd_same x1 t _
    have k2 : forall i, Nat.beq i a = false -> Nat.beq i t = false -> x2 i = x i := fun i h1 h2 => by
      show upd x1 t _ i = x i; rw [upd_other x1 t i _ h2]; exact upd_other x a i la h1
    have mid : IRuns xs q (1 + (1 + 1)) o x o x2 := by
      cases c with
      | false =>
        have s2 := irun1_push xs q (o + 1) t false he.i1 x1
        rw [t1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 2) o he.i2 x2))
      | true =>
        have s2 := irun1_push xs q (o + 3) t true he.i3 x1
        rw [t1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 4) o he.i4 x2))
    obtain ⟨N, y, hN, R, ya, yt, yk⟩ := mv1_run xs q o a b t e he hta la (c :: lt) x2 a2 t2
    exact ⟨1 + (1 + (1 + N)), y, e3 _ N hN, by rw [<- Nat.add_assoc 1 1 (1 + N), <- Nat.add_assoc]; exact iruns_seq xs q _ N _ _ _ _ _ _ mid R,
      ya, yt, fun i h1 h2 => by rw [yk i h1 h2]; exact k2 i h1 h2⟩

/-- Pass two: t popped, each bit pushed on a and on b. -/
theorem mv2_run (xs : List (List Bool)) (q : List IIns) (o a b t e : Nat) (he : CopyAt q o a b t e)
    (hat : Nat.beq a t = false) (hbt : Nat.beq b t = false) (hab : Nat.beq a b = false) (hba : Nat.beq b a = false) :
    forall (lt la lb : List Bool) (x : Nat -> List Bool), x t = lt -> x a = la -> x b = lb ->
      Exists fun N => Exists fun y => N <= 4 * lt.length + 1 /\ IRuns xs q N (o + 5) x e y /\
        y t = [] /\ y a = rA lt la /\ y b = rA lt lb /\
        forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i t = false -> y i = x i
  | [], la, lb, x, ht, ha, hb => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q (o + 5) t e (o + 6) (o + 9) he.i5 x ht, ht, ha, hb,
      fun _ _ _ _ => rfl⟩
  | c :: lt, la, lb, x, ht, ha, hb => by
    have s1 := irun1_pop_cons xs q (o + 5) t e (o + 6) (o + 9) he.i5 x c lt ht
    let x1 := upd x t lt
    have a1 : x1 a = la := by show upd x t lt a = la; rw [upd_other x t a lt hat]; exact ha
    have b1 : x1 b = lb := by show upd x t lt b = lb; rw [upd_other x t b lt hbt]; exact hb
    let x2 := upd x1 a (c :: la)
    let x3 := upd x2 b (c :: lb)
    have b2 : x2 b = lb := by show upd x1 a _ b = lb; rw [upd_other x1 a b _ hba]; exact b1
    have t3 : x3 t = lt := by
      show upd x2 b _ t = lt; rw [upd_other x2 b t _ (hcd' t b hbt)]
      show upd x1 a _ t = lt; rw [upd_other x1 a t _ (hcd' t a hat)]; exact upd_same x t lt
    have a3 : x3 a = c :: la := by show upd x2 b _ a = _; rw [upd_other x2 b a _ hab]; exact upd_same x1 a _
    have b3 : x3 b = c :: lb := upd_same x2 b _
    have k3 : forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i t = false -> x3 i = x i :=
      fun i h1 h2 h3 => by
        show upd x2 b _ i = x i; rw [upd_other x2 b i _ h2]
        show upd x1 a _ i = x i; rw [upd_other x1 a i _ h1]; exact upd_other x t i lt h3
    have mid : IRuns xs q (1 + (1 + (1 + 1))) (o + 5) x (o + 5) x3 := by
      cases c with
      | false =>
        have s2 := irun1_push xs q (o + 6) a false he.i6 x1
        rw [a1] at s2
        have s3 := irun1_push xs q (o + 7) b false he.i7 x2
        rw [b2] at s3
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
          (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 (irun1_jmp xs q (o + 8) (o + 5) he.i8 x3)))
      | true =>
        have s2 := irun1_push xs q (o + 9) a true he.i9 x1
        rw [a1] at s2
        have s3 := irun1_push xs q (o + 10) b true he.i10 x2
        rw [b2] at s3
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
          (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 (irun1_jmp xs q (o + 11) (o + 5) he.i11 x3)))
    obtain ⟨N, y, hN, R, yt, ya, yb, yk⟩ := mv2_run xs q o a b t e he hat hbt hab hba lt (c :: la) (c :: lb) x3 t3 a3 b3
    refine ⟨1 + (1 + (1 + (1 + N))), y, e4 _ N hN, ?_, yt, ya, yb, fun i h1 h2 h3 => by rw [yk i h1 h2 h3]; exact k3 i h1 h2 h3⟩
    have q1 := iruns_seq xs q _ N _ _ _ _ _ _ mid R
    have e : 1 + (1 + (1 + 1)) + N = 1 + (1 + (1 + (1 + N))) := by lib_nat
    rw [e] at q1; exact q1

theorem e_all (n N1 N2 : Nat) (h1 : N1 <= 3 * n + 1) (h2 : N2 <= 4 * (n + 0) + 1) : N1 + N2 <= 7 * n + 2 := by
  have e : 7 * n + 2 = (3 * n + 1) + (4 * (n + 0) + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add h1 h2

/-- The whole copy: a kept, b gets la in front. -/
theorem copy_run (xs : List (List Bool)) (q : List IIns) (o a b t e : Nat) (he : CopyAt q o a b t e)
    (hat : Nat.beq a t = false) (hbt : Nat.beq b t = false) (hab : Nat.beq a b = false) (hba : Nat.beq b a = false)
    (hta : Nat.beq t a = false)
    (la lb : List Bool) (x : Nat -> List Bool) (ha : x a = la) (hb : x b = lb) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 7 * la.length + 2 /\ IRuns xs q N o x e y /\
      y a = la /\ y b = la ++ lb /\ y t = [] /\
      forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i t = false -> y i = x i := by
  obtain ⟨N1, y1, h1, R1, a1, t1, k1⟩ := mv1_run xs q o a b t e he hta la [] x ha ht
  have b1 : y1 b = lb := by rw [k1 b hba hbt]; exact hb
  obtain ⟨N2, y, h2, R2, yt, ya, yb, yk⟩ := mv2_run xs q o a b t e he hat hbt hab hba (rA la []) [] lb y1 t1 a1 b1
  rw [len_rA] at h2
  refine ⟨N1 + N2, y, e_all _ N1 N2 h1 h2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, ?_, ?_, yt, ?_⟩
  · rw [ya, rA_rA]; exact app_nil2 la
  · rw [yb, rA_rA]; rfl
  · intro i h1' h2' h3'
    rw [yk i h1' h2' h3', k1 i h1' h3']

end Found.Pnp1294

#print axioms Found.Pnp1294.app_nil2
#print axioms Found.Pnp1294.rA_rA
#print axioms Found.Pnp1294.len_rA
#print axioms Found.Pnp1294.e3
#print axioms Found.Pnp1294.e4
#print axioms Found.Pnp1294.mv1_run
#print axioms Found.Pnp1294.mv2_run
#print axioms Found.Pnp1294.e_all
#print axioms Found.Pnp1294.copy_run
