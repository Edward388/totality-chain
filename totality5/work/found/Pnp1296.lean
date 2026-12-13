/-
  T330 piece 1296. found/Pnp1296 -- the shadow flag of a window read (route (a)-2, step (viii), part
  (b3-2), PNP_MAP note 91 progress 39: a window read can look at flagW m s = hd (dp m (tk (m+1) s))
  of the shadow register s. The gadget FlagAt q o c s t f e runs pass one of Pnp1295 (m bits of s onto
  t, counter c), pops s once and pushes the bit back, pushes the flag on f, and moves t back onto s
  (R1At). flag_run: from l in s, m ones in c, lf in f and t empty it ends at e with s = l,
  f = flagW m l :: lf, t empty, within 4 m + 4 |tk m l| + 7 steps, keeping every register but c, s,
  t, f; hd_dp_tk shows hd (dp m l) = flagW m l).

  R1At, FlagAt; hd_dp_tk, e2, r1_run, e_fl, flag_run.
    * FlagAt; hd_dp_tk, flag_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1295
import found.Pnp1235

namespace Found.Pnp1296

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA rA_rA len_rA)
open Found.Pnp1234 (tk dp tk_dp)
open Found.Pnp1235 (hd)

/-- The cell at depth m of the top m + 1 cells (the flag of a shadow register). -/
def flagW (m : Nat) (s : List Bool) : Bool := hd (dp m (tk (m + 1) s))
open Found.Pnp1295 (P1At tk_run1)

theorem hd_dp_tk : forall (m : Nat) (l : List Bool), hd (dp m l) = flagW m l
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | m + 1, _ :: l => hd_dp_tk m l

/-- Moving t back onto a, one target. -/
structure R1At (q : List IIns) (o a t e : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop t e (o + 1) (o + 3)))
  i1 : inthI q (o + 1) = some (.base (.push a false))
  i2 : inthI q (o + 2) = some (.base (.jmp o))
  i3 : inthI q (o + 3) = some (.base (.push a true))
  i4 : inthI q (o + 4) = some (.base (.jmp o))

structure FlagAt (q : List IIns) (o c s t f e : Nat) : Prop where
  p1 : P1At q o c s t
  i6 : inthI q (o + 6) = some (.base (.pop s (o + 7) (o + 8) (o + 11)))
  i7 : inthI q (o + 7) = some (.base (.jmp (o + 9)))
  i8 : inthI q (o + 8) = some (.base (.push s false))
  i9 : inthI q (o + 9) = some (.base (.push f false))
  i10 : inthI q (o + 10) = some (.base (.jmp (o + 14)))
  i11 : inthI q (o + 11) = some (.base (.push s true))
  i12 : inthI q (o + 12) = some (.base (.push f true))
  i13 : inthI q (o + 13) = some (.base (.jmp (o + 14)))
  r1 : R1At q (o + 14) s t e

theorem e2 (n N : Nat) (h : N <= 3 * n + 1) : 1 + (1 + (1 + N)) <= 3 * (n + 1) + 1 := by
  have e : 3 * (n + 1) + 1 = 1 + (1 + (1 + (3 * n + 1))) := by lib_nat
  rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left h 1) 1) 1

theorem r1_run (xs : List (List Bool)) (q : List IIns) (o a t e : Nat) (he : R1At q o a t e)
    (hat : Nat.beq a t = false) (hta : Nat.beq t a = false) :
    forall (lt la : List Bool) (x : Nat -> List Bool), x t = lt -> x a = la ->
      Exists fun N => Exists fun y => N <= 3 * lt.length + 1 /\ IRuns xs q N o x e y /\
        y t = [] /\ y a = rA lt la /\ forall i, Nat.beq i a = false -> Nat.beq i t = false -> y i = x i
  | [], la, x, ht, ha => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q o t e (o + 1) (o + 3) he.i0 x ht, ht, ha, fun _ _ _ => rfl⟩
  | c :: lt, la, x, ht, ha => by
    have s1 := irun1_pop_cons xs q o t e (o + 1) (o + 3) he.i0 x c lt ht
    let x1 := upd x t lt
    have a1 : x1 a = la := by show upd x t lt a = la; rw [upd_other x t a lt hat]; exact ha
    let x2 := upd x1 a (c :: la)
    have t2 : x2 t = lt := by show upd x1 a _ t = lt; rw [upd_other x1 a t _ hta]; exact upd_same x t lt
    have a2 : x2 a = c :: la := upd_same x1 a _
    have k2 : forall i, Nat.beq i a = false -> Nat.beq i t = false -> x2 i = x i := fun i h1 h2 => by
      show upd x1 a _ i = x i; rw [upd_other x1 a i _ h1]; exact upd_other x t i lt h2
    have mid : IRuns xs q (1 + (1 + 1)) o x o x2 := by
      cases c with
      | false =>
        have s2 := irun1_push xs q (o + 1) a false he.i1 x1
        rw [a1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 2) o he.i2 x2))
      | true =>
        have s2 := irun1_push xs q (o + 3) a true he.i3 x1
        rw [a1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 4) o he.i4 x2))
    obtain ⟨N, y, hN, R, yt, ya, yk⟩ := r1_run xs q o a t e he hat hta lt (c :: la) x2 t2 a2
    refine ⟨1 + (1 + (1 + N)), y, e2 _ N hN, ?_, yt, ya, fun i h1 h2 => by rw [yk i h1 h2]; exact k2 i h1 h2⟩
    have q1 := iruns_seq xs q _ N _ _ _ _ _ _ mid R
    have e : 1 + (1 + 1) + N = 1 + (1 + (1 + N)) := by lib_nat
    rw [e] at q1; exact q1

theorem e_fl (m n N1 N3 : Nat) (h1 : N1 <= 4 * m + 2) (h3 : N3 <= 3 * (n + 0) + 1) :
    N1 + (4 + N3) <= 4 * m + 4 * n + 7 := by
  have e : 4 * m + 4 * n + 7 = (4 * m + 2) + (4 + (3 * (n + 0) + 1)) + n := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add h1 (Nat.add_le_add_left h3 4)) (Nat.le_add_right _ n)

theorem flag_run (xs : List (List Bool)) (q : List IIns) (o c s t f e : Nat) (he : FlagAt q o c s t f e)
    (hsc : Nat.beq s c = false) (htc : Nat.beq t c = false) (hts : Nat.beq t s = false) (hct : Nat.beq c t = false)
    (hst : Nat.beq s t = false) (hfs : Nat.beq f s = false) (hft : Nat.beq f t = false) (hsf : Nat.beq s f = false)
    (htf : Nat.beq t f = false) (hfc : Nat.beq f c = false)
    (m : Nat) (l lf : List Bool) (x : Nat -> List Bool) (hc : x c = onesL m) (hs : x s = l) (hf : x f = lf) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 4 * m + 4 * (tk m l).length + 7 /\ IRuns xs q N o x e y /\
      y s = l /\ y f = flagW m l :: lf /\ y t = [] /\ (y c).length <= m /\
      forall r, Nat.beq r c = false -> Nat.beq r s = false -> Nat.beq r t = false -> Nat.beq r f = false -> y r = x r := by
  obtain ⟨N1, y1, h1, R1, s1, t1, c1, k1⟩ := tk_run1 xs q o c s t he.p1 hsc htc hts hct hst m l [] x hc hs ht
  have f1 : y1 f = lf := by rw [k1 f hfc hfs hft]; exact hf
  -- the pop of s, the push back and the flag: four steps to o + 14
  have mid : Exists fun y2 => IRuns xs q 4 (o + 6) y1 (o + 14) y2 /\ y2 s = dp m l /\ y2 f = hd (dp m l) :: lf /\
      forall r, Nat.beq r s = false -> Nat.beq r f = false -> y2 r = y1 r := by
    cases hdl : dp m l with
    | nil =>
      have a1 := irun1_pop_nil xs q (o + 6) s (o + 7) (o + 8) (o + 11) he.i6 y1 (by rw [s1, hdl])
      have a2 := irun1_jmp xs q (o + 7) (o + 9) he.i7 y1
      have a3 := irun1_push xs q (o + 9) f false he.i9 y1
      have a4 := irun1_jmp xs q (o + 10) (o + 14) he.i10 (upd y1 f (false :: y1 f))
      refine ⟨upd y1 f (false :: y1 f), iruns_seq xs q 1 _ _ _ _ _ _ _ a1 (iruns_seq xs q 1 _ _ _ _ _ _ _ a2
        (iruns_seq xs q 1 1 _ _ _ _ _ _ a3 a4)), ?_, ?_, fun r _ h => upd_other y1 f r _ h⟩
      · rw [upd_other y1 f s _ hsf, s1, hdl]
      · rw [upd_same, f1]; rfl
    | cons b l' =>
      have a1 := irun1_pop_cons xs q (o + 6) s (o + 7) (o + 8) (o + 11) he.i6 y1 b l' (by rw [s1, hdl])
      let z1 := upd y1 s l'
      have zf : z1 f = lf := by show upd y1 s l' f = lf; rw [upd_other y1 s f l' hfs]; exact f1
      let z2 := upd z1 s (b :: l')
      have z2f : z2 f = lf := by show upd z1 s _ f = lf; rw [upd_other z1 s f _ hfs]; exact zf
      let z3 := upd z2 f (b :: lf)
      have z3s : z3 s = b :: l' := by show upd z2 f _ s = _; rw [upd_other z2 f s _ hsf]; exact upd_same z1 s _
      have z3f : z3 f = b :: lf := upd_same z2 f _
      have z3k : forall r, Nat.beq r s = false -> Nat.beq r f = false -> z3 r = y1 r := fun r h1 h2 => by
        show upd z2 f _ r = _; rw [upd_other z2 f r _ h2]
        show upd z1 s _ r = _; rw [upd_other z1 s r _ h1]; exact upd_other y1 s r l' h1
      refine ⟨z3, ?_, z3s, z3f, z3k⟩
      cases b with
      | false =>
        have a2 := irun1_push xs q (o + 8) s false he.i8 z1
        have a3 := irun1_push xs q (o + 9) f false he.i9 z2
        have a4 := irun1_jmp xs q (o + 10) (o + 14) he.i10 z3
        have e1 : z1 s = l' := upd_same y1 s l'
        rw [e1] at a2
        rw [z2f] at a3
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ a1 (iruns_seq xs q 1 _ _ _ _ _ _ _ a2 (iruns_seq xs q 1 1 _ _ _ _ _ _ a3 a4))
      | true =>
        have a2 := irun1_push xs q (o + 11) s true he.i11 z1
        have a3 := irun1_push xs q (o + 12) f true he.i12 z2
        have a4 := irun1_jmp xs q (o + 13) (o + 14) he.i13 z3
        have e1 : z1 s = l' := upd_same y1 s l'
        rw [e1] at a2
        rw [z2f] at a3
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ a1 (iruns_seq xs q 1 _ _ _ _ _ _ _ a2 (iruns_seq xs q 1 1 _ _ _ _ _ _ a3 a4))
  obtain ⟨y2, R2, s2, f2, k2⟩ := mid
  have t2 : y2 t = rA (tk m l) [] := by rw [k2 t hts htf]; exact t1
  obtain ⟨N3, y, h3, R3, yt, ys, yk⟩ := r1_run xs q (o + 14) s t e he.r1 hst hts (rA (tk m l) []) (dp m l) y2 t2 s2
  rw [len_rA] at h3
  refine ⟨N1 + (4 + N3), y, e_fl m _ N1 N3 h1 h3, iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q 4 N3 _ _ _ _ _ _ R2 R3),
    ?_, ?_, yt, by rw [yk c (hcd' c s hsc) (hcd' c t htc), k2 c (hcd' c s hsc) (hcd' c f hfc)]; exact c1, ?_⟩
  · rw [ys, rA_rA]; exact tk_dp m l
  · rw [yk f hfs hft, f2, hd_dp_tk]
  · intro r a b c' d'
    rw [yk r b c', k2 r b d', k1 r a b c']

end Found.Pnp1296

#print axioms Found.Pnp1296.hd_dp_tk
#print axioms Found.Pnp1296.e2
#print axioms Found.Pnp1296.r1_run
#print axioms Found.Pnp1296.e_fl
#print axioms Found.Pnp1296.flag_run
