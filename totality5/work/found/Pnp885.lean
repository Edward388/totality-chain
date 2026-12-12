/-
  T330 piece 885. found/Pnp885 -- the loop of the streaming check over all records (route (a)-2,
  route R1: a counter register K holds the number of records still to check; each round pops it
  and runs one step, Pnp883).

  SRegs bundles the register conditions of Pnp883 and of K. LoopAt: a pop of K at o (empty goes to
  Done), the step at o + 1 (exit E2) and a jump back to o at E2. Valid lg P w T says that for every
  record s < T the instruction at its pc exists in P, its pc is below w, and the pc of record s + 1
  (when s + 1 < T) is the next pc of record s. If the log is valid, K holds r ones with s + r = T,
  the position is at record s and the expected pc is that of record s (when s < T), the loop
  reaches Done with the position at record T, the work registers empty, K empty and every other
  register kept (loop_run).
    * SRegs, LoopAt, Valid; lt_of_add, ar_shift, loop_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp883

namespace Found.Pnp885

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV inthI)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp795 (encLog)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp834 (Dist)
open Found.Pnp849 (Fresh)
open Found.Pnp852 (Regs)
open Found.Pnp877 (KRegs)
open Found.Pnp879 (Avoid)
open Found.Pnp883 (BodyOut StepAt step_run)

structure SRegs (c W s1 s2 s3 i t R Ex u a i2 c2 cnt tm K : Nat) (cs : Nat -> Nat) : Prop where
  D : Dist c W s1 s2 s3 i t
  hR : Avoid R [i, t, c, W, s1, s2, s3]
  hE : Avoid Ex [c, W, s1, s2, s3, i, t, R, u, a]
  hu : Avoid u [c, W, s1, s2, s3, i, t, R, a]
  ha : Avoid a [c, W, s1, s2, s3, i, t, R]
  RF : Regs i2 c2 t a cnt tm
  RK : KRegs i2 t cs R a Ex tm
  fc : Fresh cs c2 5
  fn : Fresh cs cnt 5
  hOc : Avoid R [c2, cnt]
  hEc : Avoid Ex [c2, cnt]
  bc : BodyOut i2 c2 t a cnt tm R Ex cs c
  bW : BodyOut i2 c2 t a cnt tm R Ex cs W
  b1 : BodyOut i2 c2 t a cnt tm R Ex cs s1
  b2 : BodyOut i2 c2 t a cnt tm R Ex cs s2
  b3 : BodyOut i2 c2 t a cnt tm R Ex cs s3
  bi : BodyOut i2 c2 t a cnt tm R Ex cs i
  bu : BodyOut i2 c2 t a cnt tm R Ex cs u
  hcnt : Avoid cnt [c, W, s1, s2, s3, i, t, R, Ex, u, a]
  htm : Avoid tm [c, W, s1, s2, s3, i, t, R, Ex, u, a]
  hcs : forall m, m < 5 -> Avoid (cs m) [c, W, s1, s2, s3, i, t, R, Ex, u, a]
  KA : Avoid K [c, W, s1, s2, s3, i, t, R, Ex, u, a]
  KB : Avoid K [i2, c2, t, a, cnt, tm, R, Ex]
  KF : Fresh cs K 5

structure LoopAt (q : List IIns) (o K Done : Nat) (k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1 : Nat)
    (k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (cs : Nat -> Nat) (X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 : Nat) : Prop where
  pp : inthI q o = some (.base (.pop K Done (o + 1) (o + 1)))
  st : StepAt q (o + 1) k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
      k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2
  jb : inthI q E2 = some (.base (.jmp o))

def Valid (lg : Nat -> Ev) (P : List IIns) (w T : Nat) : Prop :=
  forall s, s < T -> Exists fun p1 : List IIns => Exists fun ins : IIns => Exists fun p2 : List IIns =>
    Exists fun mm : Nat => P = p1 ++ ins :: p2 /\ (lg s).pc = p1.length /\ w = (lg s).pc + mm /\ (lg s).pc < w /\
      (s + 1 < T -> (lg (s + 1)).pc = nextPc (lg s).pc (lg s).out (some ins))

theorem lt_of_add (s r T : Nat) (h : s + (r + 1) = T) : s < T := by
  rw [← h]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) s)

theorem ar_shift (s r : Nat) : s + 1 + r = s + (r + 1) := by lib_nat

theorem loop_run (xs : List (List Bool)) (q : List IIns) (o K Done : Nat)
    (k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1 : Nat)
    (k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (cs : Nat -> Nat) (X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 : Nat)
    (h : LoopAt q o K Done k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
      k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2)
    (S : SRegs c W s1 s2 s3 i t R Ex u a i2 c2 cnt tm K cs)
    (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
    (P : List IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP P sP)) (hV : Valid lg P w T) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> x K = trs r ->
      binV (x i) = s * (w + 2) -> x c = [] -> x W = trs w -> x t = [] -> x s1 = [] -> x s2 = [] -> x s3 = [] ->
      x R = [] -> x u = [] -> x a = [] -> x cnt = [] -> x tm = [] -> (forall m, m < 5 -> x (cs m) = []) ->
      (Exists fun e => x Ex = trs e /\ (s < T -> e = (lg s).pc)) ->
      Exists fun N => Exists fun y => IRuns xs q N o x Done y /\ binV (y i) = T * (w + 2) /\ y K = [] /\
        y c = [] /\ y W = trs w /\ y t = [] /\ y s1 = [] /\ y s2 = [] /\ y s3 = [] /\ y R = [] /\ y u = [] /\
        y a = [] /\ y cnt = [] /\ y tm = [] /\ (forall m, m < 5 -> y (cs m) = []) /\
        (Exists fun e => y Ex = trs e) /\
        forall g, Avoid g [c, W, s1, s2, s3, i, t, R, Ex, u, a] -> Avoid g [i2, c2, t, a, cnt, tm, R, Ex] ->
          Fresh cs g 5 -> Nat.beq g K = false -> y g = x g
  | 0, s, x, hT, hK, hx, hc, hW, ht, h1, h2, h3, hO, hu0, ha0, hn, hm, hz, hE => by
    refine ⟨1, x, irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.pp x hK, ?_, hK, hc, hW, ht, h1, h2, h3, hO, hu0, ha0,
      hn, hm, hz, ?_, fun _ _ _ _ _ => rfl⟩
    · rw [hx, ← hT]; rfl
    · obtain ⟨e, he, _⟩ := hE
      exact ⟨e, he⟩
  | r + 1, s, x, hT, hK, hx, hc, hW, ht, h1, h2, h3, hO, hu0, ha0, hn, hm, hz, hE => by
    have hs : s < T := lt_of_add s r T hT
    obtain ⟨p1, ins, p2, mm, hP, hp, hw, hpc, hnext⟩ := hV s hs
    obtain ⟨e, he, he'⟩ := hE
    have R0 := irun1_pop_cons xs q o K Done (o + 1) (o + 1) h.pp x true (trs r) hK
    let x1 := upd x K (trs r)
    have uo : forall g, Nat.beq K g = false -> x1 g = x g := fun g hg => upd_other x K g _ (beq_symm _ _ hg)
    have KA := S.KA
    have KB := S.KB
    have hk2' : nthS xs k2 = some (encP (p1 ++ ins :: p2) sP) := by rw [← hP]; exact hk2
    obtain ⟨N1, y1, R1, i1, E1', W1, c1, t1, s1', s2', s3', O1, u1, a1, n1, m1, z1, k1⟩ :=
      step_run xs q (o + 1) k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
        k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
        gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h.st S.D S.hR S.hE S.hu S.ha S.RF S.RK S.fc S.fn S.hOc S.hEc
        S.bc S.bW S.b1 S.b2 S.b3 S.bi S.bu S.hcnt S.htm S.hcs w mm lg T s hk hs hw hpc p1 p2 ins sP hk2' hp x1
        (by rw [uo i KA.2.2.2.2.2.1]; exact hx) (by rw [uo c KA.1]; exact hc) (by rw [uo W KA.2.1]; exact hW)
        (by rw [uo t KA.2.2.2.2.2.2.1]; exact ht) (by rw [uo s1 KA.2.2.1]; exact h1) (by rw [uo s2 KA.2.2.2.1]; exact h2)
        (by rw [uo s3 KA.2.2.2.2.1]; exact h3) (by rw [uo R KA.2.2.2.2.2.2.2.1]; exact hO)
        (by rw [uo Ex KA.2.2.2.2.2.2.2.2.1, he, he' hs])
        (by rw [uo u KA.2.2.2.2.2.2.2.2.2.1]; exact hu0) (by rw [uo a KA.2.2.2.2.2.2.2.2.2.2.1]; exact ha0)
        (by rw [uo cnt KB.2.2.2.2.1]; exact hn) (by rw [uo tm KB.2.2.2.2.2.1]; exact hm)
        (fun m hm' => by rw [uo (cs m) (S.KF m hm')]; exact hz m hm')
    have yK : y1 K = trs r := by
      rw [k1 K KA KB S.KF]
      exact upd_same x K _
    have R2 := irun1_jmp xs q E2 o h.jb y1
    obtain ⟨N3, y, R3, yi, yK', yc, yW, yt, ys1, ys2, ys3, yO, yu, ya, yn, ym, yz, yE, yk⟩ :=
      loop_run xs q o K Done k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
        k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
        gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h S w lg T hk P sP hk2 hV r (s + 1) y1
        (by rw [ar_shift]; exact hT) yK (by rw [i1]) c1 W1 t1 s1' s2' s3' O1 u1 a1 n1 m1 z1
        ⟨_, E1', fun hs1 => (hnext hs1).symm⟩
    refine ⟨1 + (N1 + 1) + N3, y, iruns_seq xs q _ _ o o Done x y1 y
      (iruns_seq xs q 1 (N1 + 1) o (o + 1) o x x1 y1 R0 (iruns_seq xs q N1 1 (o + 1) E2 o x1 y1 y1 R1 R2)) R3,
      yi, yK', yc, yW, yt, ys1, ys2, ys3, yO, yu, ya, yn, ym, yz, yE, ?_⟩
    intro g ga gb gf gK
    rw [yk g ga gb gf gK, k1 g ga gb gf]
    exact upd_other x K g _ gK

end Found.Pnp885

#print axioms Found.Pnp885.lt_of_add
#print axioms Found.Pnp885.ar_shift
#print axioms Found.Pnp885.loop_run
