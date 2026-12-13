/-
  T330 piece 1064. found/Pnp1064 -- the loop of the pc check within a step bound (route (a)-2,
  route R1, the time count (viii): each round of the loop of Pnp885 is a pop, one step (Pnp1063)
  and a jump; if every record's step costs at most Q - 2 (with the program position at most J bits
  at its start, and lB at most J so that it stays so), the r remaining rounds cost at most Q r + 1
  steps plus 6 ones of the old log position less 6 of the new).

  loop_arith: the sum of one round. loop_runB: loop_run with the bound and the invariant on the
  program position.
    * loop_arith, loop_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp885
import found.Pnp1063
import found.Pnp453

namespace Found.Pnp1064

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

open Found.Pnp819 (ones)
open Found.Pnp885 (SRegs LoopAt Valid lt_of_add ar_shift)
open Found.Pnp1056 (bB)
open Found.Pnp1061 (lB)

theorem loop_arith (N1 N3 a1 a o H X B J Q r : Nat) (h1 : N1 + 6 * a1 <= H + 6 * o + (X + B))
    (h3 : N3 + 6 * a <= 6 * a1 + Q * r + 1) (hX : X <= J) (hQ : H + (J + B) + 2 <= Q) :
    1 + (N1 + 1) + N3 + 6 * a <= 6 * o + Q * (r + 1) + 1 := by
  have hQ' : H + (X + B) + 2 <= Q :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hX B) H) 2) hQ
  have e1 : 1 + (N1 + 1) + N3 + 6 * a + 6 * a1 = (N1 + 6 * a1) + (N3 + 6 * a) + 2 := by lib_nat
  have e2 : 6 * o + Q * (r + 1) + 1 + 6 * a1 = (6 * o + 6 * a1 + Q * r + 1) + Q := by lib_nat
  have e3 : H + 6 * o + (X + B) + (6 * a1 + Q * r + 1) + 2 = (6 * o + 6 * a1 + Q * r + 1) + (H + (X + B) + 2) := by
    lib_nat
  refine Found.Pnp453.add_le_cancel (6 * a1) _ _ ?_
  rw [e1, e2]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h1 h3) 2) ?_
  rw [e3]
  exact Nat.add_le_add_left hQ' _

theorem loop_runB (xs : List (List Bool)) (q : List IIns) (o K Done : Nat)
    (k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1 : Nat)
    (k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (cs : Nat -> Nat) (X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 : Nat)
    (h : LoopAt q o K Done k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
      k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2)
    (S : SRegs c W s1 s2 s3 i t R Ex u a i2 c2 cnt tm K cs)
    (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
    (P : List IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP P sP)) (hV : Valid lg P w T)
    (hi2 : Avoid i2 [c, W, s1, s2, s3, i, t, R, Ex, u, a]) (Q J : Nat)
    (hQ : forall s, s < T -> forall (p1 : List IIns) (ins : IIns) (p2 : List IIns) (mm : Nat), P = p1 ++ ins :: p2 ->
      (lg s).pc = p1.length -> w = (lg s).pc + mm ->
      26 * (lg s).pc + 15 * mm + 31 + (J + bB p1 ins (lg s).out) + 2 <= Q /\ lB p1 ins (lg s).out <= J) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> x K = trs r ->
      binV (x i) = s * (w + 2) -> x c = [] -> x W = trs w -> x t = [] -> x s1 = [] -> x s2 = [] -> x s3 = [] ->
      x R = [] -> x u = [] -> x a = [] -> x cnt = [] -> x tm = [] -> (forall m, m < 5 -> x (cs m) = []) ->
      (Exists fun e => x Ex = trs e /\ (s < T -> e = (lg s).pc)) -> (x i2).length <= J ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= 6 * ones (x i) + Q * r + 1 /\ (y i2).length <= J /\
        IRuns xs q N o x Done y /\ binV (y i) = T * (w + 2) /\ y K = [] /\
        y c = [] /\ y W = trs w /\ y t = [] /\ y s1 = [] /\ y s2 = [] /\ y s3 = [] /\ y R = [] /\ y u = [] /\
        y a = [] /\ y cnt = [] /\ y tm = [] /\ (forall m, m < 5 -> y (cs m) = []) /\
        (Exists fun e => y Ex = trs e) /\
        forall g, Avoid g [c, W, s1, s2, s3, i, t, R, Ex, u, a] -> Avoid g [i2, c2, t, a, cnt, tm, R, Ex] ->
          Fresh cs g 5 -> Nat.beq g K = false -> y g = x g
  | 0, s, x, hT, hK, hx, hc, hW, ht, h1, h2, h3, hO, hu0, ha0, hn, hm, hz, hE, hJ => by
    refine ⟨1, x, Nat.le_of_eq (Nat.add_comm _ _), hJ, irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.pp x hK, ?_, hK, hc, hW, ht, h1, h2, h3, hO, hu0, ha0,
      hn, hm, hz, ?_, fun _ _ _ _ _ => rfl⟩
    · rw [hx, ← hT]; rfl
    · obtain ⟨e, he, _⟩ := hE
      exact ⟨e, he⟩
  | r + 1, s, x, hT, hK, hx, hc, hW, ht, h1, h2, h3, hO, hu0, ha0, hn, hm, hz, hE, hJ => by
    have hs : s < T := lt_of_add s r T hT
    obtain ⟨p1, ins, p2, mm, hP, hp, hw, hpc, hnext⟩ := hV s hs
    obtain ⟨e, he, he'⟩ := hE
    have R0 := irun1_pop_cons xs q o K Done (o + 1) (o + 1) h.pp x true (trs r) hK
    let x1 := upd x K (trs r)
    have uo : forall g, Nat.beq K g = false -> x1 g = x g := fun g hg => upd_other x K g _ (beq_symm _ _ hg)
    have KA := S.KA
    have KB := S.KB
    have hk2' : nthS xs k2 = some (encP (p1 ++ ins :: p2) sP) := by rw [← hP]; exact hk2
    obtain ⟨N1, y1, bN1, lN1, R1, i1, E1', W1, c1, t1, s1', s2', s3', O1, u1, a1, n1, m1, z1, k1⟩ :=
      Found.Pnp1063.step_runL xs q (o + 1) k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
        k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
        gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h.st S.D S.hR S.hE S.hu S.ha S.RF S.RK S.fc S.fn S.hOc S.hEc
        S.bc S.bW S.b1 S.b2 S.b3 S.bi S.bu S.hcnt S.htm S.hcs hi2 w mm lg T s hk hs hw hpc p1 p2 ins sP hk2' hp x1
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
    obtain ⟨N3, y, bN3, lN3, R3, yi, yK', yc, yW, yt, ys1, ys2, ys3, yO, yu, ya, yn, ym, yz, yE, yk⟩ :=
      loop_runB xs q o K Done k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
        k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
        gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h S w lg T hk P sP hk2 hV hi2 Q J hQ r (s + 1) y1
        (by rw [ar_shift]; exact hT) yK (by rw [i1]) c1 W1 t1 s1' s2' s3' O1 u1 a1 n1 m1 z1
        ⟨_, E1', fun hs1 => (hnext hs1).symm⟩ (Nat.le_trans lN1 (hQ s hs p1 ins p2 mm hP hp hw).2)
    have x1i : x1 i = x i := uo i KA.2.2.2.2.2.1
    have x1j : x1 i2 = x i2 := uo i2 KB.1
    rw [x1i, x1j] at bN1
    refine ⟨1 + (N1 + 1) + N3, y,
      loop_arith _ _ _ _ _ _ _ _ _ _ _ bN1 bN3 hJ (hQ s hs p1 ins p2 mm hP hp hw).1, lN3, iruns_seq xs q _ _ o o Done x y1 y
      (iruns_seq xs q 1 (N1 + 1) o (o + 1) o x x1 y1 R0 (iruns_seq xs q N1 1 (o + 1) E2 o x1 y1 y1 R1 R2)) R3, yi, yK', yc, yW, yt, ys1, ys2, ys3, yO, yu, ya, yn, ym, yz, yE, ?_⟩
    intro g ga gb gf gK
    rw [yk g ga gb gf gK, k1 g ga gb gf]
    exact upd_other x K g _ gK

end Found.Pnp1064

#print axioms Found.Pnp1064.loop_arith
#print axioms Found.Pnp1064.loop_runB
