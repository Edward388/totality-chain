/-
  T330 piece 888. found/Pnp888 -- the loop rejects a log with a wrong transition (route (a)-2,
  route R1: if records 0, ..., s0 follow the program but the pc of record s0 + 1 is not the next pc
  of record s0, the loop of Pnp885 reaches the no exit of the head at round s0 + 1).

  loop_no: under the conditions of Pnp885 with Valid only up to s0 + 1 records, s0 + 1 < T, the pc
  of record s0 + 1 below w, and the pc of record s0 + 1 different from the next pc of record s0 for
  the instruction at its pc, the loop started at record s (s <= s0 + 1, written s + d = s0 + 1)
  reaches no.
    * loop_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp885
import found.Pnp886

namespace Found.Pnp888

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV inthI)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp795 (encLog)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_cons irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp849 (Fresh)
open Found.Pnp879 (Avoid)
open Found.Pnp883 (step_run)
open Found.Pnp885 (SRegs LoopAt Valid ar_shift)
open Found.Pnp886 (head_no)

theorem loop_no (xs : List (List Bool)) (q : List IIns) (o K Done : Nat)
    (k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1 : Nat)
    (k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (cs : Nat -> Nat) (X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 : Nat)
    (h : LoopAt q o K Done k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
      k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2)
    (S : SRegs c W s1 s2 s3 i t R Ex u a i2 c2 cnt tm K cs)
    (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
    (P : List IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP P sP)) (s0 : Nat)
    (hV : Valid lg P w (s0 + 1)) (hT0 : s0 + 1 < T)
    (hw1 : Exists fun mm => w = (lg (s0 + 1)).pc + mm) (hpc1 : (lg (s0 + 1)).pc < w)
    (hbad : forall (p1 : List IIns) (ins : IIns) (p2 : List IIns), P = p1 ++ ins :: p2 -> (lg s0).pc = p1.length ->
      (lg (s0 + 1)).pc = nextPc (lg s0).pc (lg s0).out (some ins) -> False) :
    forall (d s r : Nat) (x : Nat -> List Bool), s + d = s0 + 1 -> s + r = T -> x K = trs r ->
      binV (x i) = s * (w + 2) -> x c = [] -> x W = trs w -> x t = [] -> x s1 = [] -> x s2 = [] -> x s3 = [] ->
      x R = [] -> x u = [] -> x a = [] -> x cnt = [] -> x tm = [] -> (forall m, m < 5 -> x (cs m) = []) ->
      (Exists fun e => x Ex = trs e /\ (d = 0 -> e = (lg s).pc -> False) /\ (0 < d -> e = (lg s).pc)) ->
      Exists fun N => Exists fun y => IRuns xs q N o x no y
  | 0, s, r, x, hd, hT, hK, hx, hc, hW, ht, h1, h2, h3, _, _, _, _, _, _, hE => by
    have hs : s = s0 + 1 := by rw [← hd]; rfl
    have hsT : s < T := by rw [hs]; exact hT0
    cases r with
    | zero => rw [Nat.add_zero] at hT; rw [hT] at hsT; exact absurd hsT (Nat.lt_irrefl T)
    | succ r =>
      have R0 := irun1_pop_cons xs q o K Done (o + 1) (o + 1) h.pp x true (trs r) hK
      let x1 := upd x K (trs r)
      have uo : forall g, Nat.beq K g = false -> x1 g = x g := fun g hg => upd_other x K g _ (beq_symm _ _ hg)
      have KA := S.KA
      obtain ⟨e, he, hne, _⟩ := hE
      obtain ⟨mm, hw⟩ := hw1
      rw [← hs] at hw hpc1
      obtain ⟨N, y, R1⟩ := head_no xs q (o + 1) k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1 h.st.hd
        S.D S.hR S.hE S.hu S.ha w mm lg T s hk hsT hw hpc1 x1
        (by rw [uo i KA.2.2.2.2.2.1]; exact hx) (by rw [uo c KA.1]; exact hc) (by rw [uo W KA.2.1]; exact hW)
        (by rw [uo t KA.2.2.2.2.2.2.1]; exact ht) (by rw [uo s1 KA.2.2.1]; exact h1) (by rw [uo s2 KA.2.2.2.1]; exact h2)
        (by rw [uo s3 KA.2.2.2.2.1]; exact h3) e (by rw [uo Ex KA.2.2.2.2.2.2.2.2.1]; exact he) (hne rfl)
      exact ⟨_, y, iruns_seq xs q 1 N o (o + 1) no x x1 y R0 R1⟩
  | d + 1, s, r, x, hd, hT, hK, hx, hc, hW, ht, h1, h2, h3, hO, hu0, ha0, hn, hm, hz, hE => by
    have hs0 : s < s0 + 1 := Found.Pnp885.lt_of_add s d (s0 + 1) hd
    have hs : s < T := Nat.lt_trans hs0 hT0
    obtain ⟨p1, ins, p2, mm, hP, hp, hw, hpc, hnext⟩ := hV s hs0
    obtain ⟨e, he, _, he'⟩ := hE
    cases r with
    | zero => rw [Nat.add_zero] at hT; rw [hT] at hs; exact absurd hs (Nat.lt_irrefl T)
    | succ r =>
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
          (by rw [uo Ex KA.2.2.2.2.2.2.2.2.1, he, he' (Nat.succ_pos d)])
          (by rw [uo u KA.2.2.2.2.2.2.2.2.2.1]; exact hu0) (by rw [uo a KA.2.2.2.2.2.2.2.2.2.2.1]; exact ha0)
          (by rw [uo cnt KB.2.2.2.2.1]; exact hn) (by rw [uo tm KB.2.2.2.2.2.1]; exact hm)
          (fun m hm' => by rw [uo (cs m) (S.KF m hm')]; exact hz m hm')
      have yK : y1 K = trs r := by
        rw [k1 K KA KB S.KF]
        exact upd_same x K _
      have R2 := irun1_jmp xs q E2 o h.jb y1
      have hd' : s + 1 + d = s0 + 1 := by rw [ar_shift]; exact hd
      have ex : Exists fun e => y1 Ex = trs e /\ (d = 0 -> e = (lg (s + 1)).pc -> False) /\
          (0 < d -> e = (lg (s + 1)).pc) := by
        refine ⟨_, E1', ?_, ?_⟩
        · intro d0 heq
          rw [d0, Nat.add_zero] at hd'
          have hs1 : s = s0 := Nat.succ.inj hd'
          rw [hs1] at heq hp
          exact hbad p1 ins p2 hP hp heq.symm
        · intro dpos
          exact (hnext (by rw [← hd']; exact Nat.add_lt_add_left dpos (s + 1))).symm
      obtain ⟨N3, y, R3⟩ := loop_no xs q o K Done k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
        k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
        gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h S w lg T hk P sP hk2 s0 hV hT0 hw1 hpc1 hbad d (s + 1) r y1
        hd' (by rw [ar_shift]; exact hT) yK (by rw [i1]) c1 W1 t1 s1' s2' s3' O1 u1 a1 n1 m1 z1 ex
      exact ⟨_, y, iruns_seq xs q _ _ o o no x y1 y
        (iruns_seq xs q 1 (N1 + 1) o (o + 1) o x x1 y1 R0 (iruns_seq xs q N1 1 (o + 1) E2 o x1 y1 y1 R1 R2)) R3⟩

end Found.Pnp888

#print axioms Found.Pnp888.loop_no
