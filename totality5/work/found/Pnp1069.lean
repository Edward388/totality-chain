/-
  T330 piece 1069. found/Pnp1069 -- the rejecting loop within a step bound (route (a)-2, route R1,
  the time count (viii): the loop of Pnp888 runs d full rounds (each at most Q steps with the
  program position kept at most J bits, Pnp1063) and then a pop and the rejecting head (Pnp1067,
  at most 25 pc + 15 m + 31 steps, at most Q - 1 when 40 w + 32 <= Q), so it reaches no within
  6 ones (x i) + Q (d + 1) steps).

  no0_arith, nos_arith: the sums. loop_noB: loop_no with the bound.
    * no0_arith, nos_arith, loop_noB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp888
import found.Pnp1063
import found.Pnp1067

namespace Found.Pnp1069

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

open Found.Pnp819 (ones)
open Found.Pnp1056 (bB)
open Found.Pnp1061 (lB)

theorem no0_arith (N o P M w Q : Nat) (h : N <= 25 * P + 15 * M + 31 + 6 * o) (hP : P <= w) (hM : M <= w)
    (hQ : 40 * w + 32 <= Q) : 1 + N <= 6 * o + Q * (0 + 1) := by
  rw [Nat.zero_add, Nat.mul_one]
  have e1 : 1 + (25 * P + 15 * M + 31 + 6 * o) = 6 * o + (25 * P + 15 * M + 32) := by lib_nat
  have e2 : 25 * w + 15 * w = 40 * w := by lib_nat
  refine Nat.le_trans (Nat.add_le_add_left h 1) ?_
  rw [e1]
  refine Nat.add_le_add_left (Nat.le_trans ?_ hQ) _
  refine Nat.add_le_add_right ?_ 32
  rw [← e2]
  exact Nat.add_le_add (Nat.mul_le_mul_left 25 hP) (Nat.mul_le_mul_left 15 hM)

theorem nos_arith (N1 N3 a1 o H X B J Q d : Nat) (h1 : N1 + 6 * a1 <= H + 6 * o + (X + B))
    (h3 : N3 <= 6 * a1 + Q * (d + 1)) (hX : X <= J) (hQ : H + (J + B) + 2 <= Q) :
    1 + (N1 + 1) + N3 <= 6 * o + Q * (d + 1 + 1) := by
  have hQ' : H + (X + B) + 2 <= Q :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hX B) H) 2) hQ
  have e1 : 1 + (N1 + 1) + N3 + 6 * a1 = (N1 + 6 * a1) + N3 + 2 := by lib_nat
  have e2 : 6 * o + Q * (d + 1 + 1) + 6 * a1 = (6 * o + (6 * a1 + Q * (d + 1))) + Q := by lib_nat
  have e3 : H + 6 * o + (X + B) + (6 * a1 + Q * (d + 1)) + 2 = (6 * o + (6 * a1 + Q * (d + 1))) + (H + (X + B) + 2) := by
    lib_nat
  refine Found.Pnp453.add_le_cancel (6 * a1) _ _ ?_
  rw [e1, e2]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h1 h3) 2) ?_
  rw [e3]
  exact Nat.add_le_add_left hQ' _

theorem loop_noB (xs : List (List Bool)) (q : List IIns) (o K Done : Nat)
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
      (lg (s0 + 1)).pc = nextPc (lg s0).pc (lg s0).out (some ins) -> False)
    (hi2 : Avoid i2 [c, W, s1, s2, s3, i, t, R, Ex, u, a]) (Q J : Nat)
    (hQ : forall s, s < T -> forall (p1 : List IIns) (ins : IIns) (p2 : List IIns) (mm : Nat), P = p1 ++ ins :: p2 ->
      (lg s).pc = p1.length -> w = (lg s).pc + mm ->
      26 * (lg s).pc + 15 * mm + 31 + (J + bB p1 ins (lg s).out) + 2 <= Q /\ lB p1 ins (lg s).out <= J)
    (hQ2 : 40 * w + 32 <= Q) :
    forall (d s r : Nat) (x : Nat -> List Bool), s + d = s0 + 1 -> s + r = T -> x K = trs r ->
      binV (x i) = s * (w + 2) -> x c = [] -> x W = trs w -> x t = [] -> x s1 = [] -> x s2 = [] -> x s3 = [] ->
      x R = [] -> x u = [] -> x a = [] -> x cnt = [] -> x tm = [] -> (forall m, m < 5 -> x (cs m) = []) ->
      (Exists fun e => x Ex = trs e /\ (d = 0 -> e = (lg s).pc -> False) /\ (0 < d -> e = (lg s).pc)) ->
      (x i2).length <= J ->
      Exists fun N => Exists fun y => N <= 6 * ones (x i) + Q * (d + 1) /\ IRuns xs q N o x no y
  | 0, s, r, x, hd, hT, hK, hx, hc, hW, ht, h1, h2, h3, _, _, _, _, _, _, hE, _ => by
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
      obtain ⟨N, y, bN, R1⟩ := Found.Pnp1067.head_noB xs q (o + 1) k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1 h.st.hd
        S.D S.hR S.hE S.hu S.ha w mm lg T s hk hsT hw hpc1 x1
        (by rw [uo i KA.2.2.2.2.2.1]; exact hx) (by rw [uo c KA.1]; exact hc) (by rw [uo W KA.2.1]; exact hW)
        (by rw [uo t KA.2.2.2.2.2.2.1]; exact ht) (by rw [uo s1 KA.2.2.1]; exact h1) (by rw [uo s2 KA.2.2.2.1]; exact h2)
        (by rw [uo s3 KA.2.2.2.2.1]; exact h3) e (by rw [uo Ex KA.2.2.2.2.2.2.2.2.1]; exact he) (hne rfl)
      rw [uo i KA.2.2.2.2.2.1] at bN
      exact ⟨_, y, no0_arith _ _ _ _ _ _ bN (Nat.le.intro hw.symm) (Nat.le.intro ((Nat.add_comm _ _).trans hw.symm)) hQ2,
        iruns_seq xs q 1 N o (o + 1) no x x1 y R0 R1⟩
  | d + 1, s, r, x, hd, hT, hK, hx, hc, hW, ht, h1, h2, h3, hO, hu0, ha0, hn, hm, hz, hE, hJ => by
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
      obtain ⟨N1, y1, bN1, lN1, R1, i1, E1', W1, c1, t1, s1', s2', s3', O1, u1, a1, n1, m1, z1, k1⟩ :=
        Found.Pnp1063.step_runL xs q (o + 1) k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
          k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
          gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h.st S.D S.hR S.hE S.hu S.ha S.RF S.RK S.fc S.fn S.hOc S.hEc
          S.bc S.bW S.b1 S.b2 S.b3 S.bi S.bu S.hcnt S.htm S.hcs hi2 w mm lg T s hk hs hw hpc p1 p2 ins sP hk2' hp x1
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
      obtain ⟨N3, y, bN3, R3⟩ := loop_noB xs q o K Done k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
        k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
        gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h S w lg T hk P sP hk2 s0 hV hT0 hw1 hpc1 hbad hi2 Q J hQ hQ2 d (s + 1) r y1
        hd' (by rw [ar_shift]; exact hT) yK (by rw [i1]) c1 W1 t1 s1' s2' s3' O1 u1 a1 n1 m1 z1 ex
        (Nat.le_trans lN1 (hQ s hs p1 ins p2 mm hP hp hw).2)
      rw [uo i KA.2.2.2.2.2.1, uo i2 KB.1] at bN1
      exact ⟨_, y, nos_arith _ _ _ _ _ _ _ _ _ _ bN1 bN3 hJ (hQ s hs p1 ins p2 mm hP hp hw).1, iruns_seq xs q _ _ o o no x y1 y
        (iruns_seq xs q 1 (N1 + 1) o (o + 1) o x x1 y1 R0 (iruns_seq xs q N1 1 (o + 1) E2 o x1 y1 y1 R1 R2)) R3⟩

end Found.Pnp1069

#print axioms Found.Pnp1069.no0_arith
#print axioms Found.Pnp1069.nos_arith
#print axioms Found.Pnp1069.loop_noB
