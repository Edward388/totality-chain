/-
  T330 piece 882. found/Pnp882 -- the body of one step of the streaming check (route (a)-2, route
  R1: with the pc of the record on a and its output on O, fetch the instruction at the pc and
  branch on its kind (Pnp876), set the expected next pc (Pnp877), and empty the field registers
  and the pc register (Pnp880, Pnp861)).

  BodyAt: the fetch and kind branch at o, the kind code at its exits (exit X), the emptying of
  cs 0, ..., cs 4 at X (exit X + 5) and the emptying of a at X + 5 (exit E). If the program string
  is encP (p1 ++ ins :: p2) s, a holds |p1| ones, O holds encOut ov and Ex, the field registers,
  cnt, tm and t are empty, the run reaches E with Ex = nextPc |p1| ov (some ins) ones, a, O, the
  field registers, cnt, tm and t empty, and every register outside the named ones kept (body_run).
    * BodyAt; body_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp877
import found.Pnp880
import found.Pnp879

namespace Found.Pnp882

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (nextPc)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp844 (hdrB flds encI_split)
open Found.Pnp849 (Fresh)
open Found.Pnp852 (Regs)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp864 (encOut)
open Found.Pnp876 (FTAt ft_run encP_app)
open Found.Pnp877 (KindAt KRegs kind_run)
open Found.Pnp879 (Avoid)
open Found.Pnp880 (ClrsAt clrs_run)

structure BodyAt (q : List IIns) (o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (cs : Nat -> Nat) (O Ex X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E : Nat) : Prop where
  ft : FTAt q o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT
  kd : KindAt q k i t cs O a Ex tm Pp' Pj' Pr' PdF PdT X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T
  cl : ClrsAt q X cs 5
  ca : ClrAt q (X + 5) a E

theorem body_run (xs : List (List Bool)) (q : List IIns)
    (o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (cs : Nat -> Nat) (O Ex X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E : Nat)
    (h : BodyAt q o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs O Ex X
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E)
    (RF : Regs i c t a cnt tm) (RK : KRegs i t cs O a Ex tm)
    (fc : Fresh cs c 5) (fn : Fresh cs cnt 5) (hOc : Avoid O [c, cnt]) (hEc : Avoid Ex [c, cnt])
    (p1 p2 : List IIns) (ins : IIns) (s : List Bool) (hk : nthS xs k = some (encP (p1 ++ ins :: p2) s))
    (ov : Option Bool) (x : Nat -> List Bool) (ht : x t = []) (ha : x a = trs p1.length) (hn : x cnt = [])
    (hm : x tm = []) (hz : forall m, m < 5 -> x (cs m) = []) (hO : x O = encOut ov) (hE : x Ex = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x E y /\ y Ex = trs (nextPc p1.length ov (some ins)) /\
      y a = [] /\ y O = [] /\ y tm = [] /\ y t = [] /\ y cnt = [] /\ (forall m, m < 5 -> y (cs m) = []) /\
      forall r, Avoid r [i, c, t, a, cnt, tm, O, Ex] -> Fresh cs r 5 -> y r = x r := by
  obtain ⟨N1, y1, _, R1, i1, a1, n1, m1, t1, k1⟩ :=
    ft_run xs q o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT h.ft RF p1 p2 ins s hk x ht ha hn hm
  have kk1 : forall r, Avoid r [i, c, t, a, cnt, tm] -> y1 r = x r := fun r hr =>
    k1 r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1
  have csA : forall m, m < 5 -> Avoid (cs m) [i, c, t, a, cnt, tm] := fun m hm =>
    ⟨beq_symm _ _ (RK.fi m hm), beq_symm _ _ (fc m hm), beq_symm _ _ (RK.ft m hm), beq_symm _ _ (RK.fa m hm),
      beq_symm _ _ (fn m hm), beq_symm _ _ (RK.fm m hm), trivial⟩
  obtain ⟨cd, hc, hl⟩ := encP_app (ins :: p2) s p1
  have hk2 : nthS xs k = some ((cd ++ true :: hdrB ins) ++ Found.Pnp843.unAs (flds ins) (encP p2 s)) := by
    rw [hk, hc]
    show some (cd ++ true :: Found.Pnp822.encI ins (encP p2 s)) = _
    rw [encI_split, Found.Owf140.app_assoc']
    rfl
  obtain ⟨N2, y2, R2, _, t2, E2, a2, O2, m2, k2⟩ := kind_run xs q k i t cs O a Ex tm Pp' Pj' Pr' PdF PdT X
    gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T h.kd RK ins cd (encP p2 s) hk2 ov p1.length y1
    (by rw [i1, hl]) t1 (fun m hm => by rw [kk1 (cs m) (csA m hm)]; exact hz m hm)
    (by rw [kk1 O ⟨RK.Oi, hOc.1, RK.Ot, RK.Oa, hOc.2.1, RK.Om, trivial⟩]; exact hO) a1
    (by rw [kk1 Ex ⟨RK.Ei, hEc.1, RK.Et, beq_symm _ _ RK.aE, hEc.2.1, RK.Em, trivial⟩]; exact hE) m1
  have aF : Fresh cs a 5 := RK.fa
  obtain ⟨N3, y3, R3, c3, k3⟩ := clrs_run xs q 5 X cs y2 h.cl RK.hd
  obtain ⟨y, R4, ya, k4⟩ := clr_run xs q (X + 5) a E h.ca (y3 a) y3 rfl
  have kk : forall r, Fresh cs r 5 -> Nat.beq r a = false -> y r = y2 r := fun r f ra => by
    rw [k4 r ra]; exact k3 r f
  refine ⟨_, y, iruns_seq xs q _ _ o (X + 5) E x y3 y (iruns_seq xs q _ _ o X (X + 5) x y2 y3
    (iruns_seq xs q _ _ o _ X x y1 y2 R1 R2) R3) R4, ?_, ya, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kk Ex RK.fE (beq_symm _ _ RK.aE)]; exact E2
  · rw [kk O RK.fO RK.Oa]; exact O2
  · rw [kk tm RK.fm (beq_symm _ _ RK.am)]; exact m2
  · rw [kk t RK.ft (beq_symm _ _ RK.aT)]; exact t2
  · rw [kk cnt fn (beq_symm _ _ RF.an), k2 cnt RF.ni RF.nt fn (beq_symm _ _ hOc.2.1) (beq_symm _ _ RF.an)
      (beq_symm _ _ hEc.2.1) RF.nm]
    exact n1
  · intro m hm
    rw [k4 (cs m) (beq_symm _ _ (aF m hm))]
    exact c3 m hm
  · intro r hr fr
    rw [kk r fr hr.2.2.2.1, k2 r hr.1 hr.2.2.1 fr hr.2.2.2.2.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.1]
    exact kk1 r ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, trivial⟩

end Found.Pnp882

#print axioms Found.Pnp882.body_run
