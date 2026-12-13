/-
  T330 piece 1056. found/Pnp1056 -- the body of one step of the pc check within a step bound (route
  (a)-2, route R1, the time count (viii): the fetch of Pnp876 (|x i| + 7 |p1| + costP p1 + 34 steps
  less 6 ones of the new position), the kind code (Pnp1055: kB plus 6 ones of that position less
  6 of the next), the emptying of the five field registers (each at most lenF (flds ins) ones,
  Pnp1014) and of the pc register (|p1| + 1 steps), so the body of Pnp882 costs at most
  |x i| + bB p1 ins ov steps less 6 ones of the new position).

  bB: the bound. body_arith: the sum. body_runB: body_run with the bound.
    * bB, body_arith, body_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp882
import found.Pnp1055
import found.Pnp1014

namespace Found.Pnp1056

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (nextPc)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (lenF)
open Found.Pnp844 (hdrB flds encI_split)
open Found.Pnp849 (Fresh)
open Found.Pnp852 (Regs)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp864 (encOut)
open Found.Pnp876 (FTAt ft_run encP_app)
open Found.Pnp877 (KindAt KRegs)
open Found.Pnp879 (Avoid)
open Found.Pnp880 (ClrsAt)
open Found.Pnp882 (BodyAt)

def bB (p1 : List IIns) (ins : IIns) (ov : Option Bool) : Nat :=
  7 * p1.length + Found.Pnp847.costP p1 + 34 + Found.Pnp1055.kB ins p1.length ov + 5 * (lenF (flds ins) + 1) +
    (p1.length + 1)

theorem body_arith (N1 N2 N3 o1 o2 X P C K L A : Nat) (h1 : N1 + 6 * o1 <= X + 7 * P + C + 34)
    (h2 : N2 + 6 * o2 <= 6 * o1 + K) (h3 : N3 <= 5 * (L + 1)) :
    N1 + N2 + N3 + (A + 1) + 6 * o2 <= X + (7 * P + C + 34 + K + 5 * (L + 1) + (A + 1)) := by
  have e1 : N1 + N2 + N3 + (A + 1) + 6 * o2 + 6 * o1 = (N1 + 6 * o1) + (N2 + 6 * o2) + N3 + (A + 1) := by lib_nat
  have e2 : X + (7 * P + C + 34 + K + 5 * (L + 1) + (A + 1)) + 6 * o1 =
      (X + 7 * P + C + 34) + (6 * o1 + K) + 5 * (L + 1) + (A + 1) := by lib_nat
  refine Found.Pnp453.add_le_cancel (6 * o1) _ _ ?_
  rw [e1, e2]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 h2) h3) _

theorem body_runB (xs : List (List Bool)) (q : List IIns)
    (o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (cs : Nat -> Nat) (O Ex X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E : Nat)
    (h : BodyAt q o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs O Ex X
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E)
    (RF : Regs i c t a cnt tm) (RK : KRegs i t cs O a Ex tm)
    (fc : Fresh cs c 5) (fn : Fresh cs cnt 5) (hOc : Avoid O [c, cnt]) (hEc : Avoid Ex [c, cnt])
    (p1 p2 : List IIns) (ins : IIns) (s : List Bool) (hk : nthS xs k = some (encP (p1 ++ ins :: p2) s))
    (ov : Option Bool) (x : Nat -> List Bool) (ht : x t = []) (ha : x a = trs p1.length) (hn : x cnt = [])
    (hm : x tm = []) (hz : forall m, m < 5 -> x (cs m) = []) (hO : x O = encOut ov) (hE : x Ex = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= (x i).length + bB p1 ins ov /\ IRuns xs q N o x E y /\ y Ex = trs (nextPc p1.length ov (some ins)) /\
      y a = [] /\ y O = [] /\ y tm = [] /\ y t = [] /\ y cnt = [] /\ (forall m, m < 5 -> y (cs m) = []) /\
      forall r, Avoid r [i, c, t, a, cnt, tm, O, Ex] -> Fresh cs r 5 -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, a1, n1, m1, t1, k1⟩ :=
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
  obtain ⟨N2, y2, b2, c2, R2, _, t2, E2, a2, O2, m2, k2⟩ := Found.Pnp1055.kind_runB xs q k i t cs O a Ex tm Pp' Pj' Pr' PdF PdT X
    gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T h.kd RK ins cd (encP p2 s) hk2 ov p1.length y1
    (by rw [i1, hl]) t1 (fun m hm => by rw [kk1 (cs m) (csA m hm)]; exact hz m hm)
    (by rw [kk1 O ⟨RK.Oi, hOc.1, RK.Ot, RK.Oa, hOc.2.1, RK.Om, trivial⟩]; exact hO) a1
    (by rw [kk1 Ex ⟨RK.Ei, hEc.1, RK.Et, beq_symm _ _ RK.aE, hEc.2.1, RK.Em, trivial⟩]; exact hE) m1
  have aF : Fresh cs a 5 := RK.fa
  obtain ⟨N3, y3, b3, R3, c3, k3⟩ := Found.Pnp1014.clrs_runB xs q _ 5 X cs y2 h.cl RK.hd c2
  obtain ⟨y, R4, ya, k4⟩ := clr_run xs q (X + 5) a E h.ca (y3 a) y3 rfl
  have kk : forall r, Fresh cs r 5 -> Nat.beq r a = false -> y r = y2 r := fun r f ra => by
    rw [k4 r ra]; exact k3 r f
  have ya3 : y3 a = trs p1.length := by rw [k3 a aF]; exact a2
  have yi : y i = y2 i := kk i RK.fi (beq_symm _ _ RK.ai)
  refine ⟨_, y, ?_, iruns_seq xs q _ _ o (X + 5) E x y3 y (iruns_seq xs q _ _ o X (X + 5) x y2 y3
    (iruns_seq xs q _ _ o _ X x y1 y2 R1 R2) R3) R4, ?_, ya, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [yi, ya3, Found.Pnp868.len_trs]
    exact body_arith _ _ _ _ _ _ _ _ _ _ _ b1 b2 b3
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

end Found.Pnp1056

#print axioms Found.Pnp1056.body_arith
#print axioms Found.Pnp1056.body_runB
