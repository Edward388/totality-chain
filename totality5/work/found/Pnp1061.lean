/-
  T330 piece 1061. found/Pnp1061 -- the program position after the body is short (route (a)-2,
  route R1, the time count (viii): after the fetch the program position has at most
  7 (7 |p1| + costP p1 + 3) + 30 bits (Pnp1060); the kind code adds at most 6 ones + kB steps
  (Pnp1055), and the emptying of the field and pc registers leaves it alone; so after the body of
  Pnp882 the position has at most lB p1 ins ov bits).

  lB: the bound. len_kind: the length arithmetic. body_runL: body_runB of Pnp1056 with the length
  bound.
    * lB, len_kind, body_runL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1056
import found.Pnp1060

namespace Found.Pnp1061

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

open Found.Pnp1056 (bB body_arith)

def lB (p1 : List IIns) (ins : IIns) (ov : Option Bool) : Nat :=
  7 * (7 * (7 * p1.length + Found.Pnp847.costP p1 + 3) + 30) + Found.Pnp1055.kB ins p1.length ov

theorem len_kind (L1 L2 N2 o y K L : Nat) (hl : L2 <= L1 + N2) (hb : N2 + 6 * y <= 6 * o + K) (h1 : L1 <= L)
    (ho : o <= L1) : L2 <= 7 * L + K := by
  have hN : N2 <= 6 * o + K := Nat.le_trans (Nat.le_add_right N2 _) hb
  have ho' : o <= L := Nat.le_trans ho h1
  refine Nat.le_trans hl (Nat.le_trans (Nat.add_le_add h1 (Nat.le_trans hN (Nat.add_le_add_right (Nat.mul_le_mul_left 6 ho') K))) ?_)
  have e : L + (6 * L + K) = 7 * L + K := by lib_nat
  rw [e]
  exact Nat.le_refl _

theorem body_runL (xs : List (List Bool)) (q : List IIns)
    (o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (cs : Nat -> Nat) (O Ex X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E : Nat)
    (h : BodyAt q o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs O Ex X
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E)
    (RF : Regs i c t a cnt tm) (RK : KRegs i t cs O a Ex tm)
    (fc : Fresh cs c 5) (fn : Fresh cs cnt 5) (hOc : Avoid O [c, cnt]) (hEc : Avoid Ex [c, cnt])
    (p1 p2 : List IIns) (ins : IIns) (s : List Bool) (hk : nthS xs k = some (encP (p1 ++ ins :: p2) s))
    (ov : Option Bool) (x : Nat -> List Bool) (ht : x t = []) (ha : x a = trs p1.length) (hn : x cnt = [])
    (hm : x tm = []) (hz : forall m, m < 5 -> x (cs m) = []) (hO : x O = encOut ov) (hE : x Ex = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= (x i).length + bB p1 ins ov /\
      (y i).length <= lB p1 ins ov /\ IRuns xs q N o x E y /\ y Ex = trs (nextPc p1.length ov (some ins)) /\
      y a = [] /\ y O = [] /\ y tm = [] /\ y t = [] /\ y cnt = [] /\ (forall m, m < 5 -> y (cs m) = []) /\
      forall r, Avoid r [i, c, t, a, cnt, tm, O, Ex] -> Fresh cs r 5 -> y r = x r := by
  obtain ⟨N1, y1, b1, l1, R1, i1, a1, n1, m1, t1, k1⟩ :=
    Found.Pnp1060.ft_runL xs q o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT h.ft RF p1 p2 ins s hk x ht ha hn hm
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
  have yl : (y i).length <= lB p1 ins ov := by
    rw [yi]
    exact len_kind _ _ _ _ _ _ _ (Found.Pnp1016.iruns_len xs q _ _ _ _ _ R2 i) b2 l1 (Found.Pnp1060.ones_le_len _)
  refine ⟨_, y, ?_, yl, iruns_seq xs q _ _ o (X + 5) E x y3 y (iruns_seq xs q _ _ o X (X + 5) x y2 y3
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

end Found.Pnp1061

#print axioms Found.Pnp1061.len_kind
#print axioms Found.Pnp1061.body_runL
