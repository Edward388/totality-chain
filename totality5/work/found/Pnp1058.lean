/-
  T330 piece 1058. found/Pnp1058 -- one step of the pc check within a step bound (route (a)-2,
  route R1, the time count (viii): the head of Pnp879 (Pnp1051: 26 pc + 15 m + 31 steps plus 6 ones
  of the old log position less 6 of the new) and the body of Pnp882 (Pnp1056: the length of the
  program position plus bB p1 ins out), so one step of Pnp883 costs at most their sum).

  step_arith: the sum. step_runB: step_run with the bound (the program position i2 is kept by the
  head).
    * step_arith, step_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp883
import found.Pnp1051
import found.Pnp1056

namespace Found.Pnp1058

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp795 (encLog)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp834 (Dist)
open Found.Pnp849 (Fresh)
open Found.Pnp852 (Regs)
open Found.Pnp864 (encOut)
open Found.Pnp877 (KRegs)
open Found.Pnp879 (Avoid HeadAt)
open Found.Pnp882 (BodyAt)
open Found.Pnp883 (BodyOut StepAt)
open Found.Pnp1056 (bB)

theorem step_arith (N1 N2 a a2 o H X B : Nat) (h1 : N1 + 6 * a <= H + 6 * o) (h2 : N2 + 6 * a2 <= X + B) :
    N1 + N2 + 6 * a <= H + 6 * o + (X + B) := by
  have e : N1 + N2 + 6 * a = (N1 + 6 * a) + N2 := by lib_nat
  rw [e]
  exact Nat.add_le_add h1 (Nat.le_trans (Nat.le_add_right N2 _) h2)

theorem step_runB (xs : List (List Bool)) (q : List IIns)
    (o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1 : Nat)
    (k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (cs : Nat -> Nat) (X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 : Nat)
    (h : StepAt q o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1
      k2 i2 c2 cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs X
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2)
    (D : Dist c W s1 s2 s3 i t)
    (hR : Avoid R [i, t, c, W, s1, s2, s3]) (hE : Avoid Ex [c, W, s1, s2, s3, i, t, R, u, a])
    (hu : Avoid u [c, W, s1, s2, s3, i, t, R, a]) (ha : Avoid a [c, W, s1, s2, s3, i, t, R])
    (RF : Regs i2 c2 t a cnt tm) (RK : KRegs i2 t cs R a Ex tm)
    (fc : Fresh cs c2 5) (fn : Fresh cs cnt 5) (hOc : Avoid R [c2, cnt]) (hEc : Avoid Ex [c2, cnt])
    (bc : BodyOut i2 c2 t a cnt tm R Ex cs c) (bW : BodyOut i2 c2 t a cnt tm R Ex cs W)
    (b1 : BodyOut i2 c2 t a cnt tm R Ex cs s1) (b2 : BodyOut i2 c2 t a cnt tm R Ex cs s2)
    (b3 : BodyOut i2 c2 t a cnt tm R Ex cs s3) (bi : BodyOut i2 c2 t a cnt tm R Ex cs i)
    (bu : BodyOut i2 c2 t a cnt tm R Ex cs u)
    (hcnt : Avoid cnt [c, W, s1, s2, s3, i, t, R, Ex, u, a]) (htm : Avoid tm [c, W, s1, s2, s3, i, t, R, Ex, u, a])
    (hcs : forall m, m < 5 -> Avoid (cs m) [c, W, s1, s2, s3, i, t, R, Ex, u, a])
    (hi2 : Avoid i2 [c, W, s1, s2, s3, i, t, R, Ex, u, a])
    (w mm : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hw : w = (lg s).pc + mm) (hpc : (lg s).pc < w)
    (p1 p2 : List IIns) (ins : IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP (p1 ++ ins :: p2) sP))
    (hp : (lg s).pc = p1.length)
    (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (hc : x c = []) (hW : x W = trs w) (ht : x t = [])
    (h1 : x s1 = []) (h2 : x s2 = []) (h3 : x s3 = []) (hO : x R = []) (hEx : x Ex = trs (lg s).pc)
    (hu0 : x u = []) (ha0 : x a = []) (hn : x cnt = []) (hm : x tm = []) (hz : forall m, m < 5 -> x (cs m) = []) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y i) <= 26 * (lg s).pc + 15 * mm + 31 + 6 * ones (x i) + ((x i2).length + bB p1 ins (lg s).out) /\
      IRuns xs q N o x E2 y /\ binV (y i) = (s + 1) * (w + 2) /\
      y Ex = trs (nextPc (lg s).pc (lg s).out (some ins)) /\
      y W = trs w /\ y c = [] /\ y t = [] /\ y s1 = [] /\ y s2 = [] /\ y s3 = [] /\ y R = [] /\ y u = [] /\
      y a = [] /\ y cnt = [] /\ y tm = [] /\ (forall m, m < 5 -> y (cs m) = []) /\
      forall r, Avoid r [c, W, s1, s2, s3, i, t, R, Ex, u, a] -> Avoid r [i2, c2, t, a, cnt, tm, R, Ex] ->
        Fresh cs r 5 -> y r = x r := by
  obtain ⟨N1, y1, bN1, R1, i1, a1, O1, E1', s1', u1, W1, c1, t1, e2, e3, k1⟩ :=
    Found.Pnp1051.head_runB xs q o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E1 h.hd D hR hE hu ha w mm lg T s hk hs hw hpc
      x hx hc hW ht h1 h2 h3 hO hEx hu0 ha0
  rw [hp] at a1
  obtain ⟨N2, y, bN2, R2, yE, ya, yO, ym, yt, yn, yz, k2'⟩ := Found.Pnp1056.body_runB xs q E1 k2 i2 c2 t a cnt tm E0 X0 A B Pp Pq Pj Pr
    A' B' Pd' Pp' Pj' Pr' PdF PdT cs R Ex X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h.bd RF RK fc fn hOc hEc
    p1 p2 ins sP hk2 (lg s).out y1 t1 a1 (by rw [k1 cnt hcnt]; exact hn) (by rw [k1 tm htm]; exact hm)
    (fun m hm' => by rw [k1 (cs m) (hcs m hm')]; exact hz m hm') O1 E1'
  have kb : forall g, BodyOut i2 c2 t a cnt tm R Ex cs g -> y g = y1 g := fun g hg => k2' g hg.1 hg.2
  have yi : y i = y1 i := kb i bi
  rw [k1 i2 hi2] at bN2
  refine ⟨N1 + N2, y, by rw [yi]; exact step_arith _ _ _ _ _ _ _ _ bN1 bN2, iruns_seq xs q _ _ o E1 E2 x y1 y R1 R2, by rw [kb i bi]; exact i1, by rw [yE, hp],
    by rw [kb W bW]; exact W1, by rw [kb c bc]; exact c1, yt, by rw [kb s1 b1]; exact s1', by rw [kb s2 b2]; exact e2,
    by rw [kb s3 b3]; exact e3, yO, by rw [kb u bu]; exact u1, ya, yn, ym, yz, ?_⟩
  intro r hh hb fr
  rw [k2' r hb fr]
  exact k1 r hh

end Found.Pnp1058

#print axioms Found.Pnp1058.step_arith
#print axioms Found.Pnp1058.step_runB
