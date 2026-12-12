/-
  T330 piece 879. found/Pnp879 -- the head of one step of the streaming check (route (a)-2, route
  R1: read record s into registers, Pnp870, and compare its pc with the expected pc left by the
  previous step, Pnp868; on success the pc is handed to the pc register a).

  Avoid r l: register r is none of the registers in l. HeadAt: the record read of Pnp870 at o
  (exit X1, pc onto s1, output onto O) and the pc test of Pnp868 at X1 (Ex against s1, spares u and
  a, exit E on success). If Ex holds the pc of record s and s1, O, u, a are empty, the run reaches
  E with the position at record s + 1, a = pc ones, O = encOut of the output of record s, Ex, s1,
  u empty and every register outside the named ones kept (head_run).
    * Avoid, HeadAt; head_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp870
import found.Pnp868

namespace Found.Pnp879

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp834 (Dist)
open Found.Pnp864 (encOut)
open Found.Pnp868 (AdvAt adv_run)
open Found.Pnp870 (ReadRAt readR_run)

def Avoid (r : Nat) : List Nat -> Prop
  | [] => True
  | a :: l => Nat.beq r a = false /\ Avoid r l

structure HeadAt (q : List IIns) (o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E : Nat) : Prop where
  rd : ReadRAt q o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1
  ad : AdvAt q X1 Ex s1 u a yes no E

theorem head_run (xs : List (List Bool)) (q : List IIns) (o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E : Nat)
    (h : HeadAt q o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E) (D : Dist c W s1 s2 s3 i t)
    (hR : Avoid R [i, t, c, W, s1, s2, s3]) (hE : Avoid Ex [c, W, s1, s2, s3, i, t, R, u, a])
    (hu : Avoid u [c, W, s1, s2, s3, i, t, R, a]) (ha : Avoid a [c, W, s1, s2, s3, i, t, R])
    (w m : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hw : w = (lg s).pc + m) (hpc : (lg s).pc < w)
    (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (hc : x c = []) (hW : x W = trs w) (ht : x t = [])
    (h1 : x s1 = []) (h2 : x s2 = []) (h3 : x s3 = []) (hO : x R = []) (hEx : x Ex = trs (lg s).pc)
    (hu0 : x u = []) (ha0 : x a = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x E y /\ binV (y i) = (s + 1) * (w + 2) /\
      y a = trs (lg s).pc /\ y R = encOut (lg s).out /\ y Ex = [] /\ y s1 = [] /\ y u = [] /\
      y W = trs w /\ y c = [] /\ y t = [] /\ y s2 = [] /\ y s3 = [] /\
      forall r, Avoid r [c, W, s1, s2, s3, i, t, R, Ex, u, a] -> y r = x r := by
  obtain ⟨N1, y1, _, R1, i1, a1, O1, W1, c1, t1, e2, e3, k1⟩ :=
    readR_run xs q o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 h.rd D hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2.1
      hR.2.2.2.2.2.1 hR.2.2.2.2.2.2.1 w m lg T s hk hs hw hpc x hx hc hW ht h2 h3
  have kE : y1 Ex = x Ex := k1 Ex hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
  have ku : y1 u = x u := k1 u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2.1 hu.2.2.2.2.2.2.1 hu.2.2.2.2.2.2.2.1
  have ka : y1 a = x a := k1 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1
  rw [h1, Found.Pnp785.app_nil'] at a1
  rw [hO, Found.Pnp785.app_nil'] at O1
  -- adv: c = Ex, W = s1, spares u, a
  have hEs1 : Nat.beq Ex s1 = false := hE.2.2.1
  have hEu : Nat.beq Ex u = false := hE.2.2.2.2.2.2.2.2.1
  have hEa : Nat.beq Ex a = false := hE.2.2.2.2.2.2.2.2.2.1
  have hs1u : Nat.beq s1 u = false := beq_symm _ _ hu.2.2.1
  have hs1a : Nat.beq s1 a = false := beq_symm _ _ ha.2.2.1
  have hua : Nat.beq u a = false := hu.2.2.2.2.2.2.2.2.1
  obtain ⟨y, R2, yE, ys1, yu, ya, k2⟩ := adv_run xs q X1 Ex s1 u a yes no E h.ad hEs1 hEu hEa hs1u hs1a hua (lg s).pc y1
    (by rw [kE]; exact hEx) a1 (by rw [ku]; exact hu0) (by rw [ka]; exact ha0)
  have kk : forall r, Nat.beq r Ex = false -> Nat.beq r s1 = false -> Nat.beq r u = false -> Nat.beq r a = false ->
      y r = y1 r := k2
  have avoid4 : forall r, Avoid Ex [r] -> Avoid u [r] -> Avoid a [r] -> Nat.beq r s1 = false -> y r = y1 r :=
    fun r e1 e2 e3 e4 => kk r (beq_symm _ _ e1.1) e4 (beq_symm _ _ e2.1) (beq_symm _ _ e3.1)
  refine ⟨N1 + _, y, iruns_seq xs q _ _ o X1 E x y1 y R1 R2, ?_, ya, ?_, yE, ys1, yu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [avoid4 i ⟨hE.2.2.2.2.2.1, trivial⟩ ⟨hu.2.2.2.2.2.1, trivial⟩ ⟨ha.2.2.2.2.2.1, trivial⟩ D.i1]; exact i1
  · rw [avoid4 R ⟨hE.2.2.2.2.2.2.2.1, trivial⟩ ⟨hu.2.2.2.2.2.2.2.1, trivial⟩ ⟨ha.2.2.2.2.2.2.2.1, trivial⟩ hR.2.2.2.2.1]
    exact O1
  · rw [avoid4 W ⟨hE.2.1, trivial⟩ ⟨hu.2.1, trivial⟩ ⟨ha.2.1, trivial⟩ D.W1]; exact W1
  · rw [avoid4 c ⟨hE.1, trivial⟩ ⟨hu.1, trivial⟩ ⟨ha.1, trivial⟩ D.c1]; exact c1
  · rw [avoid4 t ⟨hE.2.2.2.2.2.2.1, trivial⟩ ⟨hu.2.2.2.2.2.2.1, trivial⟩ ⟨ha.2.2.2.2.2.2.1, trivial⟩ D.t1]
    exact t1
  · rw [avoid4 s2 ⟨hE.2.2.2.1, trivial⟩ ⟨hu.2.2.2.1, trivial⟩ ⟨ha.2.2.2.1, trivial⟩ (beq_symm _ _ D.e12)]; exact e2
  · rw [avoid4 s3 ⟨hE.2.2.2.2.1, trivial⟩ ⟨hu.2.2.2.2.1, trivial⟩ ⟨ha.2.2.2.2.1, trivial⟩ (beq_symm _ _ D.s13)]; exact e3
  · intro r hr
    rw [kk r hr.2.2.2.2.2.2.2.2.1 hr.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.1]
    exact k1 r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1

end Found.Pnp879

#print axioms Found.Pnp879.head_run
