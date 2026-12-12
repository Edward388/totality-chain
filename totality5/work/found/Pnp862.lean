/-
  T330 piece 862. found/Pnp862 -- fetching from the start of the program string (route (a)-2,
  route R1: the streaming check keeps a separate position register for the program string, empties
  it (binary 0) and fetches the instruction at the pc of the current record).

  RFetchAt: the emptying loop of Pnp861 on the position register i at o (exit o + 1) and the fetch
  of Pnp852 at o + 1. If string k is encP (p1 ++ p2) s and the pc register holds |p1| ones with cnt,
  tm and t empty, the run reaches E with the position at codeL p1 (the start of instruction |p1|),
  the pc register unchanged, cnt, tm and t empty and the other registers kept; steps plus
  6 ones (y i) are at most |x i| + 7 |p1| + costP p1 + 4 (rfetch_run).
    * RFetchAt; rfetch_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp852
import found.Pnp861

namespace Found.Pnp862

open Found.Pnp20 (upd)
open Found.Pnp774 (IIns binV)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp847 (codeL costP)
open Found.Pnp852 (FetchAt Regs fetch_run)
open Found.Pnp861 (ClrAt clr_run)

structure RFetchAt (q : List IIns) (o k i c t a cnt tm E X A B Pp Pq Pj Pr : Nat) : Prop where
  cl : ClrAt q o i (o + 1)
  fe : FetchAt q (o + 1) k i c t a cnt tm E X A B Pp Pq Pj Pr

theorem rfetch_run (xs : List (List Bool)) (q : List IIns) (o k i c t a cnt tm E X A B Pp Pq Pj Pr : Nat)
    (h : RFetchAt q o k i c t a cnt tm E X A B Pp Pq Pj Pr) (R : Regs i c t a cnt tm)
    (p1 p2 : List IIns) (s : List Bool) (hk : nthS xs k = some (encP (p1 ++ p2) s))
    (x : Nat -> List Bool) (ht : x t = []) (ha : x a = trs p1.length) (hn : x cnt = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= (x i).length + 7 * p1.length + costP p1 + 4 /\
      IRuns xs q N o x E y /\ binV (y i) = codeL p1 /\ y a = trs p1.length /\ y cnt = [] /\ y tm = [] /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> Nat.beq r a = false ->
        Nat.beq r cnt = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨y1, R1, i1, k1⟩ := clr_run xs q o i (o + 1) h.cl (x i) x rfl
  have hk' : nthS xs k = some ([] ++ encP (p1 ++ p2) s) := hk
  obtain ⟨N2, y, b2, R2, i2, a2, n2, m2, t2, k2⟩ := fetch_run xs q (o + 1) k i c t a cnt tm E X A B Pp Pq Pj Pr h.fe R p1 p2 s []
    hk' y1 (by rw [i1]; rfl) (by rw [k1 t (beq_symm i t R.it)]; exact ht)
    (by rw [k1 a R.ai]; exact ha) (by rw [k1 cnt R.ni]; exact hn) (by rw [k1 tm R.mi]; exact hm)
  have o1 : ones (y1 i) = 0 := by rw [i1]; rfl
  refine ⟨(x i).length + 1 + N2, y, ?_, iruns_seq xs q _ _ o (o + 1) E x y1 y R1 R2, by rw [i2]; exact Nat.zero_add _,
    by rw [a2], n2, m2, t2, ?_⟩
  · rw [o1, Nat.mul_zero, Nat.add_zero] at b2
    have e : (x i).length + 1 + N2 + 6 * ones (y i) = (x i).length + 1 + (N2 + 6 * ones (y i)) := by lib_nat
    have e2 : (x i).length + 7 * p1.length + costP p1 + 4 = (x i).length + 1 + (7 * p1.length + costP p1 + 3) := by lib_nat
    rw [e, e2]
    exact Nat.add_le_add_left b2 _
  · intro r ri rc rt ra rn rm
    rw [k2 r ri rc rt ra rn rm]
    exact k1 r ri

end Found.Pnp862

#print axioms Found.Pnp862.rfetch_run
