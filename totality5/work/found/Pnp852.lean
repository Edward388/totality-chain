/-
  T330 piece 852. found/Pnp852 -- fetching the instruction at the pc (route (a)-2, route R1: copy
  the unary pc and walk the program code past that many instructions).

  FetchAt: the copy of Pnp850 at o (pc register a into the counter cnt, spare tm; exit o + 7) and
  the skip loop of Pnp847 at o + 7 with exit E. If string k is pre ++ encP (p1 ++ p2) s, the pc
  register holds |p1| ones, cnt and tm are empty and the position is at |pre|, the run reaches E
  with the position at |pre| + codeL p1 (the start of instruction |p1|), the pc register again
  |p1| ones, cnt and tm empty and the other registers kept; steps plus 6 ones (y i) are at most
  7 |p1| + costP p1 + 3 + 6 ones (x i) (fetch_run).
    * FetchAt, Regs; fetch_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp847
import found.Pnp850

namespace Found.Pnp852

open Found.Pnp774 (IIns binV)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp847 (SkipsAt skips_run codeL costP)
open Found.Pnp850 (DupAt dup_run)

structure FetchAt (q : List IIns) (o k i c t a cnt tm E X A B Pp Pq Pj Pr : Nat) : Prop where
  dp : DupAt q o a cnt tm
  sk : SkipsAt q (o + 7) k i c t cnt E X A B Pp Pq Pj Pr

/-- The registers i, c, t, a, cnt, tm are pairwise distinct. -/
structure Regs (i c t a cnt tm : Nat) : Prop where
  ic : Nat.beq i c = false
  tc : Nat.beq t c = false
  it : Nat.beq i t = false
  ni : Nat.beq cnt i = false
  nc : Nat.beq cnt c = false
  nt : Nat.beq cnt t = false
  an : Nat.beq a cnt = false
  am : Nat.beq a tm = false
  nm : Nat.beq cnt tm = false
  ai : Nat.beq a i = false
  ac : Nat.beq a c = false
  aT : Nat.beq a t = false
  mi : Nat.beq tm i = false
  mc : Nat.beq tm c = false
  mt : Nat.beq tm t = false

theorem fetch_run (xs : List (List Bool)) (q : List IIns) (o k i c t a cnt tm E X A B Pp Pq Pj Pr : Nat)
    (h : FetchAt q o k i c t a cnt tm E X A B Pp Pq Pj Pr) (R : Regs i c t a cnt tm)
    (p1 p2 : List IIns) (s pre : List Bool) (hk : nthS xs k = some (pre ++ encP (p1 ++ p2) s))
    (x : Nat -> List Bool) (hx : binV (x i) = pre.length) (ht : x t = []) (ha : x a = trs p1.length)
    (hn : x cnt = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 7 * p1.length + costP p1 + 3 + 6 * ones (x i) /\
      IRuns xs q N o x E y /\ binV (y i) = pre.length + codeL p1 /\ y a = trs p1.length /\ y cnt = [] /\
      y tm = [] /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> Nat.beq r a = false ->
        Nat.beq r cnt = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨y1, R1, a1, n1, m1, k1⟩ := dup_run xs q o a cnt tm h.dp R.an R.am R.nm p1.length x ha hm
  have y1i : y1 i = x i := k1 i (beq_symm a i R.ai) (beq_symm cnt i R.ni) (beq_symm tm i R.mi)
  have y1t : y1 t = [] := (k1 t (beq_symm a t R.aT) (beq_symm cnt t R.nt) (beq_symm tm t R.mt)).trans ht
  have n1' : y1 cnt = trs p1.length := by rw [n1, hn, Found.Pnp785.app_nil']
  obtain ⟨N2, y, b2, R2, i2, t2, c2, k2⟩ := skips_run xs q (o + 7) k i c t cnt E X A B Pp Pq Pj Pr h.sk R.ic R.tc R.it
    R.ni R.nc R.nt p2 s p1 pre y1 hk (by rw [y1i]; exact hx) y1t n1'
  refine ⟨7 * p1.length + 2 + N2, y, ?_, iruns_seq xs q _ _ o (o + 7) E x y1 y R1 R2, i2, ?_, c2, ?_, t2, ?_⟩
  · rw [y1i] at b2
    have e : 7 * p1.length + 2 + N2 + 6 * ones (y i) = 7 * p1.length + 2 + (N2 + 6 * ones (y i)) := by lib_nat
    have e2 : 7 * p1.length + costP p1 + 3 + 6 * ones (x i) = 7 * p1.length + 2 + (costP p1 + 1 + 6 * ones (x i)) := by
      lib_nat
    rw [e, e2]
    exact Nat.add_le_add_left b2 _
  · rw [k2 a R.ai R.ac R.aT R.an, a1]
  · rw [k2 tm R.mi R.mc R.mt (beq_symm cnt tm R.nm), m1]
  · intro r ri rc rt ra rn rm
    rw [k2 r ri rc rt rn]
    exact k1 r ra rn rm

end Found.Pnp852

#print axioms Found.Pnp852.fetch_run
