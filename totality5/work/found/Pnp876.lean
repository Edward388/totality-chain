/-
  T330 piece 876. found/Pnp876 -- fetching the instruction at the pc and branching on its kind
  (route (a)-2, route R1: the fetch from the start of the program string, Pnp862, followed by the
  kind branch, Pnp859).

  The code of p1 ++ p2 is a prefix of length codeL p1 followed by the code of p2 (encP_app).
  FTAt: the fetch of Pnp862 at o (exit E) and the kind branch of Pnp859 at E. If string k is
  encP (p1 ++ ins :: p2) s and the pc register a holds |p1| ones with cnt, tm and t empty, the run
  reaches the exit tagX ... ins of the kind of ins with the position at codeL p1 + |hdrB ins|
  (the first field of ins), a unchanged, cnt, tm, t empty and the other registers kept; steps plus
  6 ones (y i) are at most |x i| + 7 |p1| + costP p1 + 34 (ft_run).
    * encP_app, FTAt; ft_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp862
import found.Pnp859

namespace Found.Pnp876

open Found.Pnp774 (IIns binV)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp844 (hdrB)
open Found.Pnp847 (codeL costP encP_cons)
open Found.Pnp852 (Regs)
open Found.Pnp859 (TagAt tagX tag_run)
open Found.Pnp862 (RFetchAt rfetch_run)

theorem encP_app (p2 : List IIns) (s : List Bool) : forall p1 : List IIns,
    Exists fun c : List Bool => encP (p1 ++ p2) s = c ++ encP p2 s /\ c.length = codeL p1
  | [] => ⟨[], rfl, rfl⟩
  | i :: p1 => by
    obtain ⟨c, hc, hl⟩ := encP_app p2 s p1
    have e := encP_cons [] s i (p1 ++ p2)
    refine ⟨(true :: (Found.Pnp844.hdrB i ++ Found.Pnp843.unAs (Found.Pnp844.flds i) [])) ++ c, ?_, ?_⟩
    · show [] ++ encP (i :: (p1 ++ p2)) s = _
      rw [e.2.1, hc, ← Found.Owf140.app_assoc']
      rfl
    · rw [Found.Pnp763.len_app', hl]
      have e3 : (true :: (hdrB i ++ Found.Pnp843.unAs (Found.Pnp844.flds i) [])).length =
          1 + (hdrB i).length + Found.Pnp843.lenF (Found.Pnp844.flds i) := (e.2.2).trans (Nat.zero_add _)
      show _ = 1 + (hdrB i).length + Found.Pnp843.lenF (Found.Pnp844.flds i) + codeL p1
      rw [e3]

structure FTAt (q : List IIns) (o k i c t a cnt tm E X A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat) : Prop where
  fe : RFetchAt q o k i c t a cnt tm E X A B Pp Pq Pj Pr
  tg : TagAt q E k i t A' B' Pd' Pp' Pj' Pr' PdF PdT

theorem ft_run (xs : List (List Bool)) (q : List IIns)
    (o k i c t a cnt tm E X A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (h : FTAt q o k i c t a cnt tm E X A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT) (R : Regs i c t a cnt tm)
    (p1 p2 : List IIns) (ins : IIns) (s : List Bool) (hk : nthS xs k = some (encP (p1 ++ ins :: p2) s))
    (x : Nat -> List Bool) (ht : x t = []) (ha : x a = trs p1.length) (hn : x cnt = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= (x i).length + 7 * p1.length + costP p1 + 34 /\
      IRuns xs q N o x (tagX Pp' Pj' Pr' PdF PdT ins) y /\ binV (y i) = codeL p1 + (hdrB ins).length /\
      y a = trs p1.length /\ y cnt = [] /\ y tm = [] /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> Nat.beq r a = false ->
        Nat.beq r cnt = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, a1, n1, m1, t1, k1⟩ :=
    rfetch_run xs q o k i c t a cnt tm E X A B Pp Pq Pj Pr h.fe R p1 (ins :: p2) s hk x ht ha hn hm
  obtain ⟨cd, hc, hl⟩ := encP_app (ins :: p2) s p1
  rw [hc] at hk
  obtain ⟨N2, y, b2, R2, i2, t2, k2⟩ := tag_run xs q E k i t A' B' Pd' Pp' Pj' Pr' PdF PdT h.tg R.it ins p2 s cd hk y1
    (by rw [i1, hl]) t1
  refine ⟨N1 + N2, y, ?_, iruns_seq xs q _ _ o E _ x y1 y R1 R2, by rw [i2, hl], ?_, ?_, ?_, t2, ?_⟩
  · have s' := Nat.add_le_add b1 b2
    have e1 : N1 + 6 * ones (y1 i) + (N2 + 6 * ones (y i)) = N1 + N2 + 6 * ones (y i) + 6 * ones (y1 i) := by lib_nat
    have e2 : (x i).length + 7 * p1.length + costP p1 + 4 + (30 + 6 * ones (y1 i)) =
        (x i).length + 7 * p1.length + costP p1 + 34 + 6 * ones (y1 i) := by lib_nat
    rw [e1, e2] at s'
    exact Found.Pnp834.le_cancel_r _ _ _ s'
  · rw [k2 a R.ai R.aT]; exact a1
  · rw [k2 cnt R.ni R.nt]; exact n1
  · rw [k2 tm R.mi R.mt]; exact m1
  · intro r ri rc rt ra rn rm
    rw [k2 r ri rt]
    exact k1 r ri rc rt ra rn rm

end Found.Pnp876

#print axioms Found.Pnp876.encP_app
#print axioms Found.Pnp876.ft_run
