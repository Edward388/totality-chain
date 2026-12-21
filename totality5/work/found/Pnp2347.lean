/-
  T330 piece 2347. found/Pnp2347 -- the first half of the fetch: copying the counter and skipping to the instruction
  at the counter (cell 3, step (S0'): replay verifier).

  preP (52 instructions): COPY 27 -> 28, 29 (Pnp78), MVALL 29 -> 27 (Pnp2343), SKIPN with counter 28 from 20 onto 21
  (Pnp2342). frag_pre takes the front fragment of an appended program. fetch_pre: with 27 = 1^|p1|, 28 and 29 empty
  and 20 = cat p1 ++ c, the run reaches o + 52 in 7 |p1| + 2 + skN p1 steps with 20 = c, 21 = revApp (cat p1) (x 21),
  27 = 1^|p1| again, 28 and 29 empty, every other register kept (a closed form, checked with agree of Pnp2346).
    * frag_pre, preP, runs_N, mvall_after, skipn_after, fetch_pre.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2346
import lib.Semi

namespace Found.Pnp2347

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp78 (copyP)
open Found.Pnp2343 (mvallP)
open Found.Pnp2342 (cat loopP skN frag_mid nthI_app_left)
open Found.Pnp2344 (runs_pt mvall_cl skipn_cl)
open Found.Pnp2346 (memN AllAt memN_false agree rt len_rt copy_cl)

theorem frag_pre (prog : List Ins) (o : Nat) (A B : List Ins) (hf : Frag prog o (A ++ B)) : Frag prog o A :=
  fun i ins h => hf i ins (nthI_app_left B A i ins h)

def preP : List Ins := copyP 27 28 29 ++ ((mvallP 29 27).map (shift 7) ++ ((loopP 28 20 21).map (shift 12) ++ []))

theorem runs_N (prog : List Ins) (N M o : Nat) (x : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o x pc y) (e : N = M) : Runs prog M o x pc y := e ▸ h

theorem mvall_after (prog : List Ins) (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o x pc y) (A B : Nat) (hf : Frag prog pc (mvallP A B)) (hAB : Nat.beq A B = false) :
    Runs prog (N + (3 * (y A).length + 1)) o x (pc + 5) (upd (upd y A []) B (revApp (y A) (y B))) :=
  runs_seq prog N _ o pc _ x y _ h (mvall_cl prog pc A B hf hAB y)

theorem skipn_after (prog : List Ins) (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o x pc y) (K C D : Nat) (hf : Frag prog pc (loopP K C D)) (hCD : Nat.beq C D = false)
    (hKC : Nat.beq K C = false) (hKD : Nat.beq K D = false) (p1 : List Ins) (c : List Bool)
    (hk : y K = tr p1.length) (hc : y C = cat p1 ++ c) :
    Runs prog (N + skN p1) o x (pc + 40) (upd (upd (upd y C c) D (revApp (cat p1) (y D))) K []) :=
  runs_seq prog N _ o pc _ x y _ h (skipn_cl prog pc K C D hf hCD hKC hKD p1 c y hk hc)

theorem fetch_pre (prog : List Ins) (o : Nat) (hf : Frag prog o preP) (p1 : List Ins) (c : List Bool)
    (x : Nat -> List Bool) (h27 : x 27 = tr p1.length) (h28 : x 28 = []) (h29 : x 29 = []) (h20 : x 20 = cat p1 ++ c) :
    Runs prog (7 * p1.length + 2 + skN p1) o x (o + 52)
      (upd (upd (upd (upd (upd x 20 c) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 []) := by
  have hfc : Frag prog o (copyP 27 28 29) := frag_pre prog o _ _ hf
  have hfm : Frag prog (o + 7) (mvallP 29 27) := frag_mid prog o (copyP 27 28 29) (mvallP 29 27) _ hf
  have hfl : Frag prog (o + 12) (loopP 28 20 21) :=
    frag_mid prog o (copyP 27 28 29 ++ (mvallP 29 27).map (shift 7)) (loopP 28 20 21) [] hf
  have s1 := copy_cl prog o 27 28 29 hfc rfl rfl rfl x
  have s2 := mvall_after prog _ o x _ _ s1 29 27 hfm rfl
  have s := skipn_after prog _ o x _ _ s2 28 20 21 hfl rfl rfl rfl p1 c
    (by show revApp (x 27) (x 28) = tr p1.length; rw [h27, h28, rt]) h20
  have s' := runs_N _ _ (7 * p1.length + 2 + skN p1) _ _ _ _ s (by
    show 4 * (x 27).length + 1 + (3 * (revApp (x 27) (x 29)).length + 1) + skN p1 = 7 * p1.length + 2 + skN p1
    rw [h27, h29, len_rt, tr_len]
    lib_nat)
  refine runs_pt _ _ _ _ _ _ _ s' (agree _ _ [20, 21, 27, 28, 29] ?_ ?_)
  · refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro rfl (And.intro rfl trivial))))
    show revApp (revApp (x 27) (x 29)) [] = tr p1.length
    rw [h27, h29, rt, rt]
  · intro i hi
    have m1 := memN_false i 20 _ hi
    have m2 := memN_false i 21 _ m1.2
    have m3 := memN_false i 27 _ m2.2
    have m4 := memN_false i 28 _ m3.2
    have m5 := memN_false i 29 _ m4.2
    unfold upd
    rw [m1.1, m2.1, m3.1, m4.1, m5.1]
    rfl

end Found.Pnp2347
#print axioms Found.Pnp2347.frag_pre
#print axioms Found.Pnp2347.preP
#print axioms Found.Pnp2347.runs_N
#print axioms Found.Pnp2347.mvall_after
#print axioms Found.Pnp2347.skipn_after
#print axioms Found.Pnp2347.fetch_pre
