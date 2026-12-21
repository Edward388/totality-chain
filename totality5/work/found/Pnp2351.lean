/-
  T330 piece 2351. found/Pnp2351 -- setting the counter from a target field (cell 3, step (S0'): replay verifier).

  After READI a target field (registers 23, 24, 25 for the empty, zero and one exits of a pop, 23 for a jump) holds
  false :: 1^l. SETPC F (11 instructions): empty the counter 27, drop the leading false of F, move the 1^l of F onto 27
  (MVALL), empty 23, 24, 25 and leave by xd. set_run23, set_run24, set_run25: the run takes
  |x 27| + 3 l + (the lengths of the other two fields) + 7 steps and ends with 27 = 1^l, 23, 24, 25 empty and every
  other register kept.
    * setP, set_run23, set_run24, set_run25.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2350
import lib.Semi

namespace Found.Pnp2351

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp)
open Found.Pnp21 (shift Frag Runs)
open Found.Pnp23 (tr tr_len)
open Found.Pnp2343 (mvallP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2344 (runs_pt)
open Found.Pnp2345 (pop_after jmp_after runs0)
open Found.Pnp2346 (memN memN_false agree rt)
open Found.Pnp2347 (runs_N mvall_after)
open Found.Pnp2349 (clr_after frag1)

def setP (F xr xd : Nat) : List Ins :=
  [.pop 27 1 0 0, .pop F xr 2 xr] ++ ((mvallP F 27).map (shift 2) ++ [.pop 23 8 7 7, .pop 24 9 8 8, .pop 25 10 9 9, .jmp xd])

theorem set_run23 (prog : List Ins) (o xr xd : Nat) (hf : Frag prog o (setP 23 xr xd)) (l : Nat)
    (x : Nat -> List Bool) (hF : x 23 = false :: tr l) :
    Runs prog ((x 27).length + 3 * l + (x 24).length + (x 25).length + 7) o x (o + xd)
      (upd (upd (upd (upd (upd x 27 []) 23 []) 27 (tr l)) 24 []) 25 []) := by
  have s0 := clr_after prog 0 o x o x (runs0 prog o x) 27 (frag1 prog o _ (hf 0 _ rfl))
  have h1 : upd x 27 [] 23 = false :: tr l := hF
  have s1 := pop_after prog _ o x _ _ s0 23 _ _ _ (hf 1 _ rfl) false (tr l) h1
  have s2 := mvall_after prog _ o x _ _ s1 23 27 (frag_mid prog o [.pop 27 1 0 0, .pop 23 xr 2 xr] (mvallP 23 27) _ hf) rfl
  have s3 := clr_after prog _ o x _ _ s2 23 (frag1 prog (o + 7) _ (hf 7 _ rfl))
  have s4 := clr_after prog _ o x _ _ s3 24 (frag1 prog (o + 8) _ (hf 8 _ rfl))
  have s5 := clr_after prog _ o x _ _ s4 25 (frag1 prog (o + 9) _ (hf 9 _ rfl))
  have s6 := jmp_after prog _ o x _ _ s5 (o + xd) (hf 10 _ rfl)
  refine runs_pt prog _ o x _ _ _ (runs_N _ _ _ _ _ _ _ s6 ?_) (agree _ _ [23, 24, 25, 27] ?_ ?_)
  · show 0 + ((x 27).length + 1) + 1 + (3 * (tr l).length + 1) + ((upd (upd (upd x 27 []) 23 []) 27 (revApp (tr l) []) 23).length + 1) +
      ((upd (upd (upd x 27 []) 23 []) 27 (revApp (tr l) []) 24).length + 1) + ((upd (upd (upd x 27 []) 23 []) 27 (revApp (tr l) []) 25).length + 1) + 1 =
      (x 27).length + 3 * l + (x 24).length + (x 25).length + 7
    have q24 : upd (upd (upd x 27 []) 23 []) 27 (revApp (tr l) []) 24 = x 24 := rfl
    have q25 : upd (upd (upd x 27 []) 23 []) 27 (revApp (tr l) []) 25 = x 25 := rfl
    have q23 : upd (upd (upd x 27 []) 23 []) 27 (revApp (tr l) []) 23 = [] := rfl
    rw [q24, q25, q23, tr_len]
    show 0 + ((x 27).length + 1) + 1 + (3 * l + 1) + (0 + 1) + ((x 24).length + 1) + ((x 25).length + 1) + 1 = _
    lib_nat
  · refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ trivial)))
    exact rt l
  · intro i hi
    have m1 := memN_false i 23 _ hi
    have m2 := memN_false i 24 _ m1.2
    have m3 := memN_false i 25 _ m2.2
    have m4 := memN_false i 27 _ m3.2
    unfold upd
    rw [m1.1, m2.1, m3.1, m4.1]
    rfl

theorem set_run24 (prog : List Ins) (o xr xd : Nat) (hf : Frag prog o (setP 24 xr xd)) (l : Nat)
    (x : Nat -> List Bool) (hF : x 24 = false :: tr l) :
    Runs prog ((x 27).length + 3 * l + (x 23).length + (x 25).length + 7) o x (o + xd)
      (upd (upd (upd (upd (upd x 27 []) 24 []) 27 (tr l)) 23 []) 25 []) := by
  have s0 := clr_after prog 0 o x o x (runs0 prog o x) 27 (frag1 prog o _ (hf 0 _ rfl))
  have h1 : upd x 27 [] 24 = false :: tr l := hF
  have s1 := pop_after prog _ o x _ _ s0 24 _ _ _ (hf 1 _ rfl) false (tr l) h1
  have s2 := mvall_after prog _ o x _ _ s1 24 27 (frag_mid prog o [.pop 27 1 0 0, .pop 24 xr 2 xr] (mvallP 24 27) _ hf) rfl
  have s3 := clr_after prog _ o x _ _ s2 23 (frag1 prog (o + 7) _ (hf 7 _ rfl))
  have s4 := clr_after prog _ o x _ _ s3 24 (frag1 prog (o + 8) _ (hf 8 _ rfl))
  have s5 := clr_after prog _ o x _ _ s4 25 (frag1 prog (o + 9) _ (hf 9 _ rfl))
  have s6 := jmp_after prog _ o x _ _ s5 (o + xd) (hf 10 _ rfl)
  refine runs_pt prog _ o x _ _ _ (runs_N _ _ _ _ _ _ _ s6 ?_) (agree _ _ [23, 24, 25, 27] ?_ ?_)
  · show 0 + ((x 27).length + 1) + 1 + (3 * (tr l).length + 1) + ((upd (upd (upd x 27 []) 24 []) 27 (revApp (tr l) []) 23).length + 1) +
      ((upd (upd (upd x 27 []) 24 []) 27 (revApp (tr l) []) 24).length + 1) + ((upd (upd (upd x 27 []) 24 []) 27 (revApp (tr l) []) 25).length + 1) + 1 =
      (x 27).length + 3 * l + (x 23).length + (x 25).length + 7
    have q23 : upd (upd (upd x 27 []) 24 []) 27 (revApp (tr l) []) 23 = x 23 := rfl
    have q25 : upd (upd (upd x 27 []) 24 []) 27 (revApp (tr l) []) 25 = x 25 := rfl
    have q24 : upd (upd (upd x 27 []) 24 []) 27 (revApp (tr l) []) 24 = [] := rfl
    rw [q23, q25, q24, tr_len]
    show 0 + ((x 27).length + 1) + 1 + (3 * l + 1) + ((x 23).length + 1) + (0 + 1) + ((x 25).length + 1) + 1 = _
    lib_nat
  · refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ trivial)))
    exact rt l
  · intro i hi
    have m1 := memN_false i 23 _ hi
    have m2 := memN_false i 24 _ m1.2
    have m3 := memN_false i 25 _ m2.2
    have m4 := memN_false i 27 _ m3.2
    unfold upd
    rw [m1.1, m2.1, m3.1, m4.1]
    rfl

theorem set_run25 (prog : List Ins) (o xr xd : Nat) (hf : Frag prog o (setP 25 xr xd)) (l : Nat)
    (x : Nat -> List Bool) (hF : x 25 = false :: tr l) :
    Runs prog ((x 27).length + 3 * l + (x 23).length + (x 24).length + 7) o x (o + xd)
      (upd (upd (upd (upd (upd x 27 []) 25 []) 27 (tr l)) 23 []) 24 []) := by
  have s0 := clr_after prog 0 o x o x (runs0 prog o x) 27 (frag1 prog o _ (hf 0 _ rfl))
  have h1 : upd x 27 [] 25 = false :: tr l := hF
  have s1 := pop_after prog _ o x _ _ s0 25 _ _ _ (hf 1 _ rfl) false (tr l) h1
  have s2 := mvall_after prog _ o x _ _ s1 25 27 (frag_mid prog o [.pop 27 1 0 0, .pop 25 xr 2 xr] (mvallP 25 27) _ hf) rfl
  have s3 := clr_after prog _ o x _ _ s2 23 (frag1 prog (o + 7) _ (hf 7 _ rfl))
  have s4 := clr_after prog _ o x _ _ s3 24 (frag1 prog (o + 8) _ (hf 8 _ rfl))
  have s5 := clr_after prog _ o x _ _ s4 25 (frag1 prog (o + 9) _ (hf 9 _ rfl))
  have s6 := jmp_after prog _ o x _ _ s5 (o + xd) (hf 10 _ rfl)
  refine runs_pt prog _ o x _ _ _ (runs_N _ _ _ _ _ _ _ s6 ?_) (agree _ _ [23, 24, 25, 27] ?_ ?_)
  · show 0 + ((x 27).length + 1) + 1 + (3 * (tr l).length + 1) + ((upd (upd (upd x 27 []) 25 []) 27 (revApp (tr l) []) 23).length + 1) +
      ((upd (upd (upd x 27 []) 25 []) 27 (revApp (tr l) []) 24).length + 1) + ((upd (upd (upd x 27 []) 25 []) 27 (revApp (tr l) []) 25).length + 1) + 1 =
      (x 27).length + 3 * l + (x 23).length + (x 24).length + 7
    have q23 : upd (upd (upd x 27 []) 25 []) 27 (revApp (tr l) []) 23 = x 23 := rfl
    have q24 : upd (upd (upd x 27 []) 25 []) 27 (revApp (tr l) []) 24 = x 24 := rfl
    have q25 : upd (upd (upd x 27 []) 25 []) 27 (revApp (tr l) []) 25 = [] := rfl
    rw [q23, q24, q25, tr_len]
    show 0 + ((x 27).length + 1) + 1 + (3 * l + 1) + ((x 23).length + 1) + ((x 24).length + 1) + (0 + 1) + 1 = _
    lib_nat
  · refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ trivial)))
    exact rt l
  · intro i hi
    have m1 := memN_false i 23 _ hi
    have m2 := memN_false i 24 _ m1.2
    have m3 := memN_false i 25 _ m2.2
    have m4 := memN_false i 27 _ m3.2
    unfold upd
    rw [m1.1, m2.1, m3.1, m4.1]
    rfl

end Found.Pnp2351
#print axioms Found.Pnp2351.setP
#print axioms Found.Pnp2351.set_run23
#print axioms Found.Pnp2351.set_run24
#print axioms Found.Pnp2351.set_run25
