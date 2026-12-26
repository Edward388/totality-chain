/-
  T330 piece 2882. found/Pnp2882 -- cell 3, step C2b-3e-7: moving raw bits inside, and placing a piece in the middle.
  mv_run is Pnp20.move (pop each bit of r and push it onto s, so s receives the bits reversed) as a run that stays
  inside: 3 |l| + 1 steps, exit 5. shiftL o P shifts every jump target of P by o; a program A ++ shiftL |A| P ++ C
  holds P at offset |A| (frag_mid), so pieces laid one after another in a list are fragments of the whole.
    * mv_run, shiftL, nthI_map, nthI_app_l, nthI_app_r, frag_mid.
  CIC dependence: none.
-/
import found.Pnp2879
namespace Found.Pnp2882
set_option autoImplicit false
open Found.Pnp20 (Ins nthI upd revApp upd_same upd_other move)
open Found.Pnp21 (shift Frag)
open Found.Pnp2869 (ne_sym)
open Found.Pnp2879 (RunsI runsI_seq run1I_pop1 run1I_pop0 run1I_popE run1I_push run1I_jmp)

theorem mv_run (r s : Nat) (hrs : Nat.beq r s = false) : forall (l m : List Bool) (x : Nat -> List Bool),
    x r = l -> x s = m ->
    Exists fun y : Nat -> List Bool => RunsI (move r s) (3 * l.length + 1) 0 x 5 y /\ y r = [] /\
      y s = revApp l m /\ (forall i, Nat.beq i r = false -> Nat.beq i s = false -> y i = x i)
  | [], m, x, hr, hs => ⟨x, run1I_popE (move r s) 0 r 5 1 3 rfl x hr, hr, hs, fun _ _ _ => rfl⟩
  | b :: l, m, x, hr, hs => by
    let x1 := upd x r l
    let x2 := upd x1 s (b :: x1 s)
    have pre : RunsI (move r s) 3 0 x 0 x2 := by
      cases b with
      | false =>
        have s1 := run1I_pop0 (move r s) 0 r 5 1 3 rfl x l hr
        have s2 := run1I_push (move r s) 1 s false rfl x1
        have s3 := run1I_jmp (move r s) 2 0 rfl x2
        exact runsI_seq _ 2 1 0 2 0 x _ _ (runsI_seq _ 1 1 0 1 2 x _ _ s1 s2) s3
      | true =>
        have s1 := run1I_pop1 (move r s) 0 r 5 1 3 rfl x l hr
        have s2 := run1I_push (move r s) 3 s true rfl x1
        have s3 := run1I_jmp (move r s) 4 0 rfl x2
        exact runsI_seq _ 2 1 0 4 0 x _ _ (runsI_seq _ 1 1 0 3 4 x _ _ s1 s2) s3
    have x2r : x2 r = l := by
      show upd x1 s _ r = l
      rw [upd_other _ s r _ hrs]; exact upd_same x r l
    have x2s : x2 s = b :: m := by
      show upd x1 s _ s = _
      rw [upd_same]
      show b :: upd x r l s = b :: m
      rw [upd_other x r s l (ne_sym r s hrs), hs]
    have ⟨y, hy, hyr, hys, hyo⟩ := mv_run r s hrs l (b :: m) x2 x2r x2s
    have all := runsI_seq _ 3 (3 * l.length + 1) 0 0 5 x x2 y pre hy
    have en : 3 + (3 * l.length + 1) = 3 * (b :: l).length + 1 := by
      show 3 + (3 * l.length + 1) = 3 * (l.length + 1) + 1
      rw [Nat.left_distrib, Nat.mul_one, ← Nat.add_assoc, Nat.add_comm 3 (3 * l.length)]
    rw [en] at all
    refine ⟨y, all, hyr, hys, fun i hi his => ?_⟩
    rw [hyo i hi his]
    show upd (upd x r l) s _ i = x i
    rw [upd_other _ s i _ his]; exact upd_other x r i l hi

def shiftL (o : Nat) : List Ins -> List Ins
  | [] => []
  | i :: p => shift o i :: shiftL o p

theorem nthI_map (o : Nat) : forall (P : List Ins) (i : Nat) (ins : Ins), nthI P i = some ins ->
    nthI (shiftL o P) i = some (shift o ins)
  | [], _, _, h => nomatch h
  | _ :: _, 0, ins, h => by
    show some _ = some (shift o ins)
    cases h; rfl
  | _ :: P, i + 1, ins, h => nthI_map o P i ins h

theorem nthI_app_l : forall (B C : List Ins) (i : Nat) (ins : Ins), nthI B i = some ins -> nthI (B ++ C) i = some ins
  | [], _, _, _, h => nomatch h
  | _ :: _, _, 0, _, h => h
  | _ :: B, C, i + 1, ins, h => nthI_app_l B C i ins h

theorem nthI_app_r : forall (A B : List Ins) (i : Nat), nthI (A ++ B) (A.length + i) = nthI B i
  | [], B, i => by
    show nthI B (0 + i) = nthI B i
    rw [Nat.zero_add]
  | a :: A, B, i => by
    have e : (a :: A).length + i = (A.length + i) + 1 := Nat.add_right_comm A.length 1 i
    rw [e]
    exact nthI_app_r A B i

/-- **A piece laid in the middle of a list is a fragment.** -/
theorem frag_mid (A P C : List Ins) : Frag (A ++ (shiftL A.length P ++ C)) A.length P := fun i ins h => by
  rw [nthI_app_r]
  exact nthI_app_l _ C i _ (nthI_map A.length P i ins h)

end Found.Pnp2882

#print axioms Found.Pnp2882.mv_run
#print axioms Found.Pnp2882.nthI_map
#print axioms Found.Pnp2882.nthI_app_l
#print axioms Found.Pnp2882.nthI_app_r
#print axioms Found.Pnp2882.frag_mid
