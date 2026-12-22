/-
  T330 piece 2360. found/Pnp2360 -- the DUP fragment: append a copy of one register onto another (cell 3, step (S0'):
  setting up a register pass of the replay verifier).

  dupP A B T1 T2 (17 instructions): COPY A -> T1, T2 (Pnp78), MVALL T1 -> A (puts A back), MVALL T2 -> B. dup_run: with
  T1 and T2 empty and A, B, T1, T2 distinct, the run takes 10 |x A| + 3 steps and ends with A unchanged,
  B = x A ++ x B, T1 and T2 empty and every other register kept.
    * dupP, app_nil2, dup_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2359
import lib.Semi

namespace Found.Pnp2360

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp78 (copyP)
open Found.Pnp2343 (mvallP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2344 (runs_pt)
open Found.Pnp2345 (runs0)
open Found.Pnp2346 (memN memN_false agree)
open Found.Pnp2347 (frag_pre runs_N mvall_after)
open Found.Pnp2349 (copy_after)
open Found.Pnp2352 (rev_rev)
open Found.Pnp2353 (len_rev)

def dupP (A B T1 T2 : Nat) : List Ins :=
  copyP A T1 T2 ++ ((mvallP T1 A).map (shift 7) ++ ((mvallP T2 B).map (shift 12) ++ []))

theorem app_nil2 : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (app_nil2 l)

theorem dup_run (prog : List Ins) (o A B T1 T2 : Nat) (hf : Frag prog o (dupP A B T1 T2))
    (h1 : Nat.beq A B = false) (h2 : Nat.beq A T1 = false) (h3 : Nat.beq A T2 = false) (h4 : Nat.beq B T1 = false)
    (h5 : Nat.beq B T2 = false) (h6 : Nat.beq T1 T2 = false) (x : Nat -> List Bool) (hT1 : x T1 = []) (hT2 : x T2 = []) :
    Exists fun y => Runs prog (10 * (x A).length + 3) o x (o + 17) y /\ y A = x A /\ y B = x A ++ x B /\ y T1 = [] /\
      y T2 = [] /\ (forall i, memN i [A, B, T1, T2] = false -> y i = x i) := by
  have hfc : Frag prog o (copyP A T1 T2) := frag_pre prog o _ _ hf
  have hf1 : Frag prog (o + 7) (mvallP T1 A) := frag_mid prog o (copyP A T1 T2) (mvallP T1 A) _ hf
  have hf2 : Frag prog (o + 12) (mvallP T2 B) := frag_mid prog o (copyP A T1 T2 ++ (mvallP T1 A).map (shift 7)) (mvallP T2 B) [] hf
  have s1 := copy_after prog 0 o x o x (runs0 prog o x) A T1 T2 hfc h2 h3 h6
  have z1T1 : upd (upd (upd x A []) T1 (revApp (x A) (x T1))) T2 (revApp (x A) (x T2)) T1 = revApp (x A) [] := by
    rw [upd_other _ T2 T1 _ h6, upd_same, hT1]
  have z1A : upd (upd (upd x A []) T1 (revApp (x A) (x T1))) T2 (revApp (x A) (x T2)) A = [] := by
    rw [upd_other _ T2 A _ h3, upd_other _ T1 A _ h2, upd_same]
  have z1T2 : upd (upd (upd x A []) T1 (revApp (x A) (x T1))) T2 (revApp (x A) (x T2)) T2 = revApp (x A) [] := by
    rw [upd_same, hT2]
  have z1B : upd (upd (upd x A []) T1 (revApp (x A) (x T1))) T2 (revApp (x A) (x T2)) B = x B := by
    rw [upd_other _ T2 B _ h5, upd_other _ T1 B _ h4, upd_other _ A B _ (Found.Pnp70.nsym A B h1)]
  have k1 : forall i, memN i [A, B, T1, T2] = false ->
      upd (upd (upd x A []) T1 (revApp (x A) (x T1))) T2 (revApp (x A) (x T2)) i = x i := by
    intro i hi
    have m1 := memN_false i A _ hi
    have m2 := memN_false i B _ m1.2
    have m3 := memN_false i T1 _ m2.2
    have m4 := memN_false i T2 _ m3.2
    rw [upd_other _ T2 i _ m4.1, upd_other _ T1 i _ m3.1, upd_other _ A i _ m1.1]
  generalize upd (upd (upd x A []) T1 (revApp (x A) (x T1))) T2 (revApp (x A) (x T2)) = y1 at s1 z1T1 z1A z1T2 z1B k1
  have s2 := mvall_after prog _ o x _ _ s1 T1 A hf1 (Found.Pnp70.nsym A T1 h2)
  rw [z1T1, z1A] at s2
  have z2T2 : upd (upd y1 T1 []) A (revApp (revApp (x A) []) []) T2 = revApp (x A) [] := by
    rw [upd_other _ A T2 _ (Found.Pnp70.nsym A T2 h3), upd_other _ T1 T2 _ (Found.Pnp70.nsym T1 T2 h6), z1T2]
  have z2B : upd (upd y1 T1 []) A (revApp (revApp (x A) []) []) B = x B := by
    rw [upd_other _ A B _ (Found.Pnp70.nsym A B h1), upd_other _ T1 B _ h4, z1B]
  have z2A : upd (upd y1 T1 []) A (revApp (revApp (x A) []) []) A = x A := by
    rw [upd_same, rev_rev, app_nil2]
    rfl
  have z2T1 : upd (upd y1 T1 []) A (revApp (revApp (x A) []) []) T1 = [] := by
    rw [upd_other _ A T1 _ (Found.Pnp70.nsym A T1 h2), upd_same]
  have k2 : forall i, memN i [A, B, T1, T2] = false -> upd (upd y1 T1 []) A (revApp (revApp (x A) []) []) i = x i := by
    intro i hi
    have m1 := memN_false i A _ hi
    have m2 := memN_false i B _ m1.2
    have m3 := memN_false i T1 _ m2.2
    rw [upd_other _ A i _ m1.1, upd_other _ T1 i _ m3.1, k1 i hi]
  generalize upd (upd y1 T1 []) A (revApp (revApp (x A) []) []) = y2 at s2 z2T2 z2B z2A z2T1 k2
  have s3 := mvall_after prog _ o x _ _ s2 T2 B hf2 (Found.Pnp70.nsym B T2 h5)
  rw [z2T2, z2B] at s3
  refine Exists.intro _ (And.intro (runs_N _ _ _ _ _ _ _ s3 ?_) ?_)
  · rw [len_rev]
    show 0 + (4 * (x A).length + 1) + (3 * ((x A).length + 0) + 1) + (3 * ((x A).length + 0) + 1) = _
    lib_nat
  · refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    · rw [upd_other _ B A _ h1, upd_other _ T2 A _ h3, z2A]
    · rw [upd_same, rev_rev]
      rfl
    · rw [upd_other _ B T1 _ (Found.Pnp70.nsym B T1 h4), upd_other _ T2 T1 _ h6, z2T1]
    · rw [upd_other _ B T2 _ (Found.Pnp70.nsym B T2 h5), upd_same]
    · intro i hi
      have m1 := memN_false i A _ hi
      have m2 := memN_false i B _ m1.2
      have m3 := memN_false i T1 _ m2.2
      have m4 := memN_false i T2 _ m3.2
      rw [upd_other _ B i _ m2.1, upd_other _ T2 i _ m4.1, k2 i hi]

end Found.Pnp2360
#print axioms Found.Pnp2360.dupP
#print axioms Found.Pnp2360.app_nil2
#print axioms Found.Pnp2360.dup_run
