/-
  T330 piece 3478. found/Pnp3478 -- H67 route (i), near-linear decider, step (c4g-14c-8f-2e-4): the round-mark program.
  The first call of the head block (Pnp3476 head3_run) needs a register program hK that turns false :: 1^n into the
  N round marks replicate N false. For every polynomial e the map z |-> replicate (pe e |z|) false is computed
  (cf_marks): pe e |z| ones by Pnp1032 cf_pe, then that many zeros by Owf280 cf_zsU, and zs k = replicate k false
  (zs_rep). rm_marks turns it into a register program with a polynomial step bound (Pnp3352 rm_of_cf); on the input
  false :: 1^n it gives N = pe e (n + 1) marks (marks_at).
    * zs_rep, cf_marks, rm_marks, marks_at.
  CIC dependence: none.
-/
import found.Pnp1032
import found.Owf280
import found.Pnp3352
import found.Pnp3467
namespace Found.Pnp3478
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp3352 (CompRMD rm_of_cf)
open Found.Owf20 (zs)

theorem zs_rep : forall k : Nat, zs k = List.replicate k false
  | 0 => rfl
  | k + 1 => congrArg (List.cons false) (zs_rep k)

/-- **N zeros for a polynomial N of the input length are computed.** -/
theorem cf_marks (e : PE) : CompF (fun _ => True) (fun z => List.replicate (pe e z.length) false) :=
  cf_ext _ _ _ (cf_comp (fun _ => True) Found.Owf220.IsU (fun z => tr (pe e z.length)) (fun z => zs z.length)
      (Found.Pnp1032.cf_pe e) Found.Owf280.cf_zsU (fun z _ => Exists.intro _ rfl))
    (fun z _ => by
      show List.replicate (pe e z.length) false = zs (tr (pe e z.length)).length
      rw [Found.Owf147.tr_len, zs_rep])

theorem rm_marks (e : PE) : Exists fun F : List Ins => Exists fun eK : PE =>
    CompRMD (fun _ => True) F eK (fun z => List.replicate (pe e z.length) false) :=
  rm_of_cf _ _ (cf_marks e)

theorem marks_at (e : PE) (n : Nat) :
    (fun z : List Bool => List.replicate (pe e z.length) false) (false :: List.replicate n true) =
      List.replicate (pe e (n + 1)) false := by
  show List.replicate (pe e (List.replicate n true).length.succ) false = _
  rw [Found.Pnp3467.len_rep]

end Found.Pnp3478

#print axioms Found.Pnp3478.zs_rep
#print axioms Found.Pnp3478.cf_marks
#print axioms Found.Pnp3478.rm_marks
#print axioms Found.Pnp3478.marks_at
