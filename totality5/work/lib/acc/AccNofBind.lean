/-
  lib/acc/AccNofBind.lean — window 4, bound in totality5 at window 5's request (REQUESTS 2026-12-20 20:38).
  nof_not_inaccD: if for every code-length polynomial e, depth d and modulus bound M some input length n and split
  give a NofGoal bound at the parameters of the ACC0 → SYM∘AND conversion (Km, Sm) with budget 3·pe e n, then L is not
  in InAccD (window 5's code-length ACC0 class, found/Pnp2329). Joins LibAccNofInAccD.nof_not_inacc with the three
  alignment facts of found/Pnp2379 (sz_lv_fan_enc with c = 3, modle_of, the asg equations).
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp2329
import found.Pnp2379
import lib.acc.AccNofInAccD

namespace LibAccNofBind
open Found.Pnp815 LibAccToLC LibAccToLCShape LibAccModelTr LibAccRestrict LibAccConvModel LibAccNofGoal LibAccSymModel
open LibAccNofInAccD

theorem nof_not_inaccD (L : List Bool → Bool)
    (hall : ∀ (e : Found.Pnp3.PE) (d M : Nat), ∃ n part,
      NofGoal part (Fn L n) (Km n (M + 2) (d + 1)) (Sm n (M + 2) (d + 1)) (3 * Found.Pnp3.pe e n)) :
    ¬ Found.Pnp2329.InAccD L := fun ⟨e, d, M, h⟩ =>
  nof_not_inacc Found.Pnp191.asg Found.Pnp2379.asg_nil Found.Pnp2379.asg_zero Found.Pnp2379.asg_succ
    (fun f => (Found.Pnp821.encA f []).length) 3 Found.Pnp2379.sz_lv_fan_enc L Found.Pnp3.PE Found.Pnp3.pe hall
    ⟨e, d, M, fun n => match h n with
      | ⟨f, hl, hd, hm, hv⟩ => ⟨f, hl, hd, Found.Pnp2379.modle_of M f hm, hv⟩⟩

end LibAccNofBind
