/-
  T330 piece 1038. found/Pnp1038 -- fixed-polynomial circuits for P_RM separate NP_RM from P_RM
  (route (a)-3: Kannan's bound of Pnp1032 holds at every length n with mK e n <= n, and such n
  exist since pow2 (mK e n) <= 2 pe e n + 3 is eventually below pow2 n (Owf17); with the collapse
  frame of Pnp914, if every P_RM language has circuits of encoding length pe e n at every length n,
  then NP_RM is not inside P_RM).

  SmallE e L: at every length n some circuit of encoding length at most pe e n computes L.
  mK_le: mK e n <= n from some n on. sig3_hard: some SigK 3 language is not SmallE e.
  fixed_size_sep: (P_RM inside SmallE e) and (NP_RM inside P_RM) is impossible.
    * SmallE; mK_le, sig3_hard, fixed_size_sep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1032
import found.Owf17

namespace Found.Pnp1038

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp1032 (mK Pp pow_mK kannan_rm)

def SmallE (e : PE) (L : List Bool -> Bool) : Prop :=
  forall n, Exists fun C : Found.Pnp679.Circ => Exists fun o : Nat => (Found.Pnp760.encD C o).length <= pe e n /\
    forall x : List Bool, x.length = n -> Found.Pnp679.rdW (Found.Pnp679.evalC (Found.Pnp191.asg x) C) o = L x

theorem mK_le (e : PE) : Exists fun n0 => forall n, n0 <= n -> mK e n <= n :=
  match Found.Owf17.eventually_pow2 (Pp e) with
  | ⟨n0, h⟩ => ⟨n0, fun n hn => Found.Pnp1030.pow2_le_inv _ _ (Nat.le_trans (pow_mK e n) (h n hn))⟩

theorem sig3_hard (e : PE) : Exists fun L => Found.Pnp914.SigK 3 L /\ (SmallE e L -> False) := by
  obtain ⟨L, hs, hh⟩ := kannan_rm e
  obtain ⟨n0, hn⟩ := mK_le e
  refine ⟨L, hs, fun hS => ?_⟩
  obtain ⟨k, hk⟩ := Found.Pnp765.le_ex _ _ (hn n0 (Nat.le_refl n0))
  obtain ⟨C, o, hl, hc⟩ := hS n0
  exact hh n0 k C o hk.symm hl hc

theorem fixed_size_sep (e : PE) (hP : forall L, Found.Owf4.InPrm L -> SmallE e L) :
    (forall L, Found.Owf4.InNPrm L -> Found.Owf4.InPrm L) -> False :=
  Found.Pnp914.kan_frame (SmallE e) 3 (sig3_hard e) hP

end Found.Pnp1038

#print axioms Found.Pnp1038.mK_le
#print axioms Found.Pnp1038.sig3_hard
#print axioms Found.Pnp1038.fixed_size_sep
