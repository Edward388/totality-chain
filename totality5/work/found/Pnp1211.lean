/-
  T330 piece 1211. found/Pnp1211 -- the record check of a normal-form program, both ways (route
  (a)-2, PNP_MAP note 91 progress 19, step (v-3): the header rdx w K 1 1 1 and rdx a c 2 2 2 of nf
  add 3 + 6 to the target sum and nothing that depends on w, K, a, c, so the width
  wOf (nf w K a c P') at the start is |P'| + 2 + 9 + sumT P' for every header (wOf_nf); with w equal to
  it, the condition UC of Pnp1008 (the condition CondC of the diagonal simulator, with the record in
  string 3 and H = 2) holds for some record in string 3 exactly when the program is at 2 after T'
  steps on xsim (uc_nf_iff, from Pnp1009.uc_iff)).

  wN; wOf_nf, uc_nf_iff.
    * wN; wOf_nf, uc_nf_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1009
import found.Pnp1193

namespace Found.Pnp1211

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp805 (nthS)
open Found.Pnp817 (sumT wOf)
open Found.Pnp1193 (nf)

/-- The header width of a normal-form program with body P'. -/
def wN (P' : List IIns) : Nat := (P'.length + 2) + (3 + (6 + sumT P')) + 0

theorem wOf_nf (w K a c : Nat) (P' : List IIns) : wOf (nf w K a c P') (Cfg.mk 0 (fun _ => [])) = wN P' := rfl

theorem uc_nf_iff (xs xsim : List (List Bool)) (K a c T' : Nat) (P' : List IIns)
    (hH : inthI (nf (wN P') K a c P') 2 = some (.base (.jmp 2))) (hK : Found.Pnp793.RegsLt (nf (wN P') K a c P') K) :
    ((Exists fun s => nthS xs 3 = some s /\ Found.Pnp1008.UC xs xsim 3 (wN P') T' 2 K (nf (wN P') K a c P') s) ->
      (irun xsim (nf (wN P') K a c P') T' (Cfg.mk 0 (fun _ => []))).pc = 2) /\
    ((irun xsim (nf (wN P') K a c P') T' (Cfg.mk 0 (fun _ => []))).pc = 2 ->
      Exists fun s : List Bool => forall ys : List (List Bool), nthS ys 3 = some s ->
        Found.Pnp1008.UC ys xsim 3 (wN P') T' 2 K (nf (wN P') K a c P') s) :=
  Found.Pnp1009.uc_iff xs xsim 3 (wN P') T' 2 K _ hH hK (wOf_nf (wN P') K a c P').symm

end Found.Pnp1211

#print axioms Found.Pnp1211.wOf_nf
#print axioms Found.Pnp1211.uc_nf_iff
