/-
  T330 piece 1217. found/Pnp1217 -- the record check of nf, both ways, without the register bound on
  the header (route (a)-2, PNP_MAP note 91 progress 21, step (v-3), fix A done: for a closed body the
  run of nf0 from pc 0 stays below |P'| + 2 (run_in) and equals the run of nf (run_eq); so, with
  w = wN P', a header field c >= K, the body registers below K (RegsLt for nf0) and an instruction at 2 in
  nf0 that reads no register (Pnp1217), the condition UC for nf w K a c P' holds for some record in string 3 exactly when nf is at 2
  after T' steps (uc_hdr_iff; from Pnp1217.uc_iffF on nf0 and Pnp1215)).

  run_in, run_eq, uc_hdr_iff.
    * run_in, run_eq, uc_hdr_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1215
import found.Pnp1216

namespace Found.Pnp1217

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI istep irun)
open Found.Pnp805 (nthS)
open Found.Pnp1008 (UC)
open Found.Pnp1193 (nf)
open Found.Pnp1211 (wN)
open Found.Pnp1213 (nf0)
open Found.Pnp1215 (Closed)

theorem run_in (xsim : List (List Bool)) (P' : List IIns) (hC : Closed P') :
    forall (n : Nat) (c : Cfg), c.pc < P'.length + 2 -> (irun xsim (nf0 P') n c).pc < P'.length + 2
  | 0, _, h => h
  | n + 1, c, h => by
    show (irun xsim (nf0 P') n (istep xsim (nf0 P') c)).pc < _
    refine run_in xsim P' hC n _ ?_
    rw [(Found.Pnp786.step_ok xsim (nf0 P') c _ rfl).1]
    exact hC _ _ h

theorem run_eq (xsim : List (List Bool)) (w K a c0 : Nat) (P' : List IIns) (hC : Closed P') :
    forall (n : Nat) (c : Cfg), c.pc < P'.length + 2 -> irun xsim (nf w K a c0 P') n c = irun xsim (nf0 P') n c
  | 0, _, _ => rfl
  | n + 1, c, h => by
    show irun xsim (nf w K a c0 P') n (istep xsim (nf w K a c0 P') c) = irun xsim (nf0 P') n (istep xsim (nf0 P') c)
    rw [Found.Pnp1213.istep_nf0 xsim w K a c0 P' c h]
    refine run_eq xsim w K a c0 P' hC n _ ?_
    rw [(Found.Pnp786.step_ok xsim (nf0 P') c _ rfl).1]
    exact hC _ _ h

theorem uc_hdr_iff (xs xsim : List (List Bool)) (K a c T' : Nat) (P' : List IIns)
    (hcK : K <= c) (hC : Closed P') (hK : Found.Pnp793.RegsLt (nf0 P') K)
    (iH : IIns) (hH : inthI (nf0 P') 2 = some iH) (hF : Found.Pnp825.regE (Found.Pnp825.effOf (some iH)) = none) :
    ((Exists fun s => nthS xs 3 = some s /\ UC xs xsim 3 (wN P') T' 2 K (nf (wN P') K a c P') s) ->
      (irun xsim (nf (wN P') K a c P') T' (Cfg.mk 0 (fun _ => []))).pc = 2) /\
    ((irun xsim (nf (wN P') K a c P') T' (Cfg.mk 0 (fun _ => []))).pc = 2 ->
      Exists fun s : List Bool => forall ys : List (List Bool), nthS ys 3 = some s ->
        UC ys xsim 3 (wN P') T' 2 K (nf (wN P') K a c P') s) := by
  have U := Found.Pnp1216.uc_iffF xs xsim 3 (wN P') T' 2 K (nf0 P') iH hH hF hK (Found.Pnp1213.wOf_nf0 P').symm
  have E := run_eq xsim (wN P') K a c P' hC T' (Cfg.mk 0 (fun _ => [])) (Nat.zero_lt_succ _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, hs, hu⟩ := h
    rw [E]
    exact U.1 ⟨s, hs, Found.Pnp1215.uc_to0 xs xsim (wN P') T' K a c P' s hcK hu⟩
  · rw [E] at h
    obtain ⟨s, hs⟩ := U.2 h
    exact ⟨s, fun ys hy => Found.Pnp1215.uc_of0 ys xsim (wN P') T' K a c P' s hcK hC (hs ys hy)⟩

end Found.Pnp1217

#print axioms Found.Pnp1217.run_in
#print axioms Found.Pnp1217.run_eq
#print axioms Found.Pnp1217.uc_hdr_iff
