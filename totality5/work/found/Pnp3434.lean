/-
  T330 piece 3434. found/Pnp3434 -- chain 3, step 18t-11h-20x(c5b): the value bound of the token run of the slot
  compiler.
  The caps CapV are monotone (cap_mono). For a formula f with QA, the stacks of the run of the slot compiler over the
  tokens of f, started from the empty stack, are within any caps above those of Pnp3402 and have at most as many
  entries as there are tokens (run_caps), so each codes in at most W bits (run_code). With the token facts of Pnp3433
  and cr_chain (Pnp3432), the dispatch term has value bound W at every step of the run (cr_hv), and so the token run
  runT crOps toks nil has value bound W (cr_run, by vb_runS of Pnp3390), under the listed inequalities on the caps,
  the code bound c and the number bound M.
    * cap_mono, run_caps, run_code, cr_hv, cr_run.
  CIC dependence: none.
-/
import found.Pnp3432
import found.Pnp3433
namespace Found.Pnp3434
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp815 (AF)
open Found.Pnp2989 (revS revT den_rev)
open Found.Pnp3001 (VB)
open Found.Pnp3023 (tkA)
open Found.Pnp3025 (TokT chainT runT envS)
open Found.Pnp3310 (nthG)
open Found.Pnp3336 (crTy crOps)
open Found.Pnp3375 (accF)
open Found.Pnp3383 (wB)
open Found.Pnp3390 (IsSuf suf_tail)
open Found.Pnp3398 (QA)
open Found.Pnp3402 (CapV TC)
open Found.Pnp3428 (capB acc_code)
open Found.Pnp3433 (TokP tok_ok suf_tok stack_cap)
open LibAccPrimeList (ModsOK)
open LibAccToLC (tMain)

/-- **the caps are monotone.** -/
theorem cap_mono (T T' G1 B B' K K' Sc Sc' Kw Kw' D D' : Nat) (hT : T <= T') (hB : B <= B') (hK : K <= K')
    (hSc : Sc <= Sc') (hKw : Kw <= Kw') (hD : D <= D') (v : Ty.D crTy) (h : CapV T G1 B K Sc Kw D v) :
    CapV T' G1 B' K' Sc' Kw' D' v := by
  have ⟨S, Wl, d, e, hS, hWl, hd⟩ := h
  exact ⟨S, Wl, d, e, ⟨Found.Pnp3421.allQ_mono2 T T' G1 K K' hT hK S hS.1,
    fun s hs w hw => Nat.le_trans (hS.2.1 s hs w hw) hB, Nat.le_trans hS.2.2 hSc⟩,
    ⟨fun w hw => Nat.le_trans (hWl.1 w hw) hB, Nat.le_trans hWl.2 hKw⟩, Nat.le_trans hd hD⟩

section
variable {G0 : List Ty} (tab : Tm G0 (.list (.list (.prod .nat .nat)))) (r : Env G0) (fac : Nat -> List (Nat × Nat))
  (n K A Z : Nat)

/-- **the stacks of the run are within the caps.** -/
theorem run_caps (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (f : AF) (G1 D : Nat) (hf : QA tab r fac n G1 K A D Z f)
    (Ts Bs Ks Ss Kws : Nat)
    (hTs : TC D (den R r) (den psL r) <= Ts) (hBs : Z * (A + 1) + n <= Bs) (hKs : K <= Ks) (hSs : Z * (A + 1) <= Ss)
    (hKws : K + 1 <= Kws) (u : List (Nat × Nat)) (hu : IsSuf u (revS (tkA f []))) :
    (forall v, List.Mem v (accF (crOps R psL tab) r [] u) -> CapV Ts G1 Bs Ks Ss Kws D v) /\
      (accF (crOps R psL tab) r [] u).length <= (tkA f []).length := by
  have h := stack_cap tab r fac n G1 K A D Z R psL f hf [] (fun a ha => nomatch ha) u hu
  exact ⟨fun v hv => cap_mono _ Ts G1 _ Bs K Ks _ Ss _ Kws D D hTs hBs hKs hSs hKws (Nat.le_refl D) v (h.1 v hv),
    Nat.le_trans h.2 (Nat.le_of_eq (Nat.zero_add _))⟩

/-- **the stacks of the run code in at most W bits.** -/
theorem run_code (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (f : AF) (G1 D : Nat) (hf : QA tab r fac n G1 K A D Z f)
    (Ts Bs Ks Ss Kws c W : Nat) (hG : 3 <= G1)
    (hTs : TC D (den R r) (den psL r) <= Ts) (hBs : Z * (A + 1) + n <= Bs) (hKs : K <= Ks) (hSs : Z * (A + 1) <= Ss)
    (hKws : K + 1 <= Kws)
    (hc : capB Ts G1 Bs Ks Ss Kws D <= c) (hW : ((tkA f []).length + 1) * (2 * c + 2) + 2 <= W)
    (u : List (Nat × Nat)) (hu : IsSuf u (revS (tkA f []))) :
    (cV (vc (.list crTy) (accF (crOps R psL tab) r [] u))).length <= W := by
  have h := run_caps tab r fac n K A Z R psL f G1 D hf Ts Bs Ks Ss Kws hTs hBs hKs hSs hKws u hu
  exact acc_code Ts G1 Bs Ks Ss Kws D c (tkA f []).length W _ hG h.1 h.2 hc hW

/-- **the dispatch term at every step of the run.** -/
theorem cr_hv (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (f : AF) (G1 D : Nat) (hf : QA tab r fac n G1 K A D Z f)
    (Ts Bs Ks Ss Kws c W : Nat) (hG : 3 <= G1)
    (hTs : TC D (den R r) (den psL r) <= Ts) (hBs : Z * (A + 1) + n <= Bs) (hKs : K <= Ks) (hSs : Z * (A + 1) <= Ss)
    (hKws : K + 1 <= Kws)
    (hc : capB Ts G1 Bs Ks Ss Kws D <= c) (hcW : c <= W) (hW : ((tkA f []).length + 1) * (2 * c + 2) + 2 <= W)
    (hnB : n <= Bs + 1) (hmods : ModsOK (fun m => m <= Bs /\ (fun m => (forall ke : Nat × Nat, List.Mem ke (nthG [] (den tab r) m) -> ke.1 + 1 <= G1 /\ ke.2 <= G1) /\ (nthG [] (den tab r) m).length <= A) m) f) (hR0 : (fun m => (forall ke : Nat × Nat, List.Mem ke (nthG [] (den tab r) m) -> ke.1 + 1 <= G1 /\ ke.2 <= G1) /\ (nthG [] (den tab r) m).length <= A) 0)
    (htk : forall t : Nat × Nat, List.Mem t (tkA f []) -> (cV (vc TokT t)).length <= W)
    (T' B' M : Nat)
    (hKw1 : 1 <= Kws)
    (hT : Ts <= T') (hT1 : Nat.succ (den R r) * D + (den psL r).length + 1 <= T') (hT2 : tMain (den R r) (D + 1) <= T')
    (hKw : Kws <= Ks) (hAK : A <= Ks) (hB : Bs <= B') (hSA : Ss + A <= B') (hSB : Ss + Bs <= B')
    (hcg : capB T' G1 B' Ks (Ss + 1) 1 (D + 1) <= c)
    (hcm : capB T' G1 B' Ks (Ss + (A + 1)) 1 (D + 1) <= c)
    (hcc : capB Ts G1 B' Ks (Ss + Ss) (Kws + Kws) D <= c)
    (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (hWB : wB Bs <= W) (hWBM : wB M <= W) (hSW : 6 * Ss + 2 <= W)
    (hR : VB W R r) (hps : VB W psL r) (htab : VB W tab r)
    (hn : (cV (vc (.list (.prod .nat .nat)) ([] : Ty.D (.list (.prod .nat .nat))))).length <= W)
    (hRM : Nat.succ (den R r) <= M) (hDM : Nat.succ D <= M) (hmM : Nat.succ (den R r) * Nat.succ D <= M)
    (hScM : Ss + A <= M) (hSBM : Ss + Bs <= M) (hGM : G1 <= M)
    (hTM : Nat.succ (den R r) * D + (den psL r).length + 1 <= M)
    (bps : forall y : Nat, List.Mem y (den psL r) -> Nat.le y M) (bl : Nat.le (Nat.succ (den psL r).length) M)
    (a : Nat × Nat) (tl : List (Nat × Nat)) (hu : IsSuf (a :: tl) (revS (tkA f []))) :
    VB W (chainT (crOps R psL tab)) (envS r (accF (crOps R psL tab) r [] tl) a tl) := by
  have hcaps := run_caps tab r fac n K A Z R psL f G1 D hf Ts Bs Ks Ss Kws hTs hBs hKs hSs hKws tl (suf_tail a tl _ hu)
  have hmem := suf_tok (tkA f []) a tl hu
  have htp := tok_ok Bs n (fun m => (forall ke : Nat × Nat, List.Mem ke (nthG [] (den tab r) m) -> ke.1 + 1 <= G1 /\ ke.2 <= G1) /\ (nthG [] (den tab r) m).length <= A) hnB hR0 f [] hf.1 hmods (fun t ht => nomatch ht) a hmem
  have htk' := htk a hmem
  have hi : Nat.le a.2 Bs := htp.1
  have hk' := fun h4 => (htp.2 h4).1
  have hA' := fun h4 => (htp.2 h4).2
  exact Found.Pnp3432.cr_chain R psL tab r Ts G1 Bs Ks Ss Kws D c (tkA f []).length W _ a tl hG hcaps.1 hcaps.2 hc hcW hW
    (run_code tab r fac n K A Z R psL f G1 D hf Ts Bs Ks Ss Kws c W hG hTs hBs hKs hSs hKws hc hW (a :: tl) hu)
    T' B' M A htk' hi hKw1 hk' hA' hT hT1 hT2 hKw hAK hB hSA hSB hcg hcm hcc h8 h3 hWB hWBM hSW hR hps htab hn hRM hDM hmM hScM hSBM hGM hTM bps bl

/-- **the token run of the slot compiler.** -/
theorem cr_run (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (f : AF) (G1 D : Nat) (hf : QA tab r fac n G1 K A D Z f)
    (Ts Bs Ks Ss Kws c W : Nat) (hG : 3 <= G1)
    (hTs : TC D (den R r) (den psL r) <= Ts) (hBs : Z * (A + 1) + n <= Bs) (hKs : K <= Ks) (hSs : Z * (A + 1) <= Ss)
    (hKws : K + 1 <= Kws)
    (hc : capB Ts G1 Bs Ks Ss Kws D <= c) (hcW : c <= W) (hW : ((tkA f []).length + 1) * (2 * c + 2) + 2 <= W)
    (hnB : n <= Bs + 1) (hmods : ModsOK (fun m => m <= Bs /\ (fun m => (forall ke : Nat × Nat, List.Mem ke (nthG [] (den tab r) m) -> ke.1 + 1 <= G1 /\ ke.2 <= G1) /\ (nthG [] (den tab r) m).length <= A) m) f) (hR0 : (fun m => (forall ke : Nat × Nat, List.Mem ke (nthG [] (den tab r) m) -> ke.1 + 1 <= G1 /\ ke.2 <= G1) /\ (nthG [] (den tab r) m).length <= A) 0)
    (htk : forall t : Nat × Nat, List.Mem t (tkA f []) -> (cV (vc TokT t)).length <= W)
    (T' B' M : Nat)
    (hKw1 : 1 <= Kws)
    (hT : Ts <= T') (hT1 : Nat.succ (den R r) * D + (den psL r).length + 1 <= T') (hT2 : tMain (den R r) (D + 1) <= T')
    (hKw : Kws <= Ks) (hAK : A <= Ks) (hB : Bs <= B') (hSA : Ss + A <= B') (hSB : Ss + Bs <= B')
    (hcg : capB T' G1 B' Ks (Ss + 1) 1 (D + 1) <= c)
    (hcm : capB T' G1 B' Ks (Ss + (A + 1)) 1 (D + 1) <= c)
    (hcc : capB Ts G1 B' Ks (Ss + Ss) (Kws + Kws) D <= c)
    (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (hWB : wB Bs <= W) (hWBM : wB M <= W) (hSW : 6 * Ss + 2 <= W)
    (hR : VB W R r) (hps : VB W psL r) (htab : VB W tab r)
    (hn : (cV (vc (.list (.prod .nat .nat)) ([] : Ty.D (.list (.prod .nat .nat))))).length <= W)
    (hRM : Nat.succ (den R r) <= M) (hDM : Nat.succ D <= M) (hmM : Nat.succ (den R r) * Nat.succ D <= M)
    (hScM : Ss + A <= M) (hSBM : Ss + Bs <= M) (hGM : G1 <= M)
    (hTM : Nat.succ (den R r) * D + (den psL r).length + 1 <= M)
    (bps : forall y : Nat, List.Mem y (den psL r) -> Nat.le y M) (bl : Nat.le (Nat.succ (den psL r).length) M)
    (toks : Tm G0 (.list TokT)) (ht : den toks r = tkA f []) (hrt : VB W (revT toks) r)
    (hnil : (cV (vc (.list crTy) ([] : List (Ty.D crTy)))).length <= W) :
    VB W (runT (crOps R psL tab) toks .nil) r := by
  have eR : den (revT toks) r = revS (tkA f []) := (den_rev toks r).trans (congrArg revS ht)
  refine Found.Pnp3390.vb_runS W (crOps R psL tab) toks .nil r hrt hnil (fun u hu => ?_) (fun a tl hu => ?_)
  · exact run_code tab r fac n K A Z R psL f G1 D hf Ts Bs Ks Ss Kws c W hG hTs hBs hKs hSs hKws hc hW u
      (Eq.mp (congrArg (IsSuf u) eR) hu)
  · exact cr_hv tab r fac n K A Z R psL f G1 D hf Ts Bs Ks Ss Kws c W hG hTs hBs hKs hSs hKws hc hcW hW hnB hmods hR0 htk
      T' B' M hKw1 hT hT1 hT2 hKw hAK hB hSA hSB hcg hcm hcc h8 h3 hWB hWBM hSW hR hps htab hn hRM hDM hmM hScM hSBM hGM hTM bps bl
      a tl (Eq.mp (congrArg (IsSuf (a :: tl)) eR) hu)
end

end Found.Pnp3434

#print axioms Found.Pnp3434.cap_mono
#print axioms Found.Pnp3434.run_caps
#print axioms Found.Pnp3434.run_code
#print axioms Found.Pnp3434.cr_hv
#print axioms Found.Pnp3434.cr_run
