/-
  T330 piece 3432. found/Pnp3432 -- chain 3, step 18t-11h-20x(c4): the value bound of the dispatch term of the slot
  compiler on a capped stack.
  Putting the branch bounds (Pnp3428-3431) into vb_chain (Pnp3425): on a stack of at most Ls entries, all within the
  caps CapV T G B K Sc Kw D, at a token whose argument is at most B and, when its tag is at least 4, has a certificate
  row of at most A entries bounded by G, the dispatch term chainT of the slot compiler has value bound W, when its
  value codes in at most W bits and the caps, the code bound c and the number bound M satisfy the listed inequalities
  (cr_chain).
    * cr_chain.
  CIC dependence: none.
-/
import found.Pnp3429
import found.Pnp3430
import found.Pnp3431
namespace Found.Pnp3432
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3025 (TokT Ops cS chainT envS)
open Found.Pnp3310 (nthG)
open Found.Pnp3336 (crTy crOps)
open Found.Pnp3383 (wB)
open Found.Pnp3402 (CapV)
open Found.Pnp3428 (capB acc_code cr_c0 cr_c5 cr_neg)
open LibAccLayerC (GK)
open LibAccToLC (tMain)

variable {G : List Ty}

/-- **the dispatch term of the slot compiler on a capped stack.** -/
theorem cr_chain (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G)
    (T G1 B K Sc Kw D c Ls W : Nat) (acc : List (Ty.D crTy)) (tok : Nat × Nat) (tl : List (Nat × Nat))
    (hG : 3 <= G1) (hst : forall v, List.Mem v acc -> CapV T G1 B K Sc Kw D v) (hlen : acc.length <= Ls)
    (hc : capB T G1 B K Sc Kw D <= c) (hcW : c <= W) (hW : (Ls + 1) * (2 * c + 2) + 2 <= W)
    (hout : (cV (vc (.list crTy) (den (chainT (crOps R psL tab)) (envS r acc tok tl)))).length <= W)
    (T' B' M A : Nat)
    (htok : (cV (vc TokT tok)).length <= W) (hi : Nat.le tok.2 B) (hKw1 : 1 <= Kw)
    (hk : 0 + 4 <= tok.1 -> forall ke : Nat × Nat, List.Mem ke (nthG [] (den tab r) tok.2) -> ke.1 + 1 <= G1 /\ ke.2 <= G1)
    (hA : 0 + 4 <= tok.1 -> (nthG [] (den tab r) tok.2).length <= A)
    (hT : T <= T') (hT1 : Nat.succ (den R r) * D + (den psL r).length + 1 <= T') (hT2 : tMain (den R r) (D + 1) <= T')
    (hKw : Kw <= K) (hAK : A <= K) (hB : B <= B') (hSA : Sc + A <= B') (hSB : Sc + B <= B')
    (hcg : capB T' G1 B' K (Sc + 1) 1 (D + 1) <= c)
    (hcm : capB T' G1 B' K (Sc + (A + 1)) 1 (D + 1) <= c)
    (hcc : capB T G1 B' K (Sc + Sc) (Kw + Kw) D <= c)
    (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (hWB : wB B <= W) (hWBM : wB M <= W) (hSW : 6 * Sc + 2 <= W)
    (hR : VB W R r) (hps : VB W psL r) (htab : VB W tab r)
    (hn : (cV (vc (.list (.prod .nat .nat)) ([] : Ty.D (.list (.prod .nat .nat))))).length <= W)
    (hRM : Nat.succ (den R r) <= M) (hDM : Nat.succ D <= M) (hmM : Nat.succ (den R r) * Nat.succ D <= M)
    (hScM : Sc + A <= M) (hSBM : Sc + B <= M) (hGM : G1 <= M)
    (hTM : Nat.succ (den R r) * D + (den psL r).length + 1 <= M)
    (bps : forall y : Nat, List.Mem y (den psL r) -> Nat.le y M) (bl : Nat.le (Nat.succ (den psL r).length) M) :
    VB W (chainT (crOps R psL tab)) (envS r acc tok tl) := by
  have hcl : (cV (vc .nat tok.1)).length <= W := Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .nat) tok) htok
  have hScB : Sc <= B' := Nat.le_trans (Nat.le_add_right Sc A) hSA
  have gate : forall (k : Nat) (g : GK), Found.Pnp3304.encGK g = (k, ((0 : Nat), (0 : Nat))) -> Found.Pnp3383.GKle G1 g ->
      6 * k + 2 <= W -> VB W (Found.Pnp3025.c1 (Found.Pnp3336.gateT R k) (crOps R psL tab)) (envS r acc tok tl) :=
    fun k g hg hgk hk6 => Found.Pnp3429.cr_gate R psL tab r T G1 B K Sc Kw D c Ls W acc tok tl hG hst hlen hc hcW hW T' B' M k g hg hgk hT hT2 hKw hB hScB hcg h8 h3 hR hRM hmM hSW hk6
  exact Found.Pnp3425.vb_chain W (crOps R psL tab) (envS r acc tok tl) hout tok.1 rfl ⟨hcl, htok⟩
    (Nat.le_trans (Nat.le_of_eq (Found.Pnp2999.cvN_len tok.1).symm) hcl)
    (cr_c0 R psL tab r T G1 B K Sc Kw D c Ls W acc tok tl hG hst hlen hc hcW hW htok hi hKw1)
    (fun _ => cr_neg R psL tab r T G1 B K Sc Kw D c Ls W acc tok tl hG hst hlen hc hcW hW h8 hWB)
    (fun _ => gate 0 GK.andK rfl True.intro (Nat.le_trans (Nat.le_add_left 2 6) h8))
    (fun _ => gate 1 GK.orK rfl True.intro h8)
    (fun h4 => Found.Pnp3430.cr_mod R psL tab r T G1 B K Sc Kw D c Ls W acc tok tl hG hst hlen hc hcW hW T' B' M A (hk h4) (hA h4) hT hT1 hT2 hKw hAK hB hSA hcm h8 h3 hR hps htab htok hn
      hRM hDM hmM hScM hGM hTM bps bl)
    (fun _ => cr_c5 R psL tab r T G1 B K Sc Kw D c Ls W acc tok tl hG hst hlen hc hcW hW)
    (fun _ => Found.Pnp3431.cr_cons R psL tab r T G1 B K Sc Kw D c Ls W acc tok tl hG hst hlen hc hcW hW B' M hB hSB hcc h8 (Found.Pnp3159.le3 (6 * M + 2) W h3) hWBM hSW hSBM
      (Nat.le_trans (Nat.le_succ D) hDM))
    (fun _ => acc_code T G1 B K Sc Kw D c Ls W acc hG hst hlen hc hW)

end Found.Pnp3432

#print axioms Found.Pnp3432.cr_chain
