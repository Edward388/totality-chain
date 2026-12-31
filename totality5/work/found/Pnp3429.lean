/-
  T330 piece 3429. found/Pnp3429 -- chain 3, step 18t-11h-20x(c3c): the gate branch on a capped stack.
  On a stack of at most Ls entries, all within the caps CapV T G B K Sc Kw D, the AND/OR gate branch c1 (gateT R k) of
  the dispatch term of the slot compiler has value bound W, when the output caps (T', B', one slot more, one wire,
  depth one more) have code bound at most c, (Ls + 1)(2c + 2) + 2 is at most W, and the numbers the gate step computes
  (the main time (R + 1)(D + 1), the slot count) are at most M with 3(6M + 2) + 2 at most W (cr_gate).
    * cr_gate.
  CIC dependence: none.
-/
import found.Pnp3428
import found.Pnp3405
namespace Found.Pnp3429
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3023 (topS restS)
open Found.Pnp3025 (TokT Ops cS c1 envS den_c1)
open Found.Pnp3332 (WR SR)
open Found.Pnp3336 (crTy encC crOps gateT den_gateT)
open Found.Pnp3383 (GKle wB)
open Found.Pnp3402 (CapV)
open Found.Pnp3426 (vb_c1)
open Found.Pnp3427 (top_cap rest_mem rest_len out_code)
open Found.Pnp3428 (capB cap_le acc_code cr_dflt)
open LibAccLayerC (GK)
open Found.Pnp3304 (encGK)
open LibAccToLC (tMain)

variable {G : List Ty}

/-- **the gate branch on a capped stack.** -/
theorem cr_gate (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G)
    (T G1 B K Sc Kw D c Ls W : Nat) (acc : List (Ty.D crTy)) (tok : Nat × Nat) (tl : List (Nat × Nat))
    (hG : 3 <= G1) (hst : forall v, List.Mem v acc -> CapV T G1 B K Sc Kw D v) (hlen : acc.length <= Ls)
    (hc : capB T G1 B K Sc Kw D <= c) (hcW : c <= W) (hW : (Ls + 1) * (2 * c + 2) + 2 <= W)
    (T' B' M k : Nat) (g : GK) (hg : encGK g = (k, ((0 : Nat), (0 : Nat)))) (hgk : GKle G1 g)
    (hT : T <= T') (hT2 : tMain (den R r) (D + 1) <= T') (hKw : Kw <= K) (hB : B <= B') (hScB : Sc <= B')
    (hcg : capB T' G1 B' K (Sc + 1) 1 (D + 1) <= c)
    (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (hR : VB W R r) (hRM : Nat.succ (den R r) <= M)
    (hm : Nat.succ (den R r) * (D + 1) <= M) (hSW : 6 * Sc + 2 <= W) (hk : 6 * k + 2 <= W) :
    VB W (c1 (gateT R k) (crOps R psL tab)) (envS r acc tok tl) := by
  have htop := top_cap R psL tab r T G1 B K Sc Kw D acc hst
  have hcap := Found.Pnp3420.gate_cap T T' G1 B B' K Sc Kw D R k g hg hgk r _ htop hT hT2 hKw hB hScB
  have hx := Nat.le_trans (cap_le T' G1 B' K (Sc + 1) 1 (D + 1) hG _ hcap) hcg
  have hvt := Nat.le_trans (Nat.le_trans (cap_le T G1 B K Sc Kw D hG _ htop) hc) hcW
  have ⟨S, Wl, d, e, hS, _, hd⟩ := htop
  have hop : VB W (gateT R k) (Env.cons (topS (den (crOps R psL tab).opDflt r) acc) r) := by
    refine Eq.mpr (congrArg (fun u => VB W (gateT R k) (Env.cons u r)) e) ?_
    refine Found.Pnp3405.vb_gate W M h8 h3 R k g hg r S Wl d hR hRM
      (Nat.le_trans (Nat.mul_le_mul_left (Nat.succ (den R r)) (Nat.succ_le_succ hd)) hm)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hS.2.2) 2) hSW) hk
      (Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc crTy x)).length) e.symm)) hvt) ?_
    exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc crTy x)).length)
      ((den_gateT R k g hg r S Wl d).symm.trans (congrArg (fun u => den (gateT R k) (Env.cons u r)) e.symm))))
      (Nat.le_trans hx hcW)
  refine vb_c1 W (crOps R psL tab) r acc tok tl (gateT R k) ?_
    (acc_code T G1 B K Sc Kw D c Ls W acc hG hst hlen hc hW) (cr_dflt R psL tab r T G1 B K Sc Kw D c W hG hc hcW) hop
  exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc (.list crTy) x)).length)
    (den_c1 (gateT R k) (crOps R psL tab) r acc tok tl)))
    (Nat.le_trans (out_code crTy c Ls _ (restS acc) hx
      (fun a ha => Nat.le_trans (cap_le T G1 B K Sc Kw D hG a (hst a (rest_mem a acc ha))) hc)
      (Nat.le_trans (rest_len acc) hlen)) hW)

end Found.Pnp3429

#print axioms Found.Pnp3429.cr_gate
