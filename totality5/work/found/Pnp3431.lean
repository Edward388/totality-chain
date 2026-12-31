/-
  T330 piece 3431. found/Pnp3431 -- chain 3, step 18t-11h-20x(c3e): the cons branch on a capped stack.
  On a stack of at most Ls entries, all within the caps CapV T G B K Sc Kw D, the cons branch c6 of the dispatch term
  of the slot compiler (it joins the two top entries) has value bound W, when the output caps (B', twice the slots,
  twice the wires) have code bound at most c, (Ls + 1)(2c + 2) + 2 is at most W, and the numbers the cons step
  computes (shifted wire indices Sc + B, depths) are at most M with 6M + 2 and the wire code bound of M at most W
  (cr_cons).
    * cr_cons.
  CIC dependence: none.
-/
import found.Pnp3428
import found.Pnp3407
import found.Pnp3204
namespace Found.Pnp3431
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3023 (topS restS)
open Found.Pnp3025 (TokT Ops cS c6 envS den_c6)
open Found.Pnp3332 (WR SR)
open Found.Pnp3334 (encSR srTy)
open Found.Pnp3336 (crTy encC crOps consT mapL_len)
open Found.Pnp3383 (GKle wB)
open Found.Pnp3402 (CapV)
open Found.Pnp3426 (vb_c6)
open Found.Pnp3427 (top_cap rest_mem rest_len out_code)
open Found.Pnp3428 (capB cap_le acc_code cr_dflt)

variable {G : List Ty}

/-- **the cons branch on a capped stack.** -/
theorem cr_cons (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G)
    (T G1 B K Sc Kw D c Ls W : Nat) (acc : List (Ty.D crTy)) (tok : Nat × Nat) (tl : List (Nat × Nat))
    (hG : 3 <= G1) (hst : forall v, List.Mem v acc -> CapV T G1 B K Sc Kw D v) (hlen : acc.length <= Ls)
    (hc : capB T G1 B K Sc Kw D <= c) (hcW : c <= W) (hW : (Ls + 1) * (2 * c + 2) + 2 <= W)
    (B' M : Nat) (hB : B <= B') (hSB : Sc + B <= B')
    (hcc : capB T G1 B' K (Sc + Sc) (Kw + Kw) D <= c)
    (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hWB : wB M <= W) (hSW : 6 * Sc + 2 <= W)
    (hSBM : Sc + B <= M) (hDM : D <= M) :
    VB W (c6 (crOps R psL tab)) (envS r acc tok tl) := by
  have htop := top_cap R psL tab r T G1 B K Sc Kw D acc hst
  have hst2 : forall v, List.Mem v (restS acc) -> CapV T G1 B K Sc Kw D v := fun v hv => hst v (rest_mem v acc hv)
  have htop2 := top_cap R psL tab r T G1 B K Sc Kw D (restS acc) hst2
  have hcap := Found.Pnp3422.cons_cap T G1 B B B' K Sc Sc Kw Kw D r _ _ htop htop2 hB hSB
  have hx := Nat.le_trans (cap_le T G1 B' K (Sc + Sc) (Kw + Kw) D hG _ hcap) hcc
  have hv1 := Nat.le_trans (Nat.le_trans (cap_le T G1 B K Sc Kw D hG _ htop) hc) hcW
  have hv2 := Nat.le_trans (Nat.le_trans (cap_le T G1 B K Sc Kw D hG _ htop2) hc) hcW
  have ⟨S1, W1, d1, e1, hS1, _, hd1⟩ := htop
  have ⟨S2, W2, d2, e2, hS2, hW2, hd2⟩ := htop2
  have eL : (encC S1 W1 d1).1.length = S1.length := mapL_len encSR S1
  have lS : (encC S1 W1 d1).1.length <= Sc := Nat.le_trans (Nat.le_of_eq eL) hS1.2.2
  have hop : VB W (consT (G := G)) (Env.cons (t := crTy) (topS (den (crOps R psL tab).opDflt r) acc) (Env.cons (t := crTy) (topS (den (crOps R psL tab).opDflt r) (restS acc)) r)) := by
    refine Eq.mpr (congrArg (fun u => VB W (consT (G := G)) (Env.cons (t := crTy) u (Env.cons (t := crTy) (topS (den (crOps R psL tab).opDflt r) (restS acc)) r))) e1) ?_
    refine Eq.mpr (congrArg (fun u => VB W (consT (G := G)) (Env.cons (t := crTy) (encC S1 W1 d1) (Env.cons (t := crTy) u r))) e2) ?_
    refine Found.Pnp3407.vb_cons W M h8 hM hWB r (encC S1 W1 d1) (encC S2 W2 d2)
      (Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc crTy x)).length) e1.symm)) hv1)
      (Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc crTy x)).length) e2.symm)) hv2)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 lS) 2) hSW)
      (fun x hxm w hw => ?_) (fun w hw => Nat.le_trans (Nat.add_le_add lS (hW2.1 w hw)) hSBM)
      (Nat.le_trans hd1 hDM) (Nat.le_trans hd2 hDM) ?_
    · have ⟨s, hs, es⟩ := Found.Pnp3204.mem_mapI encSR S2 hxm
      rw [es] at hw
      exact Nat.le_trans (Nat.add_le_add lS (hS2.2.1 s hs w hw)) hSBM
    · exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc crTy x)).length)
        ((congrArg (fun u => den (consT (G := G)) (Env.cons (t := crTy) (encC S1 W1 d1) (Env.cons (t := crTy) u r))) e2.symm).trans
          (congrArg (fun u => den (consT (G := G)) (Env.cons (t := crTy) u (Env.cons (t := crTy) (topS (den (crOps R psL tab).opDflt r) (restS acc)) r))) e1.symm))))
        (Nat.le_trans hx hcW)
  refine vb_c6 W (crOps R psL tab) r acc tok tl ?_
    (acc_code T G1 B K Sc Kw D c Ls W acc hG hst hlen hc hW) (cr_dflt R psL tab r T G1 B K Sc Kw D c W hG hc hcW) hop
  exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc (.list crTy) x)).length)
    (den_c6 (crOps R psL tab) r acc tok tl)))
    (Nat.le_trans (out_code crTy c Ls _ (restS (restS acc)) hx
      (fun a ha => Nat.le_trans (cap_le T G1 B K Sc Kw D hG a (hst a (rest_mem a acc (rest_mem a (restS acc) ha)))) hc)
      (Nat.le_trans (rest_len (restS acc)) (Nat.le_trans (rest_len acc) hlen))) hW)

end Found.Pnp3431

#print axioms Found.Pnp3431.cr_cons
