/-
  T330 piece 3428. found/Pnp3428 -- chain 3, step 18t-11h-20x(c3b): the variable, negation and nil branches on a capped
  stack.
  capB is the code bound of a fold value within the caps (cap_le, from cap_code of Pnp3402). On a stack of at most Ls
  entries, all within the caps CapV T G B K Sc Kw D, with capB at most c and (Ls + 1)(2c + 2) + 2 at most W: the stack
  codes in at most W bits (acc_code), and the variable branch (at a token whose argument is at most B), the negation
  branch and the nil branch of the dispatch term of the slot compiler have value bound W (cr_c0, cr_neg, cr_c5).
    * capB, cap_le, cap_wires, acc_code, cr_dflt, cr_c0, cr_c5, cr_neg.
  CIC dependence: none.
-/
import found.Pnp3427
namespace Found.Pnp3428
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3023 (topS restS)
open Found.Pnp3025 (TokT Ops cS c0 c1 c5 envS den_c1 den_c5)
open Found.Pnp3332 (WR SR)
open Found.Pnp3336 (crTy encC crOps)
open Found.Pnp3383 (sB wB)
open Found.Pnp3402 (CapV)
open Found.Pnp3426 (vb_c0 vb_c1 vb_c5)
open Found.Pnp3427 (vb_opVar vb_opNil vb_opDflt top_cap rest_mem rest_len out_code den_c0g)

/-- the code bound of a fold value within the caps. -/
def capB (T G B K Sc Kw D : Nat) : Nat :=
  (Sc * (2 * sB T G B K + 2) + 2) + (Sc * (2 * sB T G B K + 2) + 2) + 2 +
    ((Kw * (2 * wB B + 2) + 2) + (Kw * (2 * wB B + 2) + 2) + 2 + (6 * D + 2))

theorem cap_le (T G1 B K Sc Kw D : Nat) (hG : 3 <= G1) (v : Ty.D crTy) (h : CapV T G1 B K Sc Kw D v) :
    (cV (vc crTy v)).length <= capB T G1 B K Sc Kw D := Found.Pnp3402.cap_code T G1 B K Sc Kw D hG v h

/-- the output wires of a capped value point at most at B. -/
theorem cap_wires (T G1 B K Sc Kw D : Nat) (v : Ty.D crTy) (h : CapV T G1 B K Sc Kw D v) : forall w : WR, List.Mem w v.2.1 -> w.1.1 <= B := by
  have ⟨S, Wl, d, e, _, hWl, _⟩ := h
  rw [e]
  exact hWl.1

variable {G : List Ty}

section
variable (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G)
  (T G1 B K Sc Kw D c Ls W : Nat) (acc : List (Ty.D crTy)) (tok : Nat × Nat) (tl : List (Nat × Nat))

/-- **the code of a capped stack.** -/
theorem acc_code (hG : 3 <= G1) (hst : forall v, List.Mem v acc -> CapV T G1 B K Sc Kw D v) (hlen : acc.length <= Ls)
    (hc : capB T G1 B K Sc Kw D <= c) (hW : (Ls + 1) * (2 * c + 2) + 2 <= W) : (cV (vc (.list crTy) acc)).length <= W := by
  show (cV (vcL (vc crTy) acc)).length <= W
  exact Nat.le_trans (Found.Pnp3090.vcL_le (vc crTy) c acc (fun a ha => Nat.le_trans (cap_le T G1 B K Sc Kw D hG a (hst a ha)) hc))
    (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans hlen (Nat.le_succ Ls))) 2) hW)

/-- the default value has value bound W. -/
theorem cr_dflt (hG : 3 <= G1) (hc : capB T G1 B K Sc Kw D <= c) (hcW : c <= W) : VB W (crOps R psL tab).opDflt r :=
  vb_opDflt R psL tab r W (Nat.le_trans (Nat.le_trans
    (cap_le T G1 B K Sc Kw D hG _ (Found.Pnp3423.dflt_cap T G1 B K Sc Kw D R psL tab r)) hc) hcW)

/-- **the variable branch on a capped stack.** -/
theorem cr_c0 (hG : 3 <= G1) (hst : forall v, List.Mem v acc -> CapV T G1 B K Sc Kw D v) (hlen : acc.length <= Ls)
    (hc : capB T G1 B K Sc Kw D <= c) (hcW : c <= W) (hW : (Ls + 1) * (2 * c + 2) + 2 <= W)
    (htok : (cV (vc TokT tok)).length <= W) (hi : Nat.le tok.2 B) (hKw : 1 <= Kw) :
    VB W (c0 (crOps R psL tab)) (envS r acc tok tl) := by
  have hx := Nat.le_trans (cap_le T G1 B K Sc Kw D hG _ (Found.Pnp3423.var_cap T G1 B K Sc Kw D R psL tab r tok.2 hi hKw)) hc
  refine vb_c0 W (crOps R psL tab) r acc tok tl ?_ (acc_code T G1 B K Sc Kw D c Ls W acc hG hst hlen hc hW) htok
    (vb_opVar R psL tab r W tok.2 (Nat.le_trans hx hcW))
  exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc (.list crTy) x)).length)
    (den_c0g (crOps R psL tab) r acc tok tl)))
    (Nat.le_trans (out_code crTy c Ls _ acc hx
      (fun a ha => Nat.le_trans (cap_le T G1 B K Sc Kw D hG a (hst a ha)) hc) hlen) hW)

/-- **the nil branch on a capped stack.** -/
theorem cr_c5 (hG : 3 <= G1) (hst : forall v, List.Mem v acc -> CapV T G1 B K Sc Kw D v) (hlen : acc.length <= Ls)
    (hc : capB T G1 B K Sc Kw D <= c) (hcW : c <= W) (hW : (Ls + 1) * (2 * c + 2) + 2 <= W) :
    VB W (c5 (crOps R psL tab)) (envS r acc tok tl) := by
  have hx := Nat.le_trans (cap_le T G1 B K Sc Kw D hG _ (Found.Pnp3423.nil_cap T G1 B K Sc Kw D R psL tab r)) hc
  refine vb_c5 W (crOps R psL tab) r acc tok tl ?_ (acc_code T G1 B K Sc Kw D c Ls W acc hG hst hlen hc hW)
    (vb_opNil R psL tab r W (Nat.le_trans hx hcW))
  exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc (.list crTy) x)).length)
    (den_c5 (crOps R psL tab) r acc tok tl)))
    (Nat.le_trans (out_code crTy c Ls _ acc hx
      (fun a ha => Nat.le_trans (cap_le T G1 B K Sc Kw D hG a (hst a ha)) hc) hlen) hW)

/-- **the negation branch on a capped stack.** -/
theorem cr_neg (hG : 3 <= G1) (hst : forall v, List.Mem v acc -> CapV T G1 B K Sc Kw D v) (hlen : acc.length <= Ls)
    (hc : capB T G1 B K Sc Kw D <= c) (hcW : c <= W) (hW : (Ls + 1) * (2 * c + 2) + 2 <= W)
    (h8 : 8 <= W) (hWB : wB B <= W) :
    VB W (c1 (crOps R psL tab).opNeg (crOps R psL tab)) (envS r acc tok tl) := by
  have htop := top_cap R psL tab r T G1 B K Sc Kw D acc hst
  have hx := Nat.le_trans (cap_le T G1 B K Sc Kw D hG _ (Found.Pnp3404.neg_cap T G1 B K Sc Kw D R psL tab r _ htop)) hc
  refine vb_c1 W (crOps R psL tab) r acc tok tl (crOps R psL tab).opNeg ?_
    (acc_code T G1 B K Sc Kw D c Ls W acc hG hst hlen hc hW) (cr_dflt R psL tab r T G1 B K Sc Kw D c W hG hc hcW)
    (Found.Pnp3404.vb_neg W B h8 hWB R psL tab r _ (Nat.le_trans (Nat.le_trans (cap_le T G1 B K Sc Kw D hG _ htop) hc) hcW)
      (cap_wires T G1 B K Sc Kw D _ htop) (Nat.le_trans hx hcW))
  exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc (.list crTy) x)).length)
    (den_c1 (crOps R psL tab).opNeg (crOps R psL tab) r acc tok tl)))
    (Nat.le_trans (out_code crTy c Ls _ (restS acc) hx
      (fun a ha => Nat.le_trans (cap_le T G1 B K Sc Kw D hG a (hst a (rest_mem a acc ha))) hc)
      (Nat.le_trans (rest_len acc) hlen)) hW)

end

end Found.Pnp3428

#print axioms Found.Pnp3428.cap_le
#print axioms Found.Pnp3428.cap_wires
#print axioms Found.Pnp3428.acc_code
#print axioms Found.Pnp3428.cr_dflt
#print axioms Found.Pnp3428.cr_c0
#print axioms Found.Pnp3428.cr_c5
#print axioms Found.Pnp3428.cr_neg
