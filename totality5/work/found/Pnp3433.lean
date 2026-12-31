/-
  T330 piece 3433. found/Pnp3433 -- chain 3, step 18t-11h-20x(c5a): the tokens and the stacks of the real run.
  Every token of a formula f has an argument at most B, and a token of tag at least 4 has an argument m with Rg m,
  when the variables of f are below n <= B + 1, every modulus m of f is at most B with Rg m, and Rg 0 holds (tok_ok;
  the tokens are (0, i), (1, 0), (2, 0), (3, 0), (4, m), (5, 0), (6, 0)). The head of a suffix of the reversed token
  list is a token (suf_tok). Every stack the slot compiler meets on the tokens of a formula with QA, started from a
  stack within the caps of Pnp3402, has all entries within these caps and at most |st| + |tokens| entries (stack_cap).
    * TokP, tok_ok, tok_okL, suf_tok, stack_cap.
  CIC dependence: none.
-/
import found.Pnp3402
import found.Pnp3399
import found.Pnp3420
import found.Pnp338
namespace Found.Pnp3433
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2989 (revS)
open Found.Pnp815 (AF AFL)
open Found.Pnp3023 (tkA tkAL)
open Found.Pnp3025 (TokT alOf)
open Found.Pnp3336 (crTy crOps)
open Found.Pnp3375 (accF)
open Found.Pnp3390 (IsSuf)
open Found.Pnp3393 (AllP)
open Found.Pnp3398 (QA)
open Found.Pnp3402 (CapV TC)
open LibAccToLC (VarsOK VarsOKL)
open LibAccPrimeList (ModsOK ModsOKL)

/-- the property of a token: its argument is at most B, and Rg holds of it when the tag is at least 4. -/
def TokP (B : Nat) (Rg : Nat -> Prop) (t : Nat × Nat) : Prop := t.2 <= B /\ (0 + 4 <= t.1 -> Rg t.2)

theorem not4 (k : Nat) (hk : k <= 3) (h : 0 + 4 <= k) : False := Nat.not_succ_le_self 3 (Nat.le_trans h hk)

theorem consP (B : Nat) (Rg : Nat -> Prop) (t0 : Nat × Nat) (r : List (Nat × Nat)) (h0 : TokP B Rg t0)
    (hr : forall t, List.Mem t r -> TokP B Rg t) : forall t, List.Mem t (t0 :: r) -> TokP B Rg t := fun t ht => by
  cases ht with
  | head => exact h0
  | tail _ h' => exact hr t h'

mutual
/-- **the tokens of a formula.** -/
theorem tok_ok (B n : Nat) (Rg : Nat -> Prop) (hn : n <= B + 1) (h0 : Rg 0) : forall (f : AF) (r : List (Nat × Nat)),
    VarsOK n f -> ModsOK (fun m => m <= B /\ Rg m) f -> (forall t, List.Mem t r -> TokP B Rg t) ->
    forall t, List.Mem t (tkA f r) -> TokP B Rg t
  | .var i, r, hv, _, hr => consP B Rg (0, i) r ⟨Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hv hn), fun h => (not4 0 (Nat.zero_le 3) h).elim⟩ hr
  | .neg f, r, hv, hm, hr => tok_ok B n Rg hn h0 f ((1, 0) :: r) hv hm
      (consP B Rg (1, 0) r ⟨Nat.zero_le B, fun h => (not4 1 (Nat.le_add_left 1 2) h).elim⟩ hr)
  | .andG l, r, hv, hm, hr => tok_okL B n Rg hn h0 l ((2, 0) :: r) hv hm
      (consP B Rg (2, 0) r ⟨Nat.zero_le B, fun h => (not4 2 (Nat.le_add_left 2 1) h).elim⟩ hr)
  | .orG l, r, hv, hm, hr => tok_okL B n Rg hn h0 l ((3, 0) :: r) hv hm
      (consP B Rg (3, 0) r ⟨Nat.zero_le B, fun h => (not4 3 (Nat.le_refl 3) h).elim⟩ hr)
  | .modG m l, r, hv, hm, hr => tok_okL B n Rg hn h0 l ((4, m) :: r) hv hm.2
      (consP B Rg (4, m) r ⟨hm.1.1, fun _ => hm.1.2⟩ hr)
theorem tok_okL (B n : Nat) (Rg : Nat -> Prop) (hn : n <= B + 1) (h0 : Rg 0) : forall (l : AFL) (r : List (Nat × Nat)),
    VarsOKL n l -> ModsOKL (fun m => m <= B /\ Rg m) l -> (forall t, List.Mem t r -> TokP B Rg t) ->
    forall t, List.Mem t (tkAL l r) -> TokP B Rg t
  | .nil, r, _, _, hr => consP B Rg (5, 0) r ⟨Nat.zero_le B, fun _ => h0⟩ hr
  | .cons f l, r, hv, hm, hr => tok_okL B n Rg hn h0 l (tkA f ((6, 0) :: r)) hv.2 hm.2
      (tok_ok B n Rg hn h0 f ((6, 0) :: r) hv.1 hm.1 (consP B Rg (6, 0) r ⟨Nat.zero_le B, fun _ => h0⟩ hr))
end

/-- **the head of a suffix of the reversed list is an entry of the list.** -/
theorem suf_tok {A : Type} (X : List A) (a : A) (tl : List A) (hu : IsSuf (a :: tl) (revS X)) : List.Mem a X := by
  have ⟨w, e⟩ := Found.Pnp3394.suf_pre (a :: tl) _ hu
  have e' : revS (a :: tl) ++ w = X := e.trans (Found.Pnp2996.revG_revG (A := A) X)
  rw [<- e']
  exact Found.Pnp338.mem_app_l a _ w (Found.Pnp338.mem_app_r a (revS tl) [a] (List.Mem.head _))

section
variable {G0 : List Ty} (tab : Tm G0 (.list (.list (.prod .nat .nat)))) (r : Env G0) (fac : Nat -> List (Nat × Nat))
  (n G1 K A D Z : Nat)

/-- **the stacks of the real run are within the caps.** -/
theorem stack_cap (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (f : AF) (hf : QA tab r fac n G1 K A D Z f)
    (st : List (Ty.D crTy)) (hst : forall a, List.Mem a st -> CapV (TC D (den R r) (den psL r)) G1 (Z * (A + 1) + n) K (Z * (A + 1)) (K + 1) D a)
    (u : List (Nat × Nat)) (hu : IsSuf u (revS (tkA f []))) :
    (forall v, List.Mem v (accF (crOps R psL tab) r st u) -> CapV (TC D (den R r) (den psL r)) G1 (Z * (A + 1) + n) K (Z * (A + 1)) (K + 1) D v) /\
      (accF (crOps R psL tab) r st u).length <= st.length + (tkA f []).length := by
  have ⟨w, e⟩ := Found.Pnp3394.suf_pre u _ hu
  have e' : revS u ++ w = tkA f [] := e.trans (Found.Pnp2996.revG_revG (A := Nat × Nat) (tkA f []))
  have ⟨Y, e1, e2⟩ := Found.Pnp3394.acc_sub (crOps R psL tab) r st f u hu
  have hlen : (accF (crOps R psL tab) r st u).length <= st.length + (tkA f []).length := by
    have hp : (revS u).length <= (tkA f []).length := by
      rw [<- e', Found.Pnp2467.len_app]
      exact Nat.le_add_right _ _
    exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (Found.Pnp3394.accF_run (crOps R psL tab) r st u)))
      (Nat.le_trans (Found.Pnp3399.len_runSt _ (revS u) st) (Nat.add_le_add_left hp _))
  refine ⟨fun v hv => ?_, hlen⟩
  rw [e1] at hv
  cases Found.Pnp3420.mem_app_or v Y st hv with
  | inl a => exact Found.Pnp3402.part_cap tab r fac n G1 K A D Z R psL f hf v (Found.Pnp3399.allP_mem _ Y e2 v a)
  | inr a => exact hst v a
end

end Found.Pnp3433

#print axioms Found.Pnp3433.not4
#print axioms Found.Pnp3433.consP
#print axioms Found.Pnp3433.tok_ok
#print axioms Found.Pnp3433.tok_okL
#print axioms Found.Pnp3433.suf_tok
#print axioms Found.Pnp3433.stack_cap
