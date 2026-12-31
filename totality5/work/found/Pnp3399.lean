/-
  T330 piece 3399. found/Pnp3399 -- chain 3, step 18t-11h-20w: the stack-code hypothesis of vb_runS for the compiler fold.
  A stack step adds at most one entry (len_step), so a run of p tokens from st leaves at most |st| + |p| entries
  (len_runSt). For the compiler fold crOps of Pnp3336 over the tokens of a formula f with QA of Pnp3398, every stack met
  by the token run is part values of f on top of the start stack (acc_sub of Pnp3394), every part value has code at
  most CB (part_code), and the start stack entries are assumed to have code at most CB. So the code of every such
  stack is at most (|st| + |tkA f []|) (2 CB + 2) + 2 (hc_cr): exactly the hypothesis hc of vb_runS (Pnp3390).
    * len_restS, len_step, len_runSt, allP_of, allP_mem, hc_cr.
  CIC dependence: none.
-/
import found.Pnp3398
import found.Pnp682
namespace Found.Pnp3399
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp815 (AF)
open Found.Pnp2989 (revS)
open Found.Pnp3023 (Alg stepS runSt restS tkA)
open Found.Pnp3025 (alOf)
open Found.Pnp3336 (crTy crOps)
open Found.Pnp3375 (accF)
open Found.Pnp3390 (IsSuf)
open Found.Pnp3393 (AllP)
open Found.Pnp3398 (QA CB)

theorem len_restS {V : Type} : forall st : List V, (restS st).length <= st.length
  | [] => Nat.le_refl 0
  | _ :: s => Nat.le_succ s.length

/-- a stack step adds at most one entry. -/
theorem len_step {V : Type} (al : Alg V) (st : List V) : forall t : Nat × Nat, (stepS al st t).length <= st.length + 1
  | (0, _) => Nat.le_refl _
  | (1, _) => Nat.succ_le_succ (len_restS st)
  | (2, _) => Nat.succ_le_succ (len_restS st)
  | (3, _) => Nat.succ_le_succ (len_restS st)
  | (4, _) => Nat.succ_le_succ (len_restS st)
  | (5, _) => Nat.le_refl _
  | (6, _) => Nat.succ_le_succ (Nat.le_trans (len_restS _) (len_restS st))
  | (_ + 7, _) => Nat.le_succ _

/-- **a run of p tokens leaves at most |st| + |p| entries.** -/
theorem len_runSt {V : Type} (al : Alg V) : forall (p : List (Nat × Nat)) (st : List V),
    (runSt al st p).length <= st.length + p.length
  | [], _ => Nat.le_refl _
  | t :: p, st => by
    show (runSt al (stepS al st t) p).length <= st.length + (p.length + 1)
    rw [Found.Pnp682.e1]
    exact Nat.le_trans (len_runSt al p (stepS al st t)) (Nat.add_le_add_right (len_step al st t) _)

theorem allP_of {V : Type} (P : V -> Prop) : forall l : List V, (forall a, List.Mem a l -> P a) -> AllP P l
  | [], _ => True.intro
  | a :: l, h => ⟨h a (List.Mem.head l), allP_of P l (fun b hb => h b (List.Mem.tail a hb))⟩

theorem allP_mem {V : Type} (P : V -> Prop) : forall l : List V, AllP P l -> forall a, List.Mem a l -> P a
  | [], _, _, hm => by cases hm
  | _ :: l, h, a, hm => by
    cases hm with
    | head => exact h.1
    | tail _ h' => exact allP_mem P l h.2 a h'

section
variable {G0 : List Ty} (tab : Tm G0 (.list (.list (.prod .nat .nat)))) (r : Env G0) (fac : Nat -> List (Nat × Nat))
  (n G K A D Z : Nat)

/-- **the stack-code hypothesis of vb_runS for the compiler fold over the tokens of f.** -/
theorem hc_cr (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (hG : 3 <= G) (f : AF) (hf : QA tab r fac n G K A D Z f)
    (st : List (Ty.D crTy)) (hst : forall a, List.Mem a st -> (cV (vc crTy a)).length <= CB n G K A D Z (den R r) (den psL r))
    (u : List (Nat × Nat)) (hu : IsSuf u (revS (tkA f []))) :
    (cV (vc (.list crTy) (accF (crOps R psL tab) r st u))).length <=
      (st.length + (tkA f []).length) * (2 * CB n G K A D Z (den R r) (den psL r) + 2) + 2 := by
  have ⟨w, e⟩ := Found.Pnp3394.suf_pre u _ hu
  have e' : revS u ++ w = tkA f [] := e.trans (Found.Pnp2996.revG_revG (A := Nat × Nat) (tkA f []))
  have ⟨Y, e1, e2⟩ := Found.Pnp3394.acc_sub (crOps R psL tab) r st f u hu
  have hY := Found.Pnp3397.all_B (alOf (crOps R psL tab) r) (QA tab r fac n G K A D Z)
    (Found.Pnp3398.QL tab r fac n G K A D Z)
    (fun v => (cV (vc crTy v)).length <= CB n G K A D Z (den R r) (den psL r)) (Found.Pnp3398.down_Q tab r fac n G K A D Z)
    (fun g hg => Found.Pnp3398.val_A tab r fac n G K A D Z R psL hG g hg)
    (fun l hl => Found.Pnp3398.val_L tab r fac n G K A D Z R psL hG l hl) f hf Y e2
  have hlen : (accF (crOps R psL tab) r st u).length <= st.length + (tkA f []).length := by
    have hp : (revS u).length <= (tkA f []).length := by
      rw [<- e', Found.Pnp2467.len_app]
      exact Nat.le_add_right _ _
    exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (Found.Pnp3394.accF_run (crOps R psL tab) r st u)))
      (Nat.le_trans (len_runSt _ (revS u) st) (Nat.add_le_add_left hp _))
  show (cV (vcL (vc crTy) (accF (crOps R psL tab) r st u))).length <= _
  refine Nat.le_trans (Found.Pnp3090.vcL_le (vc crTy) _ _ ?_) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 2)
  rw [e1]
  intro a ha
  have hall : AllP (fun v => (cV (vc crTy v)).length <= CB n G K A D Z (den R r) (den psL r)) (Y ++ st) :=
    Found.Pnp3393.allP_app _ Y st hY (allP_of _ st hst)
  exact allP_mem _ _ hall a ha
end

end Found.Pnp3399

#print axioms Found.Pnp3399.len_restS
#print axioms Found.Pnp3399.len_step
#print axioms Found.Pnp3399.len_runSt
#print axioms Found.Pnp3399.allP_of
#print axioms Found.Pnp3399.allP_mem
#print axioms Found.Pnp3399.hc_cr
