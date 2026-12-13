/-
  T330 piece 1093. found/Pnp1093 -- the hierarchy over P_RM collapses if NP_RM is inside P_RM
  (route (a)-3: a SigK (k + 1) language is an existential bounded quantifier over the complement of
  a SigK k language; when the SigK k language is in P_RM, so is its complement (Pnp1010 bf_not), so
  the SigK (k + 1) language is in NP_RM, hence in P_RM by the hypothesis; induction on k). Read
  backwards: one language at any level outside P_RM separates NP_RM from P_RM.

  inP_not, ph_collapse, sep_of_sig.
    * inP_not, ph_collapse, sep_of_sig.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1089

namespace Found.Pnp1093

open Found.Owf4 (InPrm InNPrm)
open Found.Pnp914 (SigK)
open Found.Pnp267 (T)

/-- The complement of a P_RM language is in P_RM. -/
theorem inP_not (V : List Bool -> Bool) (h : InPrm V) : InPrm (fun z => !(V z)) :=
  match h with
  | ⟨D, e, hD⟩ =>
    Found.Pnp1062.inP_bf _ (Found.Pnp1010.bf_not T _
      (Found.Owf219.cf_ext T _ _ (Found.Pnp1062.bf_dec V D e hD (fun z => z) (Found.Owf219.cf_id T))
        (fun _ _ => rfl)))

/-- If NP_RM is inside P_RM, every level of the hierarchy is inside P_RM. -/
theorem ph_collapse (h : forall L, InNPrm L -> InPrm L) : forall (k : Nat) (L : List Bool -> Bool), SigK k L -> InPrm L
  | 0, _, hL => hL
  | k + 1, L, ⟨V, b, hV, hL⟩ => h L ⟨fun z => !(V z), b, inP_not V (ph_collapse h k V hV), hL⟩

/-- A language at some level outside P_RM separates NP_RM from P_RM. -/
theorem sep_of_sig (k : Nat) (L : List Bool -> Bool) (hL : SigK k L) (hn : InPrm L -> False) :
    (forall L, InNPrm L -> InPrm L) -> False :=
  fun h => hn (ph_collapse h k L hL)

end Found.Pnp1093

#print axioms Found.Pnp1093.inP_not
#print axioms Found.Pnp1093.ph_collapse
#print axioms Found.Pnp1093.sep_of_sig
