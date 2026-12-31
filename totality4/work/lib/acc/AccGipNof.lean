/-
  lib/acc/AccGipNof.lean — T46 shared library, P vs NP cell 5' (round 1563, route E1 step 4). NOF hardness moves from
  generalized inner product to W5. piG K x is the W5 input of the GIP automaton (AccGipW5) on the dual-rail inputs
  of x; edge bit t only reads x at the layer dv 25 t (pi_loc), and its reachability 0 -> 0 after (K + 1) r layers is
  not GIP (rch_piG). So a sum protocol for the reachability bit under the partition t |-> part (dv 25 t) is one for
  GIP under part (gip_noprot_w5), and symlb_of_gip: ¬ SumProt part s (2^s) (gip · K r) ⇒ SymLB ((K + 1) r) s.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGipW5
import lib.acc.AccSymNof
namespace LibAccGipNof
set_option autoImplicit false
open LibMod (dv)
open LibAccW5Reach (rch)
open LibAccW5Sub (xP)
open LibAccW5Lit (dr cstL cvL ixL lit_ok dr_cond)
open LibAccW5Dfa (Ef run dfa_w5)
open LibAccGipW5 (gstep gstep_lt gip run_row beq0)
open LibAccNofFanin (SumProt)

/-- the W5 input of the GIP automaton. -/
def piG (K : Nat) (x : Nat → Bool) : Nat → Bool :=
  xP (cstL (Ef (gstep K))) (cvL (Ef (gstep K))) (ixL (Ef (gstep K))) (dr x)

/-- **pi_loc**: edge bit t reads x only at layer dv 25 t. -/
theorem pi_loc (K : Nat) (x x' : Nat → Bool) (t : Nat) (h : x (dv 25 t) = x' (dv 25 t)) : piG K x t = piG K x' t := by
  unfold piG xP ixL
  rw [dr_cond, dr_cond, h]

/-- **rch_piG**: reachability 0 -> 0 after (K + 1) r layers is not GIP. -/
theorem rch_piG (K r : Nat) (x : Nat → Bool) : rch (piG K x) ((K + 1) * r) 0 0 = !(gip x K r) := by
  rw [dfa_w5 (gstep K) (fun l u a ha => gstep_lt K l u a ha) x (piG K x)
    (fun i a b ha hb => lit_ok (Ef (gstep K)) x i a b ha hb) 0 (Nat.zero_lt_succ 4) ((K + 1) * r) 0 (Nat.zero_lt_succ 4),
    run_row, beq0]

/-- **gip_noprot_w5**: NOF hardness of GIP gives NOF hardness of the W5 reachability bit. -/
theorem gip_noprot_w5 (part : Nat → Nat) (K r s S : Nat) (hard : ¬ SumProt part s S (fun x => gip x K r)) :
    ¬ SumProt (fun t => part (dv 25 t)) s S (fun X => rch X ((K + 1) * r) 0 0) := fun hp =>
  match hp with
  | ⟨c, h, hsee, hle, hF⟩ => hard ⟨fun j x => c j (piG K x), fun v => !(h v),
      fun j x x' hx => hsee j _ _ (fun t ht => pi_loc K x x' t (hx (dv 25 t) ht)),
      fun j x => hle j _,
      fun x => by
        have e : rch (piG K x) ((K + 1) * r) 0 0 = h _ := hF (piG K x)
        show gip x K r = !(h _)
        rw [← e, rch_piG]
        cases gip x K r <;> rfl⟩

/-- **symlb_of_gip**: NOF hardness of GIP_{K+1} on r rows gives SymLB on (K + 1) r layers. -/
theorem symlb_of_gip (part : Nat → Nat) (K r s : Nat) (hard : ¬ SumProt part s (2 ^ s) (fun x => gip x K r)) :
    LibAccDepRedU.SymLB ((K + 1) * r) s :=
  LibAccSymNof.symlb_of_noprot _ _ s (gip_noprot_w5 part K r s _ hard)

end LibAccGipNof

#print axioms LibAccGipNof.pi_loc
#print axioms LibAccGipNof.rch_piG
#print axioms LibAccGipNof.gip_noprot_w5
#print axioms LibAccGipNof.symlb_of_gip
