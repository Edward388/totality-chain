/-
  lib/SlantLin.lean — T46 shared library: the slant product is linear in the chain (agent1 SC S4h).
    sl_app     θ / (γ1' ++ γ2') = θ / γ1' + θ / γ2'
    sl_scl     θ / (c γ') = c (θ / γ')
    sl_nil     θ / [] = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Slant
import lib.EZChainLin

namespace LibSlantLin
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibShufSign LibEZChain LibEZChainLin LibSlant

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat)

theorem sl_nil (P Q : Nat) (θ : List Nat → R) (a : List Nat) : sl K pr P Q θ [] a = K.zero := rfl

theorem sl_app (P Q : Nat) (θ : List Nat → R) (γ1 γ2 : Chn R) (a : List Nat) :
    sl K pr P Q θ (γ1 ++ γ2) a = K.add (sl K pr P Q θ γ1 a) (sl K pr P Q θ γ2 a) :=
  sum_append (toSemi K) _ γ1 γ2

theorem sl_scl (P Q : Nat) (θ : List Nat → R) (c : R) (γ' : Chn R) (a : List Nat) :
    sl K pr P Q θ (scl K c γ') a = K.mul c (sl K pr P Q θ γ' a) := by
  show sum (toSemi K) _ (γ'.map _) = _
  rw [sum_map]
  refine Eq.trans ?_ (mul_sum (toSemi K) c _ γ').symm
  exact sum_ext (toSemi K) _ _ (fun e' => by
    show K.mul (K.mul c e'.2) (ezp K pr P Q θ a e'.1) = K.mul c (K.mul e'.2 (ezp K pr P Q θ a e'.1)); lib_ring) γ'

end LibSlantLin

#print axioms LibSlantLin.sl_nil
#print axioms LibSlantLin.sl_app
#print axioms LibSlantLin.sl_scl
