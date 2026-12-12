/-
  lib/EZChainLin.lean — T46 shared library: bilinearity of the Eilenberg–Zilber product of chains in the pairing
  (agent1 SC S4e/S4h).
    ezc_app_l      (γ1 ++ γ2) ×_EZ γ' = γ1 ×_EZ γ' ++ γ2 ×_EZ γ'
    ev_ezc_app_r   ⟨θ, γ ×_EZ (γ1' ++ γ2')⟩ = ⟨θ, γ ×_EZ γ1'⟩ + ⟨θ, γ ×_EZ γ2'⟩
    scl            scaling a chain by c
    ev_ezc_scl_l, ev_ezc_scl_r   ⟨θ, (cγ) ×_EZ γ'⟩ = c ⟨θ, γ ×_EZ γ'⟩ = ⟨θ, γ ×_EZ (cγ')⟩
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZChain

namespace LibEZChainLin
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibShufPath LibAWEZ LibShufSign LibEZChain

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat)

theorem app_assoc {α : Type} : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc a b c)

theorem ezc_app_l (P Q : Nat) (γ' : Chn R) : ∀ γ1 γ2 : Chn R,
    ezc K pr P Q (γ1 ++ γ2) γ' = ezc K pr P Q γ1 γ' ++ ezc K pr P Q γ2 γ'
  | [], _ => rfl
  | e :: γ1, γ2 => by
    show ezr K pr P Q e γ' ++ ezc K pr P Q (γ1 ++ γ2) γ' = (ezr K pr P Q e γ' ++ ezc K pr P Q γ1 γ') ++ _
    rw [ezc_app_l P Q γ' γ1 γ2, app_assoc]

theorem ev_ezc_app_r (P Q : Nat) (θ : List Nat → R) (γ1' γ2' : Chn R) : ∀ γ : Chn R,
    ev K θ (ezc K pr P Q γ (γ1' ++ γ2')) = K.add (ev K θ (ezc K pr P Q γ γ1')) (ev K θ (ezc K pr P Q γ γ2'))
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | e :: γ => by
    show ev K θ (ezr K pr P Q e (γ1' ++ γ2') ++ ezc K pr P Q γ (γ1' ++ γ2'))
      = K.add (ev K θ (ezr K pr P Q e γ1' ++ ezc K pr P Q γ γ1')) (ev K θ (ezr K pr P Q e γ2' ++ ezc K pr P Q γ γ2'))
    rw [ev_app, ev_app, ev_app, ev_ezc_app_r P Q θ γ1' γ2' γ, ev_ezr, ev_ezr, ev_ezr,
      sum_append (toSemi K) _ γ1' γ2']
    show K.add (K.add _ _) (K.add _ _) = K.add (K.add _ _) (K.add _ _)
    lib_ring

/-- scaling a chain. -/
def scl (c : R) (γ : Chn R) : Chn R := γ.map (fun e => (e.1, K.mul c e.2))

theorem ev_ezc_scl_l (P Q : Nat) (θ : List Nat → R) (c : R) (γ' : Chn R) : ∀ γ : Chn R,
    ev K θ (ezc K pr P Q (scl K c γ) γ') = K.mul c (ev K θ (ezc K pr P Q γ γ'))
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | e :: γ => by
    show ev K θ (ezr K pr P Q (e.1, K.mul c e.2) γ' ++ ezc K pr P Q (scl K c γ) γ')
      = K.mul c (ev K θ (ezr K pr P Q e γ' ++ ezc K pr P Q γ γ'))
    rw [ev_app, ev_app, ev_ezc_scl_l P Q θ c γ' γ, ev_ezr, ev_ezr]
    have : sum (toSemi K) (fun e' => K.mul (K.mul (K.mul c e.2) e'.2) (ezp K pr P Q θ e.1 e'.1)) γ'
        = K.mul c (sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q θ e.1 e'.1)) γ') := by
      refine Eq.trans ?_ (mul_sum (toSemi K) c _ γ').symm
      exact sum_ext (toSemi K) _ _ (fun e' => by
        show K.mul (K.mul (K.mul c e.2) e'.2) (ezp K pr P Q θ e.1 e'.1)
          = K.mul c (K.mul (K.mul e.2 e'.2) (ezp K pr P Q θ e.1 e'.1)); lib_ring) γ'
    show K.add (sum (toSemi K) (fun e' => K.mul (K.mul (K.mul c e.2) e'.2) (ezp K pr P Q θ e.1 e'.1)) γ') _ = _
    rw [this]
    show _ = K.mul c (K.add _ _)
    lib_ring

theorem ev_ezc_scl_r (P Q : Nat) (θ : List Nat → R) (c : R) (γ' : Chn R) : ∀ γ : Chn R,
    ev K θ (ezc K pr P Q γ (scl K c γ')) = K.mul c (ev K θ (ezc K pr P Q γ γ'))
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | e :: γ => by
    show ev K θ (ezr K pr P Q e (scl K c γ') ++ ezc K pr P Q γ (scl K c γ'))
      = K.mul c (ev K θ (ezr K pr P Q e γ' ++ ezc K pr P Q γ γ'))
    rw [ev_app, ev_app, ev_ezc_scl_r P Q θ c γ' γ, ev_ezr, ev_ezr]
    have : sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q θ e.1 e'.1)) (scl K c γ')
        = K.mul c (sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q θ e.1 e'.1)) γ') := by
      show sum (toSemi K) _ (γ'.map _) = _
      rw [sum_map]
      refine Eq.trans ?_ (mul_sum (toSemi K) c _ γ').symm
      exact sum_ext (toSemi K) _ _ (fun e' => by
        show K.mul (K.mul e.2 (K.mul c e'.2)) (ezp K pr P Q θ e.1 e'.1)
          = K.mul c (K.mul (K.mul e.2 e'.2) (ezp K pr P Q θ e.1 e'.1)); lib_ring) γ'
    rw [this]
    show K.add _ _ = K.mul c (K.add _ _)
    lib_ring

end LibEZChainLin

#print axioms LibEZChainLin.app_assoc
#print axioms LibEZChainLin.ezc_app_l
#print axioms LibEZChainLin.ev_ezc_app_r
#print axioms LibEZChainLin.ev_ezc_scl_l
#print axioms LibEZChainLin.ev_ezc_scl_r
