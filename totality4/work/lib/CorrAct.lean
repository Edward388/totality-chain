/-
  lib/CorrAct.lean — T46 shared library: the action of a decomposed correspondence by slant product is its Künneth
  matrix (agent1 SC S4h). If Γ = Σ_(k<m) Σ_(l<n) c_kl φ_k × ψ_l pointwise (φ_k normalized) and ⟨ψ_l, γ'_j⟩ = δ_lj,
  then (Γ / γ'_j)(a) = Σ_k c_kj φ_k(a).
    sl_ext, sl_add, sl_mul, sl_ns   the slant product is linear in the cochain
    corr_act                        Γ / γ'_j = Σ_k c_kj φ_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Slant
import lib.KunMatrix

namespace LibCorrAct
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibCrossProd LibNormCochain LibShufPath LibAWEZ LibShufSign
  LibEZChain LibKunMatrix LibSlant

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat)

theorem sl_ext (P Q : Nat) (θ θ' : List Nat → R) (h : ∀ σ, θ σ = θ' σ) (γ' : Chn R) (a : List Nat) :
    sl K pr P Q θ γ' a = sl K pr P Q θ' γ' a :=
  sum_ext (toSemi K) _ _ (fun e' => by
    show K.mul e'.2 (sum (toSemi K) (fun w => K.mul (ssg K w) (θ (walk pr a e'.1 w))) (sh (P + Q) P))
      = K.mul e'.2 (sum (toSemi K) (fun w => K.mul (ssg K w) (θ' (walk pr a e'.1 w))) (sh (P + Q) P))
    rw [sum_ext (toSemi K) _ _ (fun w => by
      show K.mul (ssg K w) (θ (walk pr a e'.1 w)) = K.mul (ssg K w) (θ' (walk pr a e'.1 w)); rw [h]) _]) γ'

theorem ezp_add (P Q : Nat) (θ θ' : List Nat → R) (a b : List Nat) :
    ezp K pr P Q (fun σ => K.add (θ σ) (θ' σ)) a b = K.add (ezp K pr P Q θ a b) (ezp K pr P Q θ' a b) := by
  show sum (toSemi K) (fun w => K.mul (ssg K w) (K.add (θ (walk pr a b w)) (θ' (walk pr a b w)))) (sh (P + Q) P) = _
  refine Eq.trans (sum_ext (toSemi K) _ (fun w => (toSemi K).add (K.mul (ssg K w) (θ (walk pr a b w)))
    (K.mul (ssg K w) (θ' (walk pr a b w)))) (fun w => by
      show _ = K.add _ _; lib_ring) _) ?_
  exact sum_add (toSemi K) _ _ _

theorem ezp_mul (P Q : Nat) (c : R) (θ : List Nat → R) (a b : List Nat) :
    ezp K pr P Q (fun σ => K.mul c (θ σ)) a b = K.mul c (ezp K pr P Q θ a b) := by
  show sum (toSemi K) (fun w => K.mul (ssg K w) (K.mul c (θ (walk pr a b w)))) (sh (P + Q) P) = _
  refine Eq.trans ?_ (mul_sum (toSemi K) c _ _).symm
  exact sum_ext (toSemi K) _ _ (fun w => by
    show K.mul (ssg K w) (K.mul c (θ (walk pr a b w))) = K.mul c (K.mul (ssg K w) (θ (walk pr a b w))); lib_ring) _

theorem sl_add (P Q : Nat) (θ θ' : List Nat → R) (γ' : Chn R) (a : List Nat) :
    sl K pr P Q (fun σ => K.add (θ σ) (θ' σ)) γ' a = K.add (sl K pr P Q θ γ' a) (sl K pr P Q θ' γ' a) := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun e' => (toSemi K).add (K.mul e'.2 (ezp K pr P Q θ a e'.1))
    (K.mul e'.2 (ezp K pr P Q θ' a e'.1))) (fun e' => by
      show K.mul e'.2 (ezp K pr P Q (fun σ => K.add (θ σ) (θ' σ)) a e'.1) = K.add _ _
      rw [ezp_add]; lib_ring) γ') ?_
  exact sum_add (toSemi K) _ _ _

theorem sl_mul (P Q : Nat) (c : R) (θ : List Nat → R) (γ' : Chn R) (a : List Nat) :
    sl K pr P Q (fun σ => K.mul c (θ σ)) γ' a = K.mul c (sl K pr P Q θ γ' a) := by
  refine Eq.trans ?_ (mul_sum (toSemi K) c _ _).symm
  exact sum_ext (toSemi K) _ _ (fun e' => by
    show K.mul e'.2 (ezp K pr P Q (fun σ => K.mul c (θ σ)) a e'.1) = K.mul c (K.mul e'.2 (ezp K pr P Q θ a e'.1))
    rw [ezp_mul]; lib_ring) γ'

theorem sl_zero' (P Q : Nat) (γ' : Chn R) (a : List Nat) : sl K pr P Q (fun _ => K.zero) γ' a = K.zero :=
  sl_zero K pr P Q _ (fun _ => rfl) γ' a

theorem sl_ns (P Q : Nat) (θ : Nat → List Nat → R) (γ' : Chn R) (a : List Nat) : ∀ m : Nat,
    sl K pr P Q (fun σ => ns K (fun k => θ k σ) m) γ' a = ns K (fun k => sl K pr P Q (θ k) γ' a) m
  | 0 => sl_zero' K pr P Q γ' a
  | m + 1 => by
    show sl K pr P Q (fun σ => K.add (ns K (fun k => θ k σ) m) (θ m σ)) γ' a
      = K.add (ns K (fun k => sl K pr P Q (θ k) γ' a) m) (sl K pr P Q (θ m) γ' a)
    rw [sl_add K pr P Q (fun σ => ns K (fun k => θ k σ) m) (θ m), sl_ns P Q θ γ' a m]

variable (p1 p2 : Nat → Nat) (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)

include hp1 hp2 in
/-- **the action of a decomposed correspondence is its Künneth matrix.** -/
theorem corr_act (P Q : Nat) (m n : Nat) (c : Nat → Nat → R) (φ ψ : Nat → List Nat → R) (hφn : ∀ k, Normal K (φ k))
    (Γ : List Nat → R) (hΓ : ∀ σ, Γ σ = ns K (fun k => ns K (fun l => K.mul (c k l) (cross K p1 p2 P (φ k) (ψ l) σ)) n) m)
    (γ' : Nat → Chn R) (hn' : ∀ j, AllN Q (γ' j)) (hd' : ∀ l j, ev K (ψ l) (γ' j) = kd K l j)
    (j : Nat) (hj : j < n) (a : List Nat) (ha : a.length = P + 1) :
    sl K pr P Q Γ (γ' j) a = ns K (fun k => K.mul (c k j) (φ k a)) m := by
  rw [sl_ext K pr P Q _ _ hΓ, sl_ns]
  refine ns_ext K _ _ (fun k => ?_) m
  rw [sl_ns]
  have e3 : ∀ l, sl K pr P Q (fun σ => K.mul (c k l) (cross K p1 p2 P (φ k) (ψ l) σ)) (γ' j) a
      = K.mul (K.mul (c k l) (φ k a)) (kd K l j) := by
    intro l
    rw [sl_mul, slant_cross K pr p1 p2 hp1 hp2 P Q (φ k) (ψ l) (hφn k) a ha (γ' j) (hn' j), hd']
    lib_ring
  rw [ns_ext K _ _ (fun l => e3 l) n, sumN_delta K (fun l => K.mul (c k l) (φ k a)) j n hj]

end LibCorrAct

#print axioms LibCorrAct.sl_ext
#print axioms LibCorrAct.ezp_add
#print axioms LibCorrAct.ezp_mul
#print axioms LibCorrAct.sl_add
#print axioms LibCorrAct.sl_mul
#print axioms LibCorrAct.sl_zero'
#print axioms LibCorrAct.sl_ns
#print axioms LibCorrAct.corr_act
