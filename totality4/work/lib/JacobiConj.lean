/-
  lib/JacobiConj.lean — T46 shared library, cycle 363 (G37): J(χ, χ̄) = −χ(−1).

  Field (decidable equality, inv: a ≠ 0 ⇒ a·inv a = 1), element list els, values in a commutative ring E:
    sig, tau       σ(x) = x/(1 − x) (σ(1) = −1),  τ(t) = t/(1 + t) (τ(−1) = 1): mutually inverse
    jacobi_conj    χ multiplicative, χχ̄ = 1 (x ≠ 0), χ̄(0) = 0, Σ χ = 0 ⇒ J(χ, χ̄) = −χ(−1)
  Lean 4 core only, no axioms.
-/
import lib.QRStep

namespace LibJacobiConj
open DetChain LibRing LibSum LibSemi LibLegSum LibPoly LibGaussJacobi

variable {R : Type} [DecidableEq R] (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero)
  (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

def sig (x : R) : R := cond (decide (x = K.one)) (K.neg K.one) (K.mul x (inv (K.add K.one (K.neg x))))
def tau (t : R) : R := cond (decide (t = K.neg K.one)) K.one (K.mul t (inv (K.add K.one t)))

include hK hinv in
theorem inv_uniq (u w : R) (hu : u ≠ K.zero) (h : K.mul u w = K.one) : inv u = w := by
  have e := hinv u hu
  have : K.mul u (K.add (inv u) (K.neg w)) = K.zero := by
    calc K.mul u (K.add (inv u) (K.neg w)) = K.add (K.mul u (inv u)) (K.neg (K.mul u w)) := by lib_ring
      _ = K.zero := by rw [e, h]; lib_ring
  cases hK _ _ this with
  | inl h' => exact absurd h' hu
  | inr h' => calc inv u = K.add w (K.add (inv u) (K.neg w)) := by lib_ring
      _ = w := by rw [h']; lib_ring

include hK h10 hinv in
theorem sig_tau (t : R) : sig K inv (tau K inv t) = t := by
  by_cases ht : t = K.neg K.one
  · unfold tau; rw [decide_eq_true ht]; show sig K inv K.one = t
    unfold sig; rw [decide_eq_true rfl, ht]; rfl
  · have h1t : K.add K.one t ≠ K.zero := fun e => ht (by
      calc t = K.add (K.add K.one t) (K.neg K.one) := by lib_ring
        _ = K.neg K.one := by rw [e]; lib_ring)
    let u := inv (K.add K.one t)
    have hu : K.mul (K.add K.one t) u = K.one := hinv _ h1t
    have hu0 : u ≠ K.zero := fun e => h10 (by rw [← hu, e]; lib_ring)
    have htau : tau K inv t = K.mul t u := by unfold tau; rw [decide_eq_false ht]; rfl
    have hne : K.mul t u ≠ K.one := fun e => hu0 (by
      calc u = K.add (K.mul (K.add K.one t) u) (K.neg (K.mul t u)) := by lib_ring
        _ = K.zero := by rw [hu, e]; lib_ring)
    rw [htau]; unfold sig; rw [decide_eq_false hne]
    show K.mul (K.mul t u) (inv (K.add K.one (K.neg (K.mul t u)))) = t
    have e1 : K.add K.one (K.neg (K.mul t u)) = u := by
      calc K.add K.one (K.neg (K.mul t u)) = K.add (K.mul (K.add K.one t) u) (K.neg (K.mul t u)) := by rw [hu]
        _ = u := by lib_ring
    rw [e1, inv_uniq K hK inv hinv u (K.add K.one t) hu0 (by rw [K.mul_comm]; exact hu)]
    calc K.mul (K.mul t u) (K.add K.one t) = K.mul t (K.mul (K.add K.one t) u) := by lib_ring
      _ = t := by rw [hu]; lib_ring

include hK h10 hinv in
theorem tau_sig (x : R) : tau K inv (sig K inv x) = x := by
  by_cases hx : x = K.one
  · unfold sig; rw [decide_eq_true hx]; show tau K inv (K.neg K.one) = x
    unfold tau; rw [decide_eq_true rfl, hx]; rfl
  · have h1x : K.add K.one (K.neg x) ≠ K.zero := fun e => hx (by
      calc x = K.add K.one (K.neg (K.add K.one (K.neg x))) := by lib_ring
        _ = K.one := by rw [e]; lib_ring)
    let w := inv (K.add K.one (K.neg x))
    have hw : K.mul (K.add K.one (K.neg x)) w = K.one := hinv _ h1x
    have hw0 : w ≠ K.zero := fun e => h10 (by rw [← hw, e]; lib_ring)
    have hsig : sig K inv x = K.mul x w := by unfold sig; rw [decide_eq_false hx]; rfl
    have hne : K.mul x w ≠ K.neg K.one := fun e => hw0 (by
      calc w = K.add (K.mul (K.add K.one (K.neg x)) w) (K.neg (K.neg (K.mul x w))) := by lib_ring
        _ = K.zero := by rw [hw, e]; lib_ring)
    rw [hsig]; unfold tau; rw [decide_eq_false hne]
    show K.mul (K.mul x w) (inv (K.add K.one (K.mul x w))) = x
    have e1 : K.add K.one (K.mul x w) = w := by
      calc K.add K.one (K.mul x w) = K.add (K.mul (K.add K.one (K.neg x)) w) (K.mul x w) := by rw [hw]
        _ = w := by lib_ring
    rw [e1, inv_uniq K hK inv hinv w (K.add K.one (K.neg x)) hw0 (by rw [K.mul_comm]; exact hw)]
    calc K.mul (K.mul x w) (K.add K.one (K.neg x)) = K.mul x (K.mul (K.add K.one (K.neg x)) w) := by lib_ring
      _ = x := by rw [hw]; lib_ring

variable {E : Type} (KE : CRing E) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els)

include hK h10 hinv hd hall in
/-- **J(χ, χ̄) = −χ(−1).** -/
theorem jacobi_conj (χ χb : R → E) (hχ : ∀ x y, χ (K.mul x y) = KE.mul (χ x) (χ y))
    (hχb0 : χb K.zero = KE.zero) (iχ : ∀ x, x ≠ K.zero → KE.mul (χ x) (χb x) = KE.one)
    (hs : sum (toSemi KE) χ els = KE.zero) :
    J K KE els χ χb = KE.neg (χ (K.neg K.one)) := by
  have h1 := LibJacobiNorm.chi_one K KE χ χb hχ (iχ K.one h10)
  have pt : ∀ x, KE.mul (χ x) (χb (K.add K.one (K.neg x)))
      = KE.add (χ (sig K inv x)) (KE.neg (KE.mul (indK (toSemi KE) (decide (x = K.one))) (χ (K.neg K.one)))) := by
    intro x
    by_cases hx1 : x = K.one
    · rw [hx1, decide_eq_true rfl, show K.add K.one (K.neg K.one) = K.zero by lib_ring, hχb0]
      unfold sig; rw [decide_eq_true rfl]
      show KE.mul (χ K.one) KE.zero = KE.add (χ (K.neg K.one)) (KE.neg (KE.mul KE.one (χ (K.neg K.one)))); lib_ring
    · rw [decide_eq_false hx1]
      show _ = KE.add _ (KE.neg (KE.mul KE.zero _))
      have hs' : sig K inv x = K.mul x (inv (K.add K.one (K.neg x))) := by unfold sig; rw [decide_eq_false hx1]; rfl
      rw [hs', hχ]
      have h1x : K.add K.one (K.neg x) ≠ K.zero := fun e => hx1 (by
        calc x = K.add K.one (K.neg (K.add K.one (K.neg x))) := by lib_ring
          _ = K.one := by rw [e]; lib_ring)
      have hw := hinv _ h1x
      have hχw : χ (inv (K.add K.one (K.neg x))) = χb (K.add K.one (K.neg x)) := by
        have u : KE.mul (χ (K.add K.one (K.neg x))) (χ (inv (K.add K.one (K.neg x)))) = KE.one := by rw [← hχ, hw, h1]
        calc χ (inv (K.add K.one (K.neg x)))
            = KE.mul (KE.mul (χ (K.add K.one (K.neg x))) (χb (K.add K.one (K.neg x)))) (χ (inv (K.add K.one (K.neg x)))) := by
              rw [iχ _ h1x]; lib_ring
          _ = KE.mul (KE.mul (χ (K.add K.one (K.neg x))) (χ (inv (K.add K.one (K.neg x))))) (χb (K.add K.one (K.neg x))) := by lib_ring
          _ = _ := by rw [u]; lib_ring
      rw [hχw]; lib_ring
  unfold J
  rw [sum_ext (toSemi KE) _ _ pt, LibDetRow.sum_addK KE]
  have e := reindex_bij (toSemi KE) els (oh KE els hd hall) (sig K inv) (tau K inv) (sig_tau K hK h10 inv hinv)
    (tau_sig K hK h10 inv hinv) χ
  rw [e, hs]
  have e2 : sum (toSemi KE) (fun x => KE.neg (KE.mul (indK (toSemi KE) (decide (x = K.one))) (χ (K.neg K.one)))) els
      = KE.neg (χ (K.neg K.one)) := by
    rw [sum_ext (toSemi KE) _ (fun x => KE.mul (indK (toSemi KE) (decide (x = K.one))) (KE.neg (χ (K.neg K.one)))) (fun x => by
      generalize indK (toSemi KE) (decide (x = K.one)) = z; lib_ring)]
    exact pickK (toSemi KE) els K.one (oh KE els hd hall _) (fun _ => KE.neg (χ (K.neg K.one)))
  rw [e2]; lib_ring

end LibJacobiConj
#print axioms LibJacobiConj.sig_tau
#print axioms LibJacobiConj.tau_sig
#print axioms LibJacobiConj.jacobi_conj

#print axioms LibJacobiConj.inv_uniq
