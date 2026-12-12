/-
  lang/SplitUnit — distinct roots from a unit derivative (LGL P2d-0, T4, splitting ring). Let Q_0, Q_1, … be lists
  over a commutative ring with Q_i = (x − b_i) Q_(i+1) (coefficientwise, lang/LinFacM.lin). For a point k:
      Q_i(b_k) = 0 and Q_i'(b_k) = Π_(j<d) (b_k − b_(i+j)) · Q_k'(b_k)   (i + d = k),          (chain)
  so G'(b_k) = Π_(i<k) (b_k − b_i) · Q_k'(b_k) for G = Q_0. If every G'(b_k) (k < t) is a unit, every b_k − b_i
  (i < k < t) is a unit and so is the Vandermonde determinant det_t (b_k^j) (lang/VandN).        (vand_unit)
    Unit, unit_mul_l, unit_mul, prodK, add_one_comm, ev_lin, chain, prodK_unit, prodE_unit, diag_unit, vand_unit
  Lean 4 core plus lang/DerivEv and lang/VandN; proofs by hand (lib_ring), no axioms.
-/
import lang.DerivEv
import lang.VandN

namespace SplitUnit

open DetChain DetN
open LibPoly (ev)
open Found.Mot57 (Ext)
open HenselPoly (derivP)
open LinFacM (lin)
open MulMat (colsF)
open NormDvd (pw)
open VandN (NP prodE np_ev diagP vand_det)

variable {R : Type} (K : CRing R)

/-- a is a unit. -/
def Unit (a : R) : Prop := Exists fun w : R => K.mul a w = K.one

theorem unit_mul_l (a c : R) (h : Unit K (K.mul a c)) : Unit K a := by
  cases h with
  | intro w hw => exact ⟨K.mul c w, by rw [← hw]; lib_ring⟩

theorem unit_mul (a c : R) (ha : Unit K a) (hc : Unit K c) : Unit K (K.mul a c) := by
  cases ha with
  | intro w hw => cases hc with
    | intro v hv => exact ⟨K.mul w v, by
        have e : K.mul (K.mul a c) (K.mul w v) = K.mul (K.mul a w) (K.mul c v) := by lib_ring
        rw [e, hw, hv, K.one_mul]⟩

variable (b : Nat → R) (Q : Nat → List R)

/-- Π_(j<d) (b_k − b_(i+j)). -/
def prodK (k : Nat) : Nat → Nat → R
  | _, 0 => K.one
  | i, d + 1 => K.mul (K.add (b k) (K.neg (b i))) (prodK k (i + 1) d)

theorem add_one_comm (a : Nat) : ∀ t : Nat, a + 1 + t = a + (t + 1)
  | 0 => rfl
  | t + 1 => congrArg Nat.succ (add_one_comm a t)

theorem ev_lin (x r : R) (q : List R) : ev K (lin K r q) x = K.mul (K.add x (K.neg r)) (ev K q x) := by
  show ev K (Found.Mot58.addR K (K.zero :: q) (Found.Mot58.scal K (K.neg r) q)) x = _
  rw [RootScale.ev_addR, RootScale.ev_scal]
  show K.add (K.add K.zero (K.mul x (ev K q x))) (K.mul (K.neg r) (ev K q x)) = _
  lib_ring

/-- **the chain**: Q_i(b_k) = 0 and Q_i'(b_k) = prodK k i d · Q_k'(b_k) for i + d = k. -/
theorem chain (hQ : ∀ i, Ext K (lin K (b i) (Q (i + 1))) (Q i)) (k : Nat) : ∀ (d i : Nat), i + d = k →
    ev K (Q i) (b k) = K.zero ∧
      ev K (derivP K (Q i)) (b k) = K.mul (prodK K b k i d) (ev K (derivP K (Q k)) (b k))
  | 0, i, hik => by
    have hik' : i = k := hik
    subst hik'
    refine ⟨?_, (K.one_mul _).symm⟩
    rw [← RootScale.ev_ext K (b i) _ _ (hQ i), ev_lin, K.add_neg, zero_mul' K]
  | d + 1, i, hik => by
    have ih := chain hQ k d (i + 1) ((add_one_comm i d).trans hik)
    have e0 : ev K (Q i) (b k) = K.mul (K.add (b k) (K.neg (b i))) (ev K (Q (i + 1)) (b k)) := by
      rw [← RootScale.ev_ext K (b k) _ _ (hQ i), ev_lin]
    have e1 : ev K (derivP K (Q i)) (b k) = K.add (ev K (Q (i + 1)) (b k))
        (K.mul (K.add (b k) (K.neg (b i))) (ev K (derivP K (Q (i + 1))) (b k))) := by
      rw [← DerivEv.der_ext K (b k) _ _ (hQ i), DerivEv.der_lin]
    refine ⟨?_, ?_⟩
    · rw [e0, ih.1, mul_zero K]
    · rw [e1, ih.1, ih.2, K.zero_add]
      show _ = K.mul (K.mul (K.add (b k) (K.neg (b i))) (prodK K b k (i + 1) d)) _
      lib_ring

theorem prodK_unit (k : Nat) : ∀ (d i : Nat), Unit K (prodK K b k i d) → ∀ j, j < d →
    Unit K (K.add (b k) (K.neg (b (i + j))))
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d + 1, i, hu, 0, _ => unit_mul_l K _ _ hu
  | d + 1, i, hu, j + 1, hj => by
    have h2 : Unit K (prodK K b k (i + 1) d) := by
      cases hu with
      | intro w hw =>
        refine ⟨K.mul (K.add (b k) (K.neg (b i))) w, ?_⟩
        show K.mul (prodK K b k (i + 1) d) (K.mul (K.add (b k) (K.neg (b i))) w) = K.one
        rw [← hw]
        show _ = K.mul (K.mul (K.add (b k) (K.neg (b i))) (prodK K b k (i + 1) d)) w
        lib_ring
    have e := prodK_unit k d (i + 1) h2 j (Nat.lt_of_succ_lt_succ hj)
    rw [add_one_comm i j] at e
    exact e

theorem prodE_unit (k : Nat) : ∀ t : Nat, (∀ i, i < t → Unit K (K.add (b k) (K.neg (b i)))) → Unit K (prodE K b (b k) t)
  | 0, _ => ⟨K.one, K.one_mul _⟩
  | t + 1, h => unit_mul K _ _ (h t (Nat.lt_succ_self t)) (prodE_unit k t (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self t))))

theorem diag_unit : ∀ (t : Nat) (G : Nat → Nat → R), (∀ l, l < t → Unit K (G l l)) → Unit K (diagP K t G)
  | 0, _, _ => ⟨K.one, K.one_mul _⟩
  | t + 1, G, h => unit_mul K _ _ (h 0 (Nat.zero_lt_succ t))
      (diag_unit t (fun i j => G (i + 1) (j + 1)) (fun l hl => h (l + 1) (Nat.succ_lt_succ hl)))

/-- **unit derivatives at the roots make the Vandermonde determinant a unit.** -/
theorem vand_unit (hQ : ∀ i, Ext K (lin K (b i) (Q (i + 1))) (Q i)) (t : Nat)
    (hu : ∀ k, k < t → Unit K (ev K (derivP K (Q 0)) (b k))) :
    Unit K (det K t (colsF (fun k j => pw K (b k) j) t)) := by
  rw [vand_det]
  exact diag_unit K t _ (fun l hl => by
    show Unit K (ev K (NP K b l) (b l))
    rw [np_ev]
    exact prodE_unit K b l l (fun i hi => by
      have hc := (chain K b Q hQ l l 0 (Nat.zero_add l)).2
      have hP : Unit K (prodK K b l 0 l) := by
        have hu' := hu l hl
        rw [hc] at hu'
        exact unit_mul_l K _ _ hu'
      have e := prodK_unit K b l l 0 hP i hi
      rw [Nat.zero_add] at e
      exact e))

end SplitUnit

#print axioms SplitUnit.unit_mul_l
#print axioms SplitUnit.unit_mul
#print axioms SplitUnit.add_one_comm
#print axioms SplitUnit.ev_lin
#print axioms SplitUnit.chain
#print axioms SplitUnit.prodK_unit
#print axioms SplitUnit.prodE_unit
#print axioms SplitUnit.diag_unit
#print axioms SplitUnit.vand_unit
