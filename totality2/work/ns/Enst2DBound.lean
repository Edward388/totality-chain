/-
  ns/Enst2DBound.lean — T37 goal G795cnB2-c (vii) (the two-dimensional bound in the form of G795cnB2): for a good
  approximate Crank-Nicolson run from a finite datum L that stays two-dimensional, with step h = 1/N (N > 0) and
  viscosity nu > 0, for every t <= T N and every truncation R,
      E_t <= 2^{|L|} S + T / (2 nu),       S = sum_{(k, v) in L} |k|^2 |v|^2.
  From ns/Enst2DUnif.enst2d_unif (2 h nu E_t <= 2 h nu 2^{|L|} S + t h^4): the time term is t h^4 <= h T, since
  h T - t h^4 = h^4 (T N^3 - t) and T N^3 >= T N >= t; then divide by 2 h nu > 0 (ns/ScaleBack.scale_back).
    castN_qI     castN t = qI t
    le_mul_N     x <= x N for N > 0
    time_bd      t h^4 <= h T for t <= T N
    nu_ne, h_ne  nu, h nonzero
    enst2d_bound the statement
  Lean 4 core plus ns/Enst2DUnif, ns/ScaleBack, ns/SumTwo, ns/CNRunE, bsd/QCls. Proofs by hand.
-/
import ns.Enst2DUnif
import ns.ScaleBack
import ns.SumTwo
import ns.CNRunE
import bsd.QCls

namespace Enst2DBound
open LibRat LibRing GalerkinQ FlatV GalerkinCN Triad2D Plane2DS Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem castN_qI : ∀ t : Nat, castN ratR t = qI (Int.ofNat t)
  | 0 => rfl
  | t + 1 => by
    show A ratR.one (castN ratR t) = qI (Int.ofNat (t + 1))
    rw [castN_qI t, SumTwo.qI_succ t]
    generalize qI (Int.ofNat t) = x
    lib_ring

theorem le_mul_N (x : Nat) : ∀ Nn : Nat, 0 < Nn → x ≤ x * Nn
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | Nn + 1, _ => by
    rw [Nat.mul_succ]
    exact Nat.le_add_left x (x * Nn)

theorem qN_ne (Nn : Nat) (hN : 0 < Nn) : qI (Int.ofNat Nn) ≠ zeroQ :=
  QCls.normQ_ne_zero (Nat.succ_pos 0) (fun e => by
    have e1 : Nn = 0 := Int.ofNat.inj e
    rw [e1] at hN
    exact Nat.lt_irrefl 0 hN)

theorem hq (Nn : Nat) (hN : 0 < Nn) : M (qI (Int.ofNat Nn)) (invQ (qI (Int.ofNat Nn))) = ratR.one :=
  mul_invQ _ (qN_ne Nn hN)

theorem pow4_eq (h : Q) : pow4 h = M (M h h) (M h h) := rfl

/-- **The time term: t h^4 <= h T for t <= T Nn, h = 1/Nn.** -/
theorem time_bd (T Nn t : Nat) (hN : 0 < Nn) (ht : t ≤ T * Nn) :
    ratPos.nn (A (M (invQ (qI (Int.ofNat Nn))) (qI (Int.ofNat T)))
      (N (M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn))))))) := by
  have hle : t ≤ T * Nn * Nn * Nn :=
    Nat.le_trans ht (Nat.le_trans (le_mul_N (T * Nn) Nn hN) (le_mul_N (T * Nn * Nn) Nn hN))
  obtain ⟨s, hs⟩ := NegKernel.le_ex hle
  have hsum : M (M (M (qI (Int.ofNat T)) (qI (Int.ofNat Nn))) (qI (Int.ofNat Nn))) (qI (Int.ofNat Nn))
      = A (qI (Int.ofNat t)) (qI (Int.ofNat s)) := by
    show mulQ (mulQ (mulQ (qI (Int.ofNat T)) (qI (Int.ofNat Nn))) (qI (Int.ofNat Nn))) (qI (Int.ofNat Nn))
      = addQ (qI (Int.ofNat t)) (qI (Int.ofNat s))
    rw [CrossBasis.qI_mul, CrossBasis.qI_mul, CrossBasis.qI_mul, CrossBasis.qI_add]
    exact congrArg qI (congrArg Int.ofNat hs)
  have h1 := hq Nn hN
  have hs0 : ratPos.nn (qI (Int.ofNat s)) := nn_normQ (Nat.succ_le_succ (Nat.zero_le 0)) ⟨s, rfl⟩
  have hh := Enst2DUnif.nn_h Nn
  rw [castN_qI t]
  revert hsum h1 hs0 hh
  generalize invQ (qI (Int.ofNat Nn)) = h
  generalize qI (Int.ofNat Nn) = q
  generalize qI (Int.ofNat T) = qT
  generalize qI (Int.ofNat t) = qt
  generalize qI (Int.ofNat s) = qs
  intro hsum h1 hs0 hh
  rw [pow4_eq h]
  have e : A (M h qT) (N (M qt (M (M h h) (M h h))))
      = A (M (M (M h h) (M h h)) qs) (A (M (M (M h h) (M h h)) (A (M (M (M qT q) q) q) (N (A qt qs))))
          (M (M h qT) (A ratR.one (N (M (M (M q h) (M q h)) (M q h)))))) := by
    lib_ring
  rw [e, hsum, h1]
  exact PpLip.nn_eq (by lib_ring)
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hh) (ratPos.nn_mul _ _ hh hh)) hs0)

theorem nu_ne (ν : Q) (hν : 0 < ν.num) : ν ≠ zeroQ := fun e => by
  have e1 : ν.num = 0 := congrArg Q.num e
  rw [e1] at hν
  have h1 : Int.NonNeg (Int.negSucc 0) := hν
  exact nomatch h1

theorem one_ne : ratR.one ≠ zeroQ := fun e => by
  have e0 : ratR.one.num = zeroQ.num := congrArg Q.num e
  have e1 : Int.ofNat 1 = Int.ofNat 0 := e0
  exact Int.noConfusion e1 (fun e2 => Nat.noConfusion e2)

theorem h_ne (Nn : Nat) (hN : 0 < Nn) : invQ (qI (Int.ofNat Nn)) ≠ zeroQ := fun e => by
  have h1 := hq Nn hN
  rw [e] at h1
  exact one_ne (h1.symm.trans (show M (qI (Int.ofNat Nn)) zeroQ = zeroQ by
    generalize qI (Int.ofNat Nn) = q
    show M q ratR.zero = ratR.zero
    lib_ring))

theorem mul_ne (a b : Q) (ha : a ≠ zeroQ) (hb : b ≠ zeroQ) : M a b ≠ zeroQ := fun e =>
  match rat_noZD _ _ e with
  | Or.inl h => ha h
  | Or.inr h => hb h

/-- **Two-dimensional good runs: E_t <= 2^{|L|} S + T / (2 nu) for t <= T N, uniformly in R and N.** -/
theorem enst2d_bound (R Nn T : Nat) (hN : 0 < Nn) (ν : Q) (hν : 0 < ν.num) (L : List (K3 × V))
    (a : Nat → K3 → V) (ψ : Nat → K3 → Cx) (hrun : CNRunG R Nn ν L a) (h2 : ∀ t, TwoD (a t) (ψ t))
    (t : Nat) (ht : t ≤ T * Nn) :
    ratPos.nn (A (A (M (E0Bound.pw L.length) (BoxDelta.lsumG (fun e => M (k2 e.1) (vnorm2 e.2)) L))
        (M (qI (Int.ofNat T)) (invQ (M (qI 2) ν))))
      (N (lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R)))) := by
  have hνn := CNRunE.nn_of_pos ν hν
  have c := Enst2DUnif.enst2d_unif R Nn ν hνn L a ψ hrun h2 t
  have key := time_bd T Nn t hN ht
  have h2ν : M (M (qI 2) ν) (invQ (M (qI 2) ν)) = ratR.one :=
    mul_invQ _ (mul_ne _ _ CNZero.two_ne (nu_ne ν hν))
  have hc2 : ratPos.nn (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν)) :=
    ratPos.nn_mul _ _ CNEnergyQ.ex2 (ratPos.nn_mul _ _ (Enst2DUnif.nn_h Nn) hνn)
  have hc0 : M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν) ≠ zeroQ :=
    mul_ne _ _ CNZero.two_ne (mul_ne _ _ (h_ne Nn hN) (nu_ne ν hν))
  have hci : M (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν)) (invQ (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν))) = ratR.one :=
    mul_invQ _ hc0
  have sb := ScaleBack.scale_back
    (M (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν))
      (A (M (E0Bound.pw L.length) (BoxDelta.lsumG (fun e => M (k2 e.1) (vnorm2 e.2)) L))
        (M (qI (Int.ofNat T)) (invQ (M (qI 2) ν)))))
    (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν))
    (lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R)) hc2 hc0
  revert c key h2ν hci sb
  generalize invQ (M (qI 2) ν) = i2
  generalize invQ (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν)) = ic
  generalize M (E0Bound.pw L.length) (BoxDelta.lsumG (fun e => M (k2 e.1) (vnorm2 e.2)) L) = B
  generalize M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn)))) = W
  generalize lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R) = Et
  generalize invQ (qI (Int.ofNat Nn)) = h
  generalize qI (Int.ofNat T) = qT
  generalize qI 2 = two
  intro c key h2ν hci sb
  have e : A (M (M two (M h ν)) (A B (M qT i2))) (N (M (M two (M h ν)) Et))
      = A (A (A (A (M (M two (M h ν)) B) W) (N (M (M two (M h ν)) Et))) (A (M h qT) (N W)))
        (M (M h qT) (A (M (M two ν) i2) (N ratR.one))) := by
    lib_ring
  rw [h2ν] at e
  have s := sb (PpLip.nn_eq (e.trans (by lib_ring)) (ratPos.nn_add _ _ c key))
  have e2 : M (M (M two (M h ν)) (A B (M qT i2))) ic = A B (M qT i2) := by
    calc M (M (M two (M h ν)) (A B (M qT i2))) ic = M (A B (M qT i2)) (M (M two (M h ν)) ic) := by lib_ring
      _ = M (A B (M qT i2)) ratR.one := by rw [hci]
      _ = A B (M qT i2) := by lib_ring
  rw [e2] at s
  exact s

end Enst2DBound

#print axioms Enst2DBound.castN_qI
#print axioms Enst2DBound.le_mul_N
#print axioms Enst2DBound.time_bd
#print axioms Enst2DBound.nu_ne
#print axioms Enst2DBound.one_ne
#print axioms Enst2DBound.mul_ne
#print axioms Enst2DBound.h_ne
#print axioms Enst2DBound.enst2d_bound
