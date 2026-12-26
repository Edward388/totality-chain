/-
  ns/EnstStep3.lean — T37 goal G795cnB2-S1 (one three-dimensional enstrophy step, the residual and viscous terms):
  for an approximate Crank-Nicolson step a -> b with midpoint m, residual r (sum |r_k|^2 <= eps), viscosity nu >= 0,
  step h >= 0, write E = sum |k|^2 |.|^2 (box enstrophy), P = sum |k|^4 |m_k|^2 and T = sum |k|^2 <m_k, N(m)_k>.
  If the stretching term is at most half the viscous term, 2 T <= nu P, then
      h nu E(b) <= h nu E(a) + eps.
  The residual cross term 2 sum |k|^2 <m_k, r_k> is absorbed per mode by Young with weight c = h nu
  (ns/CNEnergyQ.young_mode): 2 c |k|^2 <m, r> <= c^2 |k|^4 |m|^2 + |r|^2. This names the three-dimensional open
  inequality StretchHalf (stretching at most half the dissipation for midpoints of small enstrophy).
    vn_sc        |q v|^2 = q^2 |v|^2
    mode_res     the Young bound for one mode with weight w = |k|^2
    resid_sum    its box sum
    visc_eq      the viscous sum of ns/CNEnstQ.enst_id is nu P
    alg3         the arithmetic of one step
    step3        the statement
    StretchHalf  the open inequality: good states m with E(m) <= c nu^2 have 2 T(m) <= nu P(m)
  Lean 4 core plus ns/CNEnstQ, ns/E0Bound, hodge/PpLip. Proofs by hand.
-/
import ns.CNEnstQ
import ns.E0Bound
import hodge.PpLip
import stmt.NSCNR2

namespace EnstStep3
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem vn_sc (q : Q) (m : V) : vnorm2 (vsc q m) = M (M q q) (vnorm2 m) := by
  show A (A (A (M (M q m.x.re) (M q m.x.re)) (M (M q m.x.im) (M q m.x.im)))
      (A (M (M q m.y.re) (M q m.y.re)) (M (M q m.y.im) (M q m.y.im))))
      (A (M (M q m.z.re) (M q m.z.re)) (M (M q m.z.im) (M q m.z.im)))
    = M (M q q) (A (A (A (M m.x.re m.x.re) (M m.x.im m.x.im)) (A (M m.y.re m.y.re) (M m.y.im m.y.im)))
      (A (M m.z.re m.z.re) (M m.z.im m.z.im)))
  lib_ring

/-- **Young for one mode with weight w.** -/
theorem mode_res (m r : V) (w c : Q) :
    ratPos.nn (A (A (M (M c c) (M (M w w) (vnorm2 m))) (vnorm2 r)) (N (M (M (qI 2) c) (M w (vdot m r))))) := by
  have y := CNEnergyQ.young_mode (vsc w m) r c
  rw [vn_sc, CNEnergyQ.dot_sc] at y
  exact y

/-- **The box sum of the Young bound.** -/
theorem resid_sum (c : Q) (m r : K3 → V) : ∀ l : List K3,
    ratPos.nn (A (A (M (M c c) (lsumK (fun k => M (M (k2 k) (k2 k)) (vnorm2 (m k))) l))
      (lsumK (fun k => vnorm2 (r k)) l)) (N (M (M (qI 2) c) (lsumK (fun k => M (k2 k) (vdot (m k) (r k))) l))))
  | [] => PpLip.nn_eq (show A (A (M (M c c) ratR.zero) ratR.zero) (N (M (M (qI 2) c) ratR.zero)) = ratR.zero by
      lib_ring) ratPos.nn_zero
  | k :: l => by
    have ih := resid_sum c m r l
    have mk := mode_res (m k) (r k) (k2 k) c
    show ratPos.nn (A (A (M (M c c) (A (M (M (k2 k) (k2 k)) (vnorm2 (m k)))
        (lsumK (fun k => M (M (k2 k) (k2 k)) (vnorm2 (m k))) l)))
      (A (vnorm2 (r k)) (lsumK (fun k => vnorm2 (r k)) l)))
      (N (M (M (qI 2) c) (A (M (k2 k) (vdot (m k) (r k))) (lsumK (fun k => M (k2 k) (vdot (m k) (r k))) l)))))
    revert ih mk
    generalize lsumK (fun k => M (M (k2 k) (k2 k)) (vnorm2 (m k))) l = P
    generalize lsumK (fun k => vnorm2 (r k)) l = Rr
    generalize lsumK (fun k => M (k2 k) (vdot (m k) (r k))) l = X
    generalize vnorm2 (m k) = mk2
    generalize vnorm2 (r k) = rk2
    generalize vdot (m k) (r k) = d
    generalize k2 k = w
    intro ih mk
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ mk ih)

/-- **The viscous sum is nu P.** -/
theorem visc_eq (ν : Q) (m : K3 → V) (l : List K3) :
    lsumK (fun k => M (mulQ ν (k2 k)) (M (k2 k) (vnorm2 (m k)))) l
      = M ν (lsumK (fun k => M (M (k2 k) (k2 k)) (vnorm2 (m k))) l) := by
  rw [← E0Bound.lsum_smul ν (fun k => M (M (k2 k) (k2 k)) (vnorm2 (m k))) l]
  exact lsum_congr _ _ (fun k => by
    show M (M ν (k2 k)) (M (k2 k) (vnorm2 (m k))) = M ν (M (M (k2 k) (k2 k)) (vnorm2 (m k)))
    lib_ring) l

/-- **The arithmetic of one step.** -/
theorem alg3 (Ea Eb P T X Rr eps h ν : Q) (hEb : Eb = CNEnstQ.G4 h Ea T (M ν P) X)
    (hT : ratPos.nn (A (M ν P) (N (M (qI 2) T))))
    (rs : ratPos.nn (A (A (M (M (M h ν) (M h ν)) P) Rr) (N (M (M (qI 2) (M h ν)) X))))
    (hr : ratPos.nn (A eps (N Rr))) (hc : ratPos.nn (M (M h h) ν)) :
    ratPos.nn (A (A (M (M h ν) Ea) eps) (N (M (M h ν) Eb))) := by
  rw [hEb]
  unfold CNEnstQ.G4
  have e : A (A (M (M h ν) Ea) eps) (N (M (M h ν) (A (A (A Ea (M (M (qI 2) h) T)) (N (M (M (qI 2) h) (M ν P))))
      (M (qI 2) X))))
      = A (A (M (M (M h h) ν) (A (M ν P) (N (M (qI 2) T))))
          (A (A (M (M (M h ν) (M h ν)) P) Rr) (N (M (M (qI 2) (M h ν)) X)))) (A eps (N Rr)) := by
    rw [CNZero.two_eq]
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hc hT) rs) hr

/-- **One step: if 2 T <= nu P then h nu E(b) <= h nu E(a) + eps.** -/
theorem step3 (R : Nat) (ν h eps : Q) (hν : ratPos.nn ν) (hh : ratPos.nn h) (a b : K3 → V)
    (hT : ratPos.nn (A (M ν (lsumK (fun k => M (M (k2 k) (k2 k)) (vnorm2 (mid a b k))) (box R)))
      (N (M (qI 2) (lsumK (fun k => M (k2 k) (vdot (mid a b k) (nonlin R (mid a b) k))) (box R))))))
    (hr : ratPos.nn (A eps (N (lsumK (fun k => vnorm2 (cnRes R ν h a b k)) (box R))))) :
    ratPos.nn (A (A (M (M h ν) (lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R))) eps)
      (N (M (M h ν) (lsumK (fun k => M (k2 k) (vnorm2 (b k))) (box R))))) := by
  have rs := resid_sum (M h ν) (mid a b) (cnRes R ν h a b) (box R)
  have e := CNEnstQ.enst_id R ν h a b
  rw [visc_eq ν (mid a b) (box R)] at e
  exact alg3 _ _ _ _ _ _ eps h ν e hT rs hr (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hh) hν)

/-- The open three-dimensional inequality: for good states of small enstrophy the stretching term is at most half the
viscous term. -/
def StretchHalf (c : Q) : Prop :=
  ∀ (R : Nat) (ν : Q) (m : K3 → V), 0 < ν.num → GoodState R m → leQ (enstrophy R m) (mulQ c (mulQ ν ν)) →
    ratPos.nn (A (M ν (lsumK (fun k => M (M (k2 k) (k2 k)) (vnorm2 (m k))) (box R)))
      (N (M (qI 2) (lsumK (fun k => M (k2 k) (vdot (m k) (nonlin R m k))) (box R)))))

end EnstStep3

#print axioms EnstStep3.vn_sc
#print axioms EnstStep3.mode_res
#print axioms EnstStep3.resid_sum
#print axioms EnstStep3.visc_eq
#print axioms EnstStep3.alg3
#print axioms EnstStep3.step3
#print axioms EnstStep3.StretchHalf
