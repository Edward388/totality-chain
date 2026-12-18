/-
  ns/CNEnergyRun.lean — T37 goal G795cnB-E (the energy of an approximate Crank-Nicolson run): for a run a of
  approximate steps whose midpoints are real and divergence free and whose residual box sums are at most Qb, with
  c > 0, c ih = 1, 2c <= 1, and 2 m (4c) <= 1, t + j = m k:
      E t <= 2^k (E 0 + t Qb ih).
  The box energy step (ns/CNEnergyBox.box_step) with the residual raised to Qb, iterated by
  ns/EnergyRun.run_bound over Q.
    raise      a step bound with residual Q stays true with any Qb >= Q
    run_E      the statement
  Lean 4 core plus ns/CNEnergyBox, ns/EnergyRun, ns/RatModel. Proofs by hand.
-/
import ns.CNEnergyBox
import ns.EnergyRun
import ns.RatModel

namespace CNEnergyRun
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS NSChain DyadicSmallGlobal EnstGronwall DetChain

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem two_c (c : Q) : M (qI 2) c = A c c := by
  have e : qI 2 = A ratR.one ratR.one := rfl
  rw [e]
  lib_ring

/-- **A step bound with residual Q stays true with Qb >= Q.** -/
theorem raise (c E E' Rq Qb : Q)
    (s : ratPos.nn (A (A (A (M (A c c) E) (M (M c c) (A (A E' E') (A E E)))) Rq) (N (M (A c c) E'))))
    (hQ : ratPos.nn (A Qb (N Rq))) :
    Le ratR RatModel.ratOrd.toCone (M (A c c) E')
      (A (A (M (A c c) E) (M (M c c) (A (A E' E') (A E E)))) Qb) :=
  ⟨_, ratPos.nn_add _ _ s hQ, by lib_ring⟩

/-- **The energy of an approximate Crank-Nicolson run.** -/
theorem run_E (R : Nat) (ν h c ih Qb : Q) (a : Nat → K3 → V) (hν : ratPos.nn ν) (hh : ratPos.nn h)
    (hc : ratPos.nn c) (hc0 : c ≠ ratR.zero) (h1 : M c ih = ratR.one)
    (h2 : ratPos.nn (A ratR.one (N (A c c)))) (hQb : ratPos.nn Qb)
    (hR : ∀ t k, vconj (mid (a t) (a (t + 1)) k) = mid (a t) (a (t + 1)) (kneg k))
    (hD : ∀ t k, kdot k (mid (a t) (a (t + 1)) k) = cz)
    (hres : ∀ t, ratPos.nn (A Qb (N (lsumK (fun k => vnorm2 (cnRes R ν h (a t) (a (t + 1)) k)) (box R)))))
    (m k t j : Nat)
    (hm : Le ratR RatModel.ratOrd.toCone (M (A ratR.one ratR.one)
      (M (castN ratR m) (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) c))) ratR.one)
    (ht : t + j = m * k) :
    Le ratR RatModel.ratOrd.toCone (lsumK (fun k => vnorm2 (a t k)) (box R))
      (M (pwr ratR (A ratR.one ratR.one) k)
        (A (lsumK (fun k => vnorm2 (a 0 k)) (box R)) (M (castN ratR t) (M Qb ih)))) := by
  refine EnergyRun.run_bound ratR RatModel.ratOrd c ih Qb (fun t => lsumK (fun k => vnorm2 (a t k)) (box R))
    hc hc0 h1 h2 (fun t => CNEnergyBox.lsum_nn _ (fun k => CNEnergyQ.vn_nn _) _) hQb ?_ m k t j hm ht
  intro t
  have s := CNEnergyBox.box_step R ν h c (a t) (a (t + 1)) hν hh hc (hR t) (hD t)
  rw [two_c] at s
  exact raise c _ _ _ Qb (PpLip.nn_eq (by lib_ring) s) (hres t)

end CNEnergyRun

#print axioms CNEnergyRun.two_c
#print axioms CNEnergyRun.raise
#print axioms CNEnergyRun.run_E
