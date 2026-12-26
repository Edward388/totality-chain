/-
  ns/GoodEnergy.lean — T37 goal G795cnB2 (the energy part): every good approximate Crank–Nicolson run
  (stmt/NSCNR2.CNRunG) with step h = 1/N satisfies, for c > 0, c ih = 1, 2c <= 1, 8 m c <= 1 and t + j = m k,
      E t <= 2^k (E 0 + t h^4 ih),
  E t = the box sum of |a_t|^2. The midpoints of good states are real and divergence free (ns/MidGood), the
  residual bound of each step is h^4 (stmt/NSCNR.CNStepE), and ns/CNEnergyRun.run_E iterates the box energy step.
    qsum_eq     qsum (box R) f = lsumK f (box R)
    good_E      the statement
  Lean 4 core plus ns/CNEnergyRun, ns/MidGood, stmt/NSCNR2, hodge/QLe. Proofs by hand.
-/
import ns.CNEnergyRun
import ns.MidGood
import stmt.NSCNR2
import hodge.QLe

namespace GoodEnergy
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS NSChain DyadicSmallGlobal EnstGronwall DetChain

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem qsum_eq (f : K3 → Q) : ∀ l : List K3, qsum l f = lsumK f l
  | [] => rfl
  | k :: l => by
    show l.foldl (fun s p => addQ s (f p)) (addQ zeroQ (f k)) = A (f k) (lsumK f l)
    rw [foldl_shift f l (addQ zeroQ (f k))]
    have ih : l.foldl (fun s p => addQ s (f p)) zeroQ = lsumK f l := qsum_eq f l
    rw [ih]
    show A (A ratR.zero (f k)) (lsumK f l) = A (f k) (lsumK f l)
    lib_ring

/-- **The energy of a good approximate run.** -/
theorem good_E (R Nn : Nat) (ν c ih : Q) (L : List (K3 × V)) (a : Nat → K3 → V) (hν : ratPos.nn ν)
    (hh : ratPos.nn (invQ (qI (Int.ofNat Nn))))
    (hc : ratPos.nn c) (hc0 : c ≠ ratR.zero) (h1 : M c ih = ratR.one)
    (h2 : ratPos.nn (A ratR.one (N (A c c))))
    (hrun : CNRunG R Nn ν L a) (m k t j : Nat)
    (hm : Le ratR RatModel.ratOrd.toCone (M (A ratR.one ratR.one)
      (M (castN ratR m) (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) c))) ratR.one)
    (ht : t + j = m * k) :
    Le ratR RatModel.ratOrd.toCone (lsumK (fun k => vnorm2 (a t k)) (box R))
      (M (pwr ratR (A ratR.one ratR.one) k)
        (A (lsumK (fun k => vnorm2 (a 0 k)) (box R))
          (M (castN ratR t) (M (pow4 (invQ (qI (Int.ofNat Nn)))) ih)))) := by
  have hQb : ratPos.nn (pow4 (invQ (qI (Int.ofNat Nn)))) := ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  refine CNEnergyRun.run_E R ν (invQ (qI (Int.ofNat Nn))) c ih (pow4 (invQ (qI (Int.ofNat Nn)))) a hν hh hc hc0 h1 h2
    hQb (fun t k => MidGood.mid_real R (a t) (a (t + 1)) (hrun.2 t) (hrun.2 (t + 1)) k)
    (fun t k => MidGood.mid_div R (a t) (a (t + 1)) (hrun.2 t) (hrun.2 (t + 1)) k) ?_ m k t j hm ht
  intro t
  have hl := QLe.nn_sub_of_le (hrun.1.2 t).2
  rw [qsum_eq] at hl
  exact hl

end GoodEnergy

#print axioms GoodEnergy.qsum_eq
#print axioms GoodEnergy.good_E
