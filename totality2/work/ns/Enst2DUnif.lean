/-
  ns/Enst2DUnif.lean — T37 goal G795cnB2-c (vi) (the two-dimensional enstrophy bound from the datum): for a good
  approximate Crank-Nicolson run (stmt/NSCNR2.CNRunG) from a finite datum L that stays two-dimensional, with step
  h = 1/N and S = sum_{(k, v) in L} |k|^2 |v|^2,
      2 h nu E_t <= 2 h nu 2^{|L|} S + t h^4      for every t and every truncation R.
  The run starts at the truncated datum, whose box enstrophy is the box enstrophy of the datum itself, bounded by
  2^{|L|} S uniformly in R (ns/E0Bound.e0_bound); the run then adds at most h^4 per step (ns/Enst2DCN.enst2d_cn).
    e0_trunc      the box enstrophy of the truncated datum is that of the datum
    nn_h          h = 1/N >= 0
    enst2d_unif   the statement
  Lean 4 core plus ns/Enst2DCN, ns/E0Bound, ns/BoxGood, ns/HalfGram. Proofs by hand.
-/
import ns.Enst2DCN
import ns.E0Bound
import ns.BoxGood
import ns.HalfGram

namespace Enst2DUnif
open LibRat LibRing GalerkinQ FlatV GalerkinCN Triad2D Plane2DS Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The truncated datum has the box enstrophy of the datum.** -/
theorem e0_trunc (R : Nat) (L : List (K3 × V)) :
    lsumK (fun k => M (k2 k) (vnorm2 (trunc R (fieldOf L) k))) (box R)
      = lsumK (fun k => M (k2 k) (vnorm2 (fieldOf L k))) (box R) :=
  HalfGram.lsumK_congr_mem _ _ (box R) (fun k hk => by
    show M (k2 k) (vnorm2 (if inBox R k = true then fieldOf L k else vz)) = M (k2 k) (vnorm2 (fieldOf L k))
    rw [FlatU.ite_t _ _ (BoxGood.box_mem R k hk)])

theorem nn_h (Nn : Nat) : ratPos.nn (invQ (qI (Int.ofNat Nn))) :=
  ScaleBack.nn_inv' _ (nn_normQ (Nat.succ_le_succ (Nat.zero_le 0)) ⟨Nn, rfl⟩)

/-- **Two-dimensional good runs from a finite datum: 2 h ν E_t <= 2 h ν 2^{|L|} S + t h^4, uniformly in R.** -/
theorem enst2d_unif (R Nn : Nat) (ν : Q) (hν : ratPos.nn ν) (L : List (K3 × V)) (a : Nat → K3 → V)
    (ψ : Nat → K3 → Cx) (hrun : CNRunG R Nn ν L a) (h2 : ∀ t, TwoD (a t) (ψ t)) (t : Nat) :
    ratPos.nn (A (A (M (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν))
          (M (E0Bound.pw L.length) (BoxDelta.lsumG (fun e => M (k2 e.1) (vnorm2 e.2)) L)))
        (M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn))))))
      (N (M (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R))))) := by
  have c := Enst2DCN.enst2d_cn R Nn ν L a ψ hrun h2 t
  rw [hrun.1.1, e0_trunc R L] at c
  have b := E0Bound.e0_bound R L
  have hc : ratPos.nn (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν)) :=
    ratPos.nn_mul _ _ CNEnergyQ.ex2 (ratPos.nn_mul _ _ (nn_h Nn) hν)
  revert c b hc
  generalize M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν) = c2
  generalize M (E0Bound.pw L.length) (BoxDelta.lsumG (fun e => M (k2 e.1) (vnorm2 e.2)) L) = B
  generalize lsumK (fun k => M (k2 k) (vnorm2 (fieldOf L k))) (box R) = E0
  generalize M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn)))) = W
  generalize lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R) = Et
  intro c b hc
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ c (ratPos.nn_mul _ _ hc b))

end Enst2DUnif

#print axioms Enst2DUnif.e0_trunc
#print axioms Enst2DUnif.nn_h
#print axioms Enst2DUnif.enst2d_unif
