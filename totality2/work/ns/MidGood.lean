/-
  ns/MidGood.lean — T37 goal G795cnB-E (the midpoint condition for good runs): if two states are good in the sense
  of ns/CNRun.Good (supported in the box, real, divergence free in the box), their midpoint (ns/GalerkinCN.mid) is
  real and divergence free at every frequency, the hypotheses of ns/CNEnergyBox.box_step.
    vconj_mid    conj (q (a + b)) = q (conj a + conj b)
    cz_mid       q (0 + 0) = 0 in Cx
    div_all      a good state is divergence free at every frequency
    mid_real     the midpoint of two good states is real
    mid_div      the midpoint of two good states is divergence free
  Lean 4 core plus ns/CNRun, ns/HalfE, ns/Nonlin2S. Proofs by hand.
-/
import ns.CNRun
import ns.HalfE
import ns.Nonlin2S

namespace MidGood
open LibRat LibRing GalerkinQ GalerkinCN

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem vconj_mid (q : Q) (a b : V) : vconj (vsc q (vadd a b)) = vsc q (vadd (vconj a) (vconj b)) := by
  have e : ∀ x y : Q, N (M q (A x y)) = M q (A (N x) (N y)) := fun x y => by lib_ring
  show (⟨⟨M q (A a.x.re b.x.re), N (M q (A a.x.im b.x.im))⟩, ⟨M q (A a.y.re b.y.re), N (M q (A a.y.im b.y.im))⟩,
      ⟨M q (A a.z.re b.z.re), N (M q (A a.z.im b.z.im))⟩⟩ : V)
    = ⟨⟨M q (A a.x.re b.x.re), M q (A (N a.x.im) (N b.x.im))⟩, ⟨M q (A a.y.re b.y.re), M q (A (N a.y.im) (N b.y.im))⟩,
      ⟨M q (A a.z.re b.z.re), M q (A (N a.z.im) (N b.z.im))⟩⟩
  rw [e, e, e]

theorem cz_mid (q : Q) : csc q (cadd cz cz) = cz := by
  have e : M q (A ratR.zero ratR.zero) = ratR.zero := by lib_ring
  show (⟨M q (A ratR.zero ratR.zero), M q (A ratR.zero ratR.zero)⟩ : Cx) = ⟨ratR.zero, ratR.zero⟩
  rw [e]

theorem div_all (R : Nat) (a : K3 → V) (g : CNRun.Good R a) (k : K3) : kdot k (a k) = cz := by
  cases h : inBox R k with
  | true => exact g.2.2 k h
  | false => rw [g.1 k h]; exact HalfE.kdot_vz k

/-- **The midpoint of two good states is real.** -/
theorem mid_real (R : Nat) (a a' : K3 → V) (g : CNRun.Good R a) (g' : CNRun.Good R a') (k : K3) :
    vconj (mid a a' k) = mid a a' (kneg k) := by
  show vconj (vsc halfQ (vadd (a k) (a' k))) = vsc halfQ (vadd (a (kneg k)) (a' (kneg k)))
  rw [vconj_mid, g.2.1 k, g'.2.1 k]

/-- **The midpoint of two good states is divergence free.** -/
theorem mid_div (R : Nat) (a a' : K3 → V) (g : CNRun.Good R a) (g' : CNRun.Good R a') (k : K3) :
    kdot k (mid a a' k) = cz := by
  show kdot k (vsc halfQ (vadd (a k) (a' k))) = cz
  rw [Nonlin2S.kdot_sc, Nonlin2.kdot_add, div_all R a g k, div_all R a' g' k]
  exact cz_mid halfQ

end MidGood

#print axioms MidGood.vconj_mid
#print axioms MidGood.cz_mid
#print axioms MidGood.div_all
#print axioms MidGood.mid_real
#print axioms MidGood.mid_div
