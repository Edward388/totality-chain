/-
  ns/SW2.lean — T37 goal G795cnR3-S3d-1b (the weight of ns/SW1 is the l1 weight of the nonlinear bounds): for an
  integer z, |qI z| (Open.RQ.absQ) equals qAbs z = qI |z| (ns/CxBd), so the weight s(k) of ns/SW1 is
  |k1|_q + |k2|_q + |k3|_q, and the weighted sizes NonlinSum.gw L q of the triad bounds are s(q) L(q). This joins the
  s-weighted convolution bound (ns/SConv) to the nonlinear term (ns/WienerImp, ns/NonlinW).
    qabs_cases   qAbs z = qI z or qAbs z = -qI z
    abs_qI       absQ (qI z) = qAbs z
    sw_eq        SW1.sw q = qAbs q.1 + qAbs q.2.1 + qAbs q.2.2
    gw_sw        NonlinSum.gw L q = SW1.sw q * L q
  Lean 4 core plus ns/SW1, ns/WienerImp, hodge/LoClamp. Proofs by hand.
-/
import ns.SW1
import ns.WienerImp
import hodge.LoClamp

namespace SW2
open LibRat LibRing GalerkinQ CxBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem qabs_cases (z : Int) : qAbs z = qI z ∨ qAbs z = N (qI z) := by
  cases z with
  | ofNat n => exact Or.inl rfl
  | negSucc n =>
    refine Or.inr ?_
    have e : qI (Int.negSucc n) = negQ (qI (Int.ofNat (n + 1))) := Triad.qI_neg (Int.ofNat (n + 1))
    show qI (Int.ofNat (n + 1)) = N (qI (Int.negSucc n))
    rw [e]
    show qI (Int.ofNat (n + 1)) = N (N (qI (Int.ofNat (n + 1))))
    generalize qI (Int.ofNat (n + 1)) = y
    lib_ring

/-- **|qI z| = qAbs z.** -/
theorem abs_qI (z : Int) : Open.RQ.absQ (qI z) = qAbs z := by
  have hn : ratPos.nn (qAbs z) := nn_nat _
  cases qabs_cases z with
  | inl h =>
    have hp : ratPos.nn (qI z) := by rw [← h]; exact hn
    cases LoClamp.abs_cases (qI z) with
    | inl c => rw [c.1, h]
    | inr c =>
      have z0 := rat_antisymm (qI z) hp c.2
      rw [c.1, h, z0]
      lib_ring
  | inr h =>
    have hm : ratPos.nn (N (qI z)) := by rw [← h]; exact hn
    cases LoClamp.abs_cases (qI z) with
    | inl c =>
      have z0 := rat_antisymm (qI z) c.2 hm
      rw [c.1, h, z0]
      lib_ring
    | inr c => rw [c.1, h]

/-- **The weight of ns/SW1 in qAbs form.** -/
theorem sw_eq (q : K3) : SW1.sw q = A (A (qAbs q.1) (qAbs q.2.1)) (qAbs q.2.2) := by
  unfold SW1.sw
  rw [abs_qI, abs_qI, abs_qI]

/-- **The triad weight is s(q) L(q).** -/
theorem gw_sw (L : K3 → Q) (q : K3) : NonlinSum.gw L q = M (SW1.sw q) (L q) := by
  rw [WienerImp.gw_eq, sw_eq]

end SW2

#print axioms SW2.qabs_cases
#print axioms SW2.abs_qI
#print axioms SW2.sw_eq
#print axioms SW2.gw_sw
