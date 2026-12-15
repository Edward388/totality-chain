/-
  ns/SfieldLin.lean — T37 goal NS-CN1c-9e4j (3b) (the hypotheses hdiv and hR of ns/GridStepE.cn_step from the
  basis fields): s(c) = sum_{i < n} c_i E_i is divergence free at every mode, and real (conj s(k) = s(-k)), as soon
  as every basis field E_i (i < n) is. Linear in each step: k · (a + q b) = k · a + q (k · b) and
  conj (a + q b) = conj a + q conj b for rational q.
    lin_re          the scalar identity behind both components of kdot
    kdot_step       k · (a + q b) = k · a + q (k · b)
    kdot_zero_step  both zero gives zero
    sfield_div      hdiv for s(c)
    vconj_step      conj (a + q b) = conj a + q conj b
    sfield_conj     hR for s(c)
  Lean 4 core plus ns/DualSum. Proofs by hand.
-/
import ns.DualSum

namespace SfieldLin
open LibRat LibRing GalerkinQ DualSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem lin_re (k1 k2 k3 ax ay az bx b_y bz q : Q) :
    A (A (M k1 (A ax (M q bx))) (M k2 (A ay (M q b_y)))) (M k3 (A az (M q bz)))
      = A (A (A (M k1 ax) (M k2 ay)) (M k3 az)) (M q (A (A (M k1 bx) (M k2 b_y)) (M k3 bz))) := by
  lib_ring

/-- **k · (a + q b) = k · a + q (k · b).** -/
theorem kdot_step (k : K3) (a b : V) (q : Q) :
    kdot k (vadd a (vsc q b)) = cadd (kdot k a) (csc q (kdot k b)) := by
  show (⟨A (A (M (qI k.1) (A a.x.re (M q b.x.re))) (M (qI k.2.1) (A a.y.re (M q b.y.re))))
        (M (qI k.2.2) (A a.z.re (M q b.z.re))),
      A (A (M (qI k.1) (A a.x.im (M q b.x.im))) (M (qI k.2.1) (A a.y.im (M q b.y.im))))
        (M (qI k.2.2) (A a.z.im (M q b.z.im)))⟩ : Cx)
    = ⟨A (A (A (M (qI k.1) a.x.re) (M (qI k.2.1) a.y.re)) (M (qI k.2.2) a.z.re))
        (M q (A (A (M (qI k.1) b.x.re) (M (qI k.2.1) b.y.re)) (M (qI k.2.2) b.z.re))),
      A (A (A (M (qI k.1) a.x.im) (M (qI k.2.1) a.y.im)) (M (qI k.2.2) a.z.im))
        (M q (A (A (M (qI k.1) b.x.im) (M (qI k.2.1) b.y.im)) (M (qI k.2.2) b.z.im)))⟩
  rw [lin_re, lin_re]

theorem kdot_zero_step (k : K3) (a b : V) (q : Q) (ha : kdot k a = cz) (hb : kdot k b = cz) :
    kdot k (vadd a (vsc q b)) = cz := by
  rw [kdot_step, ha, hb]
  show (⟨A ratR.zero (M q ratR.zero), A ratR.zero (M q ratR.zero)⟩ : Cx) = ⟨ratR.zero, ratR.zero⟩
  have e : A ratR.zero (M q ratR.zero) = ratR.zero := by lib_ring
  rw [e]

/-- **s(c) is divergence free when every basis field is.** -/
theorem sfield_div (E : Nat → K3 → V) (c : Nat → Q) :
    ∀ n : Nat, (∀ i k, i < n → kdot k (E i k) = cz) → ∀ k, kdot k (sfield E c n k) = cz
  | 0, _, k => by
    show (⟨A (A (M (qI k.1) ratR.zero) (M (qI k.2.1) ratR.zero)) (M (qI k.2.2) ratR.zero),
        A (A (M (qI k.1) ratR.zero) (M (qI k.2.1) ratR.zero)) (M (qI k.2.2) ratR.zero)⟩ : Cx) = ⟨ratR.zero, ratR.zero⟩
    have e : A (A (M (qI k.1) ratR.zero) (M (qI k.2.1) ratR.zero)) (M (qI k.2.2) ratR.zero) = ratR.zero := by lib_ring
    rw [e]
  | n + 1, hE, k =>
    kdot_zero_step k _ _ (c n) (sfield_div E c n (fun i k' hi => hE i k' (Nat.le.step hi)) k) (hE n k (Nat.le_refl _))

/-- **conj (a + q b) = conj a + q conj b.** -/
theorem vconj_step (a b : V) (q : Q) : vconj (vadd a (vsc q b)) = vadd (vconj a) (vsc q (vconj b)) := by
  have e : ∀ x y : Q, N (A x (M q y)) = A (N x) (M q (N y)) := fun x y => by lib_ring
  show (⟨⟨A a.x.re (M q b.x.re), N (A a.x.im (M q b.x.im))⟩, ⟨A a.y.re (M q b.y.re), N (A a.y.im (M q b.y.im))⟩,
      ⟨A a.z.re (M q b.z.re), N (A a.z.im (M q b.z.im))⟩⟩ : V)
    = ⟨⟨A a.x.re (M q b.x.re), A (N a.x.im) (M q (N b.x.im))⟩, ⟨A a.y.re (M q b.y.re), A (N a.y.im) (M q (N b.y.im))⟩,
      ⟨A a.z.re (M q b.z.re), A (N a.z.im) (M q (N b.z.im))⟩⟩
  rw [e, e, e]

/-- **s(c) is real when every basis field is.** -/
theorem sfield_conj (E : Nat → K3 → V) (c : Nat → Q) :
    ∀ n : Nat, (∀ i k, i < n → vconj (E i k) = E i (kneg k)) → ∀ k, vconj (sfield E c n k) = sfield E c n (kneg k)
  | 0, _, _ => by
    have e : N ratR.zero = ratR.zero := by lib_ring
    show (⟨⟨ratR.zero, N ratR.zero⟩, ⟨ratR.zero, N ratR.zero⟩, ⟨ratR.zero, N ratR.zero⟩⟩ : V)
      = ⟨⟨ratR.zero, ratR.zero⟩, ⟨ratR.zero, ratR.zero⟩, ⟨ratR.zero, ratR.zero⟩⟩
    rw [e]
  | n + 1, hE, k => by
    show vconj (vadd (sfield E c n k) (vsc (c n) (E n k))) = vadd (sfield E c n (kneg k)) (vsc (c n) (E n (kneg k)))
    rw [vconj_step, sfield_conj E c n (fun i k' hi => hE i k' (Nat.le.step hi)) k, hE n k (Nat.le_refl _)]

end SfieldLin

#print axioms SfieldLin.lin_re
#print axioms SfieldLin.kdot_step
#print axioms SfieldLin.kdot_zero_step
#print axioms SfieldLin.sfield_div
#print axioms SfieldLin.vconj_step
#print axioms SfieldLin.sfield_conj
