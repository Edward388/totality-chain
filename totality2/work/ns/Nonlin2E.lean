/-
  ns/Nonlin2E.lean — T37 goal NS-CN1c-9d2 (expansion of the nonlinearity in a basis): for the field
  s(c) = Σ_{i<n} c_i E_i (ns/DualSum.sfield),
    nonlin2 R (s c) (s c) k = Σ_{i<n} c_i Σ_{j<n} c_j nonlin2 R E_i E_j k,
  by the bilinearity of ns/Nonlin2S and induction on n. The double sum is written again with sfield, so the
  dual coordinates of the nonlinearity become quadratic forms in c (next piece).
    csc_zero, vsc_zero                0 · a = 0
    nonlin2_congr1, nonlin2_congr2    pointwise equal arguments give equal values
    nonlin2_z1, nonlin2_z2            the zero field in either argument
    exp1, exp2                        expansion in the first and the second argument
    sfield_congr                      sfield of pointwise equal families
    exp12                             the double expansion
  Lean 4 core plus ns/Nonlin2S, ns/DualSum. Proofs by hand.
-/
import ns.Nonlin2S
import ns.DualSum

namespace Nonlin2E
open LibRat LibRing GalerkinQ Nonlin2 Nonlin2S DualSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem csc_zero (a : Cx) : csc ratR.zero a = cz := by
  have e1 : M ratR.zero a.re = ratR.zero := by lib_ring
  have e2 : M ratR.zero a.im = ratR.zero := by lib_ring
  show (⟨M ratR.zero a.re, M ratR.zero a.im⟩ : Cx) = ⟨ratR.zero, ratR.zero⟩
  rw [e1, e2]

theorem vsc_zero (a : V) : vsc ratR.zero a = vz := by
  show (⟨csc ratR.zero a.x, csc ratR.zero a.y, csc ratR.zero a.z⟩ : V) = ⟨cz, cz, cz⟩
  rw [csc_zero, csc_zero, csc_zero]

/-- The summand of the box sum, as a function of the two fields. -/
def summand (R : Nat) (u v : K3 → V) (k p : K3) : V :=
  if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz

theorem nonlin2_eq (R : Nat) (u v : K3 → V) (k : K3) :
    nonlin2 R u v k = vneg (proj k (vsum (box R) (summand R u v k))) := rfl

theorem nonlin2_congr1 (R : Nat) (u u' v : K3 → V) (h : ∀ p, u p = u' p) (k : K3) :
    nonlin2 R u v k = nonlin2 R u' v k := by
  have hs : ∀ p, summand R u v k p = summand R u' v k p := by
    intro p
    show (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz)
      = (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u' p))) (v (ksub k p)) else vz)
    rw [h p]
  rw [nonlin2_eq, nonlin2_eq]
  show vneg (proj k ((box R).foldl (fun s p => vadd s (summand R u v k p)) vz))
    = vneg (proj k ((box R).foldl (fun s p => vadd s (summand R u' v k p)) vz))
  rw [CNZero.foldl_congr _ _ hs (box R) vz]

theorem nonlin2_congr2 (R : Nat) (u v v' : K3 → V) (h : ∀ q, v q = v' q) (k : K3) :
    nonlin2 R u v k = nonlin2 R u v' k := by
  have hs : ∀ p, summand R u v k p = summand R u v' k p := by
    intro p
    show (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz)
      = (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v' (ksub k p)) else vz)
    rw [h (ksub k p)]
  rw [nonlin2_eq, nonlin2_eq]
  show vneg (proj k ((box R).foldl (fun s p => vadd s (summand R u v k p)) vz))
    = vneg (proj k ((box R).foldl (fun s p => vadd s (summand R u v' k p)) vz))
  rw [CNZero.foldl_congr _ _ hs (box R) vz]

theorem nonlin2_z1 (R : Nat) (v : K3 → V) (k : K3) : nonlin2 R (fun _ => vz) v k = vz := by
  have h : ∀ p, (fun _ => vz : K3 → V) p = vsc ratR.zero (v p) := fun p => (vsc_zero (v p)).symm
  rw [nonlin2_congr1 R (fun _ => vz) (fun p => vsc ratR.zero (v p)) v h k, nonlin2_sc1, vsc_zero]

theorem nonlin2_z2 (R : Nat) (u : K3 → V) (k : K3) : nonlin2 R u (fun _ => vz) k = vz := by
  have h : ∀ q, (fun _ => vz : K3 → V) q = vsc ratR.zero (u q) := fun q => (vsc_zero (u q)).symm
  rw [nonlin2_congr2 R u (fun _ => vz) (fun q => vsc ratR.zero (u q)) h k, nonlin2_sc2, vsc_zero]

/-- **Expansion in the first argument.** -/
theorem exp1 (R : Nat) (E : Nat → K3 → V) (c : Nat → Q) (v : K3 → V) : ∀ (n : Nat) (k : K3),
    nonlin2 R (sfield E c n) v k = sfield (fun i k' => nonlin2 R (E i) v k') c n k
  | 0, k => nonlin2_z1 R v k
  | n + 1, k => by
    have h1 := nonlin2_add1 R (sfield E c n) (fun q => vsc (c n) (E n q)) v k
    have h2 := nonlin2_sc1 R (E n) v (c n) k
    show nonlin2 R (fun q => vadd (sfield E c n q) (vsc (c n) (E n q))) v k
      = vadd (sfield (fun i k' => nonlin2 R (E i) v k') c n k) (vsc (c n) (nonlin2 R (E n) v k))
    rw [h1, h2, exp1 R E c v n k]

/-- **Expansion in the second argument.** -/
theorem exp2 (R : Nat) (E : Nat → K3 → V) (c : Nat → Q) (u : K3 → V) : ∀ (n : Nat) (k : K3),
    nonlin2 R u (sfield E c n) k = sfield (fun j k' => nonlin2 R u (E j) k') c n k
  | 0, k => nonlin2_z2 R u k
  | n + 1, k => by
    have h1 := nonlin2_add2 R u (sfield E c n) (fun q => vsc (c n) (E n q)) k
    have h2 := nonlin2_sc2 R u (E n) (c n) k
    show nonlin2 R u (fun q => vadd (sfield E c n q) (vsc (c n) (E n q))) k
      = vadd (sfield (fun j k' => nonlin2 R u (E j) k') c n k) (vsc (c n) (nonlin2 R u (E n) k))
    rw [h1, h2, exp2 R E c u n k]

theorem sfield_congr (F G : Nat → K3 → V) (c : Nat → Q) (h : ∀ i k, F i k = G i k) :
    ∀ (n : Nat) (k : K3), sfield F c n k = sfield G c n k
  | 0, _ => rfl
  | n + 1, k => by
    show vadd (sfield F c n k) (vsc (c n) (F n k)) = vadd (sfield G c n k) (vsc (c n) (G n k))
    rw [sfield_congr F G c h n k, h n k]

/-- **The double expansion**: nonlin2 (s c) (s c) = Σ_i c_i Σ_j c_j nonlin2 E_i E_j. -/
theorem exp12 (R : Nat) (E : Nat → K3 → V) (c : Nat → Q) (n : Nat) (k : K3) :
    nonlin2 R (sfield E c n) (sfield E c n) k
      = sfield (fun i k' => sfield (fun j k'' => nonlin2 R (E i) (E j) k'') c n k') c n k := by
  rw [exp1 R E c (sfield E c n) n k]
  exact sfield_congr _ _ c (fun i k' => exp2 R E c (E i) n k') n k

end Nonlin2E

#print axioms Nonlin2E.csc_zero
#print axioms Nonlin2E.vsc_zero
#print axioms Nonlin2E.summand
#print axioms Nonlin2E.nonlin2_eq
#print axioms Nonlin2E.nonlin2_congr1
#print axioms Nonlin2E.nonlin2_congr2
#print axioms Nonlin2E.nonlin2_z1
#print axioms Nonlin2E.nonlin2_z2
#print axioms Nonlin2E.exp1
#print axioms Nonlin2E.exp2
#print axioms Nonlin2E.sfield_congr
#print axioms Nonlin2E.exp12
