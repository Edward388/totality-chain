/-
  ns/Half2Val.lean — T37 goal G795cnB2-c5 (i) (the Gram hypothesis for the two-dimensional basis, values): for the
  basis ns/Basis2D.bE2 on h :: t, the first two terms of s(c) vanish at every k other than h and -h, at h they are
  c0 k-perp + c1 i k-perp = (c0 + i c1) k-perp, with squared norm |k-perp|^2 (c0^2 + c1^2), and s(c) on h :: t
  splits as these two terms plus s on t with the shifted coefficients (as ns/HalfVal and ns/SfieldShift for the
  three-dimensional basis).
    lt2, two_off, two_sum, two_at, norm_kvec, norm2_at
    add_comm2, bE2_shift, sfield_cons2
  Lean 4 core plus ns/Basis2D, ns/HalfVal, ns/SfieldShift. Proofs by hand.
-/
import ns.Basis2D
import ns.HalfVal
import ns.SfieldShift

namespace Half2Val
open LibRat LibRing GalerkinQ DualSum CrossBasis HalfE Basis2D HalfVal SfieldShift

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem lt2 (n : Nat) (h : n + 2 < 2) : False :=
  Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))

/-- **The two terms of the mode h vanish off h and -h.** -/
theorem two_off (h : K3) (t : List K3) (c : Nat → Q) (k : K3) (p1 : ¬ k = h) (p2 : ¬ k = kneg h) :
    sfield (bE2 (h :: t)) c 2 k = vz :=
  sfield_off (bE2 (h :: t)) c k 2 (fun i hi =>
    match i, hi with
    | 0, _ => wv_off h (spK h) c1 k p1 p2
    | 1, _ => wv_off h (spK h) ci k p1 p2
    | n + 2, hn => (lt2 n hn).elim)

theorem two_sum (e : K3) (c : Nat → Q) :
    vadd (vadd vz (vsc (c 0) (kvec e c1))) (vsc (c 1) (kvec e ci)) = kvec e ⟨c 0, c 1⟩ :=
  CNZero.v_ext _ _
    (show A (A ratR.zero (M (c 0) (M (qI e.1) ratR.one))) (M (c 1) (M (qI e.1) ratR.zero)) = M (qI e.1) (c 0) by lib_ring)
    (show A (A ratR.zero (M (c 0) (M (qI e.1) ratR.zero))) (M (c 1) (M (qI e.1) ratR.one)) = M (qI e.1) (c 1) by lib_ring)
    (show A (A ratR.zero (M (c 0) (M (qI e.2.1) ratR.one))) (M (c 1) (M (qI e.2.1) ratR.zero)) = M (qI e.2.1) (c 0) by lib_ring)
    (show A (A ratR.zero (M (c 0) (M (qI e.2.1) ratR.zero))) (M (c 1) (M (qI e.2.1) ratR.one)) = M (qI e.2.1) (c 1) by lib_ring)
    (show A (A ratR.zero (M (c 0) (M (qI e.2.2) ratR.one))) (M (c 1) (M (qI e.2.2) ratR.zero)) = M (qI e.2.2) (c 0) by lib_ring)
    (show A (A ratR.zero (M (c 0) (M (qI e.2.2) ratR.zero))) (M (c 1) (M (qI e.2.2) ratR.one)) = M (qI e.2.2) (c 1) by lib_ring)

/-- **The two terms of the mode h at h.** -/
theorem two_at (h : K3) (t : List K3) (c : Nat → Q) : sfield (bE2 (h :: t)) c 2 h = kvec (spK h) ⟨c 0, c 1⟩ := by
  show vadd (vadd vz (vsc (c 0) (wv h (spK h) c1 h))) (vsc (c 1) (wv h (spK h) ci h)) = _
  rw [wv_at, wv_at]
  exact two_sum _ c

/-- **|e z|^2 = |e|^2 |z|^2.** -/
theorem norm_kvec (e : K3) (z : Cx) : vnorm2 (kvec e z) = M (qI (dot3 e e)) (cnorm2 z) := by
  rw [← dot_q e e]
  show A (A (A (M (M (qI e.1) z.re) (M (qI e.1) z.re)) (M (M (qI e.1) z.im) (M (qI e.1) z.im)))
      (A (M (M (qI e.2.1) z.re) (M (qI e.2.1) z.re)) (M (M (qI e.2.1) z.im) (M (qI e.2.1) z.im))))
      (A (M (M (qI e.2.2) z.re) (M (qI e.2.2) z.re)) (M (M (qI e.2.2) z.im) (M (qI e.2.2) z.im)))
    = M (A (A (M (qI e.1) (qI e.1)) (M (qI e.2.1) (qI e.2.1))) (M (qI e.2.2) (qI e.2.2))) (A (M z.re z.re) (M z.im z.im))
  lib_ring

/-- **Squared norm of the two terms at h.** -/
theorem norm2_at (h : K3) (t : List K3) (c : Nat → Q) :
    vnorm2 (sfield (bE2 (h :: t)) c 2 h) = M (qI (dot3 (spK h) (spK h))) (A (M (c 0) (c 0)) (M (c 1) (c 1))) := by
  rw [two_at, norm_kvec]
  all_goals rfl

theorem add_comm2 : ∀ i : Nat, 2 + i = i + 2
  | 0 => rfl
  | i + 1 => congrArg Nat.succ (add_comm2 i)

theorem bE2_shift (h : K3) (t : List K3) (i : Nat) : bE2 (h :: t) (2 + i) = bE2 t i := by
  rw [add_comm2 i]
  all_goals rfl

/-- **s on h :: t splits as the two terms at h plus s on t with the shifted coefficients.** -/
theorem sfield_cons2 (h : K3) (t : List K3) (c : Nat → Q) (n : Nat) (k : K3) :
    sfield (bE2 (h :: t)) c (2 + n) k
      = vadd (sfield (bE2 (h :: t)) c 2 k) (sfield (bE2 t) (fun i => c (2 + i)) n k) := by
  rw [sfield_shift (bE2 (h :: t)) c 2 k n]
  rw [Nonlin2E.sfield_congr (fun i => bE2 (h :: t) (2 + i)) (bE2 t) (fun i => c (2 + i))
    (fun i k' => congrFun (bE2_shift h t i) k') n k]

end Half2Val

#print axioms Half2Val.lt2
#print axioms Half2Val.two_off
#print axioms Half2Val.two_sum
#print axioms Half2Val.two_at
#print axioms Half2Val.norm_kvec
#print axioms Half2Val.norm2_at
#print axioms Half2Val.add_comm2
#print axioms Half2Val.bE2_shift
#print axioms Half2Val.sfield_cons2
