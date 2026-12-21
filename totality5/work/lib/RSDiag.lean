/-
  lib/RSDiag.lean — T46 shared library, cycle 485 (G145): Rankin–Selberg local factor of diagonal ⊗ diagonal.

  Any commutative ring, α, β : Nat → R, γ p = α_{(dm p).1} β_{(dm p).2}  (flattened index p ↔ (i, j)):
    fl_diag     fl(diag α ⊗ diag β) = diag γ                    (all p, q)
    rs_euler    det(I − x fl(diag α ⊗ diag β)) = Π_{p < mn} (1 − α_{i(p)} β_{j(p)} x)
  (The products of Satake parameters α_i, β_j are the Satake parameters of GL_{nm}: local factor of L(s, π × σ).)
  Lean 4 core only, no axioms.
-/
import lib.KronDetPow

namespace LibRSDiag
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibDivModOwn LibKronDetGen LibCircDet LibEulerSum

variable {R : Type} (K : CRing R)

def γ (m : Nat) (α β : Nat → R) (p : Nat) : R := K.mul (α (dm m p).1) (β (dm m p).2)

theorem fl_diag (m' : Nat) (α β : Nat → R) (p q : Nat) :
    fl (m' + 1) (kron K (dg K α) (dg K β)) p q = dg K (γ K (m' + 1) α β) p q := by
  show K.mul (K.mul (α (dm (m' + 1) q).1) (idM K (dm (m' + 1) p).1 (dm (m' + 1) q).1))
      (K.mul (β (dm (m' + 1) q).2) (idM K (dm (m' + 1) p).2 (dm (m' + 1) q).2))
    = K.mul (K.mul (α (dm (m' + 1) q).1) (β (dm (m' + 1) q).2)) (idM K p q)
  have e' : K.mul (idM K (dm (m' + 1) p).1 (dm (m' + 1) q).1) (idM K (dm (m' + 1) p).2 (dm (m' + 1) q).2) = idM K p q := by
    show K.mul (indK (toSemi K) (decide ((dm (m' + 1) p).1 = (dm (m' + 1) q).1)))
        (indK (toSemi K) (decide ((dm (m' + 1) p).2 = (dm (m' + 1) q).2))) = indK (toSemi K) (decide (p = q))
    have hp' := dm_inv m' p
    have hq' := dm_inv m' q
    cases Nat.decEq (dm (m' + 1) p).1 (dm (m' + 1) q).1 with
    | isTrue e1 =>
      cases Nat.decEq (dm (m' + 1) p).2 (dm (m' + 1) q).2 with
      | isTrue e2 =>
        have : p = q := by rw [← hp'.1, ← hq'.1, e1, e2]
        rw [decide_eq_true e1, decide_eq_true e2, decide_eq_true this]; show K.mul K.one K.one = K.one; lib_ring
      | isFalse e2 =>
        rw [decide_eq_false e2, decide_eq_false (fun (h : p = q) => e2 (by rw [h]))]
        show K.mul _ K.zero = K.zero; lib_ring
    | isFalse e1 =>
      rw [decide_eq_false e1, decide_eq_false (fun (h : p = q) => e1 (by rw [h]))]
      show K.mul K.zero _ = K.zero; lib_ring
  rw [← e']; lib_ring

/-- **det(I − x(diag α ⊗ diag β)) = Π_p (1 − α_{i(p)}β_{j(p)} x).** -/
theorem rs_euler (n' m' : Nat) (α β : Nat → R) (x : R) :
    det K ((m' + 1) * (n' + 1)) (imx K (fl (m' + 1) (kron K (dg K α) (dg K β))) x)
      = prodN K (fun p => K.add K.one (K.neg (K.mul (γ K (m' + 1) α β p) x))) ((m' + 1) * (n' + 1)) := by
  rw [← LibDiagEuler.det_I_x_diag K _ (γ K (m' + 1) α β) x]
  apply det_ext K _; intro p q _ _
  show K.add (idM K p q) (K.neg (K.mul x (fl (m' + 1) (kron K (dg K α) (dg K β)) p q)))
    = K.add (idM K p q) (K.neg (K.mul x (dg K (γ K (m' + 1) α β) p q)))
  rw [fl_diag]

end LibRSDiag

#print axioms LibRSDiag.fl_diag
#print axioms LibRSDiag.rs_euler
