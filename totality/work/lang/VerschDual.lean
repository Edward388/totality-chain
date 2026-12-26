/-
  lang/VerschDual — LGL Shimura step, piece E8 (Poincaré duality on H^1: the adjoint of Frobenius is the
  Verschiebung). For a 2 × 2 matrix F on H^1 with the cup pairing ω (lang/WeilPairDet.omega) let
  V = adj F = (d, −b; −c, a). Then
      ω(F v, w) = ω(v, V w)                         (adjoint: V is the transpose of F for the pairing)
      F V = V F = det F · I                         (fv, vf: F V = q when det F = q)
      V = tr F · I − F                              (v_eq: V = a − F)
      tr V = tr F,  det V = det F                   (tr_v, det_v)
  so duality pairs the eigenvalues α, β of Frobenius with q/α = β, q/β = α (the functional equation of lang/ZetaFunEq
  on the level of operators).
    adj, scal, adjoint, fv, vf, v_eq, tr_v, det_v
  Lean 4 core plus lang/WeilPairDet; proofs by hand (lib_ring), no axioms.
-/
import lang.WeilPairDet

namespace VerschDual

open DetChain LibRing FrobTrace2 WeilPairDet

section
variable {R : Type} (K : CRing R)

/-- the adjugate (Verschiebung) of F. -/
def adj (M : M2 R) : M2 R := ⟨M.d, K.neg M.b, K.neg M.c, M.a⟩

/-- the scalar matrix s · I. -/
def scal (s : R) : M2 R := ⟨s, K.zero, K.zero, s⟩

/-- **ω(F v, w) = ω(v, V w).** -/
theorem adjoint (M : M2 R) (x y u t : R) :
    omega K (app K M x y) (u, t) = omega K (x, y) (app K (adj K M) u t) := by
  show K.add (K.mul (K.add (K.mul M.a x) (K.mul M.b y)) t) (K.neg (K.mul (K.add (K.mul M.c x) (K.mul M.d y)) u))
    = K.add (K.mul x (K.add (K.mul (K.neg M.c) u) (K.mul M.a t))) (K.neg (K.mul y (K.add (K.mul M.d u) (K.mul (K.neg M.b) t))))
  lib_ring

theorem fv (M : M2 R) : mul2 K M (adj K M) = scal K (det K M) := by
  show (⟨K.add (K.mul M.a M.d) (K.mul M.b (K.neg M.c)), K.add (K.mul M.a (K.neg M.b)) (K.mul M.b M.a),
      K.add (K.mul M.c M.d) (K.mul M.d (K.neg M.c)), K.add (K.mul M.c (K.neg M.b)) (K.mul M.d M.a)⟩ : M2 R)
    = ⟨K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c)), K.zero, K.zero, K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c))⟩
  have e1 : K.add (K.mul M.a M.d) (K.mul M.b (K.neg M.c)) = K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c)) := by lib_ring
  have e2 : K.add (K.mul M.a (K.neg M.b)) (K.mul M.b M.a) = K.zero := by lib_ring
  have e3 : K.add (K.mul M.c M.d) (K.mul M.d (K.neg M.c)) = K.zero := by lib_ring
  have e4 : K.add (K.mul M.c (K.neg M.b)) (K.mul M.d M.a) = K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c)) := by lib_ring
  rw [e1, e2, e3, e4]

theorem vf (M : M2 R) : mul2 K (adj K M) M = scal K (det K M) := by
  show (⟨K.add (K.mul M.d M.a) (K.mul (K.neg M.b) M.c), K.add (K.mul M.d M.b) (K.mul (K.neg M.b) M.d),
      K.add (K.mul (K.neg M.c) M.a) (K.mul M.a M.c), K.add (K.mul (K.neg M.c) M.b) (K.mul M.a M.d)⟩ : M2 R)
    = ⟨K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c)), K.zero, K.zero, K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c))⟩
  have e1 : K.add (K.mul M.d M.a) (K.mul (K.neg M.b) M.c) = K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c)) := by lib_ring
  have e2 : K.add (K.mul M.d M.b) (K.mul (K.neg M.b) M.d) = K.zero := by lib_ring
  have e3 : K.add (K.mul (K.neg M.c) M.a) (K.mul M.a M.c) = K.zero := by lib_ring
  have e4 : K.add (K.mul (K.neg M.c) M.b) (K.mul M.a M.d) = K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c)) := by lib_ring
  rw [e1, e2, e3, e4]

/-- **V = tr F · I − F, entrywise.** -/
theorem v_eq (M : M2 R) :
    (adj K M).a = K.add (tr K M) (K.neg M.a) ∧ (adj K M).b = K.neg M.b ∧
    (adj K M).c = K.neg M.c ∧ (adj K M).d = K.add (tr K M) (K.neg M.d) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · show M.d = K.add (K.add M.a M.d) (K.neg M.a)
    lib_ring
  · show M.a = K.add (K.add M.a M.d) (K.neg M.d)
    lib_ring

theorem tr_v (M : M2 R) : tr K (adj K M) = tr K M := by
  show K.add M.d M.a = K.add M.a M.d
  lib_ring

theorem det_v (M : M2 R) : det K (adj K M) = det K M := by
  show K.add (K.mul M.d M.a) (K.neg (K.mul (K.neg M.b) (K.neg M.c))) = K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c))
  lib_ring

end

end VerschDual

#print axioms VerschDual.adj
#print axioms VerschDual.scal
#print axioms VerschDual.adjoint
#print axioms VerschDual.fv
#print axioms VerschDual.vf
#print axioms VerschDual.v_eq
#print axioms VerschDual.tr_v
#print axioms VerschDual.det_v
