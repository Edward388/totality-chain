/-
  lang/PiDiv — under Dedekind's condition the maximal ideal (ℓ, t) of the layer is (t) up to ℓ^(N+1) (LGL P2d-0,
  T4, Tr23f-3g, K7c, MG8-b). In a commutative ring with t^e + ℓ F = 0 (e = e′ + 1; t = φ(θ), F = F(θ)):
      z U + t V = 1 + ℓ W   ⇒   z X = 1 + ℓ^N Y        (an element that is a unit modulo (ℓ, t))        (unit_res)
      F X = 1 + ℓ^N Y        ⇒   ℓ = t (−t^e′ X) + ℓ^(N+1) (−Y)                                       (ell_in_t)
      z = ℓ a + t b          ⇒   z = t (b − t^e′ X a) + ℓ^(N+1) (−Y a)                                (m_in_t)
    unit_res, ell_in_t, m_in_t
  Lean 4 core plus lang/UnitNil; proofs by hand (lib_ring), no axioms.
-/
import lang.UnitNil
import lib.RingTac

namespace PiDiv

open DetChain LibRing UnitNil

section
variable {R : Type} (K : CRing R)

/-- **an element that is a unit modulo (ℓ, t) is a unit modulo every ℓ^N.** -/
theorem unit_res (t F z U V W l : R) (e : Nat) (hG : K.add (pw K t e) (K.mul l F) = K.zero)
    (hB : K.add (K.mul z U) (K.mul t V) = K.add K.one (K.mul l W)) (N : Nat) :
    Exists fun X : R => Exists fun Y : R => K.mul z X = K.add K.one (K.mul (pw K l N) Y) := by
  obtain ⟨Z, hZ⟩ := bin_l K (K.mul t V) (K.neg W) l e
  have hab : K.mul z U = sub K K.one (K.add (K.mul t V) (K.mul l (K.neg W))) := by
    calc K.mul z U = K.add (K.add (K.mul z U) (K.mul t V)) (K.neg (K.mul t V)) := by lib_ring
      _ = K.add (K.add K.one (K.mul l W)) (K.neg (K.mul t V)) := by rw [hB]
      _ = _ := by lib_ring
  have ht : pw K t e = K.neg (K.mul l F) := by
    calc pw K t e = K.add (K.add (pw K t e) (K.mul l F)) (K.neg (K.mul l F)) := by lib_ring
      _ = K.add K.zero (K.neg (K.mul l F)) := by rw [hG]
      _ = K.neg (K.mul l F) := by lib_ring
  have hm : pw K (K.add (K.mul t V) (K.mul l (K.neg W))) e
      = K.mul l (K.add Z (K.neg (K.mul F (pw K V e)))) := by
    rw [hZ, pw_mul', ht]
    lib_ring
  obtain ⟨X, hX⟩ := unit_lift K z U _ l _ e hab hm N
  refine ⟨X, K.neg (pw K (K.add Z (K.neg (K.mul F (pw K V e)))) N), ?_⟩
  rw [hX]
  show K.add K.one (K.neg (K.mul (pw K l N) (pw K (K.add Z (K.neg (K.mul F (pw K V e)))) N))) = _
  lib_ring

/-- **ℓ lies in (t) up to ℓ^(N+1).** -/
theorem ell_in_t (t F l X Y : R) (e' N : Nat) (hG : K.add (pw K t (e' + 1)) (K.mul l F) = K.zero)
    (hX : K.mul F X = K.add K.one (K.mul (pw K l N) Y)) :
    l = K.add (K.mul t (K.neg (K.mul (pw K t e') X))) (K.mul (pw K l (N + 1)) (K.neg Y)) := by
  have e1 : K.mul l (K.mul F X) = K.add l (K.mul (pw K l (N + 1)) Y) := by
    rw [hX]
    show K.mul l (K.add K.one (K.mul (pw K l N) Y)) = K.add l (K.mul (K.mul (pw K l N) l) Y)
    lib_ring
  have e2 : K.mul l F = K.neg (K.mul (pw K t e') t) := by
    calc K.mul l F = K.add (K.add (pw K t (e' + 1)) (K.mul l F)) (K.neg (pw K t (e' + 1))) := by lib_ring
      _ = K.add K.zero (K.neg (pw K t (e' + 1))) := by rw [hG]
      _ = K.neg (K.mul (pw K t e') t) := by
        show K.add K.zero (K.neg (K.mul (pw K t e') t)) = _
        lib_ring
  calc l = K.add (K.add l (K.mul (pw K l (N + 1)) Y)) (K.neg (K.mul (pw K l (N + 1)) Y)) := by lib_ring
    _ = K.add (K.mul l (K.mul F X)) (K.neg (K.mul (pw K l (N + 1)) Y)) := by rw [e1]
    _ = K.add (K.mul (K.mul l F) X) (K.neg (K.mul (pw K l (N + 1)) Y)) := by lib_ring
    _ = K.add (K.mul (K.neg (K.mul (pw K t e') t)) X) (K.neg (K.mul (pw K l (N + 1)) Y)) := by rw [e2]
    _ = _ := by lib_ring

/-- **an element of (ℓ, t) lies in (t) up to ℓ^(N+1).** -/
theorem m_in_t (t F l X Y z a b : R) (e' N : Nat) (hG : K.add (pw K t (e' + 1)) (K.mul l F) = K.zero)
    (hX : K.mul F X = K.add K.one (K.mul (pw K l N) Y)) (hz : z = K.add (K.mul l a) (K.mul t b)) :
    z = K.add (K.mul t (K.add b (K.neg (K.mul (K.mul (pw K t e') X) a))))
      (K.mul (pw K l (N + 1)) (K.neg (K.mul Y a))) := by
  have e := ell_in_t K t F l X Y e' N hG hX
  rw [hz]
  calc K.add (K.mul l a) (K.mul t b)
      = K.add (K.mul (K.add (K.mul t (K.neg (K.mul (pw K t e') X))) (K.mul (pw K l (N + 1)) (K.neg Y))) a)
          (K.mul t b) := by rw [← e]
    _ = _ := by lib_ring

end

end PiDiv

#print axioms PiDiv.unit_res
#print axioms PiDiv.ell_in_t
#print axioms PiDiv.m_in_t
