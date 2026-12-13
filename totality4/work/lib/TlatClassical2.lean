/-
  lib/TlatClassical2.lean — T46 shared library: from classical modular forms back to lattice functions. For
  F : V → V put f(ω1, ω2) = ω2^(−k) F(ω1/ω2) (with an inverse function inv, x ≠ 0 ⇒ x inv x = 1, and 1 ≠ 0).
    fL                  f(ω) = (inv ω2)^k F(ω1 inv ω2)
    inv_ne_zero         x ≠ 0 ⇒ inv x ≠ 0
    fL_homog            s ≠ 0, ω2 ≠ 0 ⇒ s^k f(s ω) = f(ω)                     (weight k)
    fL_inv              F(M z) = (c z + d)^k F(z) wherever c z + d ≠ 0 ⇒ f(M ω) = f(ω)
                        when ω2 ≠ 0 and c ω1 + d ω2 ≠ 0
    fL_Fz               F(z) = f(z, 1)  (the converse of lib/TlatClassical)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatClassical

namespace LibTlatClassical2
open DetChain LibRing LibHamSplit LibHeckeLattice LibHeckePPs LibMobiusTr LibCastZ LibAutoFactor LibTlatClassical

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)
  (h10 : K.one ≠ K.zero)

/-- The lattice function of F of weight k. -/
def fL (k : Nat) (F : V → V) (ω : V × V) : V := K.mul (pw K (inv ω.2) k) (F (K.mul ω.1 (inv ω.2)))

include hinv h10 in
theorem inv_ne_zero {x : V} (hx : x ≠ K.zero) : inv x ≠ K.zero := fun h => by
  apply h10
  rw [← hinv x hx, h]; lib_ring

include hinv in
/-- **Weight k**: s^k f(s ω) = f(ω). -/
theorem fL_homog (k : Nat) (F : V → V) (s : V) (ω : V × V) (hs : s ≠ K.zero) (h2 : ω.2 ≠ K.zero) :
    K.mul (pw K s k) (fL K inv k F (scl K s ω)) = fL K inv k F ω := by
  have hs' := hinv s hs
  show K.mul (pw K s k) (K.mul (pw K (inv (K.mul s ω.2)) k) (F (K.mul (K.mul s ω.1) (inv (K.mul s ω.2)))))
    = K.mul (pw K (inv ω.2) k) (F (K.mul ω.1 (inv ω.2)))
  rw [inv_mul K inv hinv hs h2]
  have e : K.mul (K.mul s ω.1) (K.mul (inv s) (inv ω.2)) = K.mul ω.1 (inv ω.2) := by
    rw [show K.mul (K.mul s ω.1) (K.mul (inv s) (inv ω.2)) = K.mul (K.mul s (inv s)) (K.mul ω.1 (inv ω.2)) by lib_ring,
      hs']; lib_ring
  rw [e, pw_mul']
  rw [show K.mul (pw K s k) (K.mul (K.mul (pw K (inv s) k) (pw K (inv ω.2) k)) (F (K.mul ω.1 (inv ω.2))))
      = K.mul (K.mul (pw K s k) (pw K (inv s) k)) (K.mul (pw K (inv ω.2) k) (F (K.mul ω.1 (inv ω.2)))) by lib_ring,
    ← pw_mul', hs', pw_one']
  lib_ring

include hinv h10 in
/-- **Invariance**: F automorphic of weight k under M ⇒ f(M ω) = f(ω). -/
theorem fL_inv (k : Nat) (F : V → V) (M : M2 Int)
    (hF : ∀ z, jz K (Mc K M) z ≠ K.zero → F (mob K inv (Mc K M) z) = K.mul (pw K (jz K (Mc K M) z) k) (F z))
    (ω : V × V) (h2 : ω.2 ≠ K.zero) (hw : (actC K M ω).2 ≠ K.zero) :
    fL K inv k F (actC K M ω) = fL K inv k F ω := by
  obtain ⟨w1, w2⟩ := ω
  have h2' : w2 ≠ K.zero := h2
  have hu : K.mul w2 (inv w2) = K.one := hinv w2 h2'
  have hu0 : inv w2 ≠ K.zero := inv_ne_zero K inv hinv h10 h2'
  have huu : K.mul (inv w2) (inv (inv w2)) = K.one := hinv _ hu0
  have hw' : K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2) ≠ K.zero := hw
  have ej : jz K (Mc K M) (K.mul w1 (inv w2))
      = K.mul (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2)) (inv w2) := by
    show K.add (K.mul (castZ K M.m10) (K.mul w1 (inv w2))) (castZ K M.m11) = _
    rw [show K.add (K.mul (castZ K M.m10) (K.mul w1 (inv w2))) (castZ K M.m11)
        = K.add (K.mul (castZ K M.m10) (K.mul w1 (inv w2))) (K.mul (castZ K M.m11) K.one) by lib_ring, ← hu]
    lib_ring
  have hj : jz K (Mc K M) (K.mul w1 (inv w2)) ≠ K.zero := by
    rw [ej]; exact mul_ne_zero K inv hinv hw' hu0
  have em : mob K inv (Mc K M) (K.mul w1 (inv w2))
      = K.mul (K.add (K.mul (castZ K M.m00) w1) (K.mul (castZ K M.m01) w2))
          (inv (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2))) := by
    show K.mul (num K (Mc K M) (K.mul w1 (inv w2))) (inv (jz K (Mc K M) (K.mul w1 (inv w2)))) = _
    rw [ej, inv_mul K inv hinv hw' hu0]
    show K.mul (K.add (K.mul (castZ K M.m00) (K.mul w1 (inv w2))) (castZ K M.m01)) _ = _
    rw [show K.mul (K.add (K.mul (castZ K M.m00) (K.mul w1 (inv w2))) (castZ K M.m01))
          (K.mul (inv (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2))) (inv (inv w2)))
        = K.add (K.mul (K.mul (castZ K M.m00) w1) (K.mul (K.mul (inv w2) (inv (inv w2)))
              (inv (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2)))))
            (K.mul (K.mul (castZ K M.m01) (inv (inv w2)))
              (inv (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2)))) by lib_ring, huu]
    have ei : inv (inv w2) = w2 := by
      calc inv (inv w2) = K.mul (K.mul w2 (inv w2)) (inv (inv w2)) := by rw [hu]; lib_ring
        _ = K.mul w2 (K.mul (inv w2) (inv (inv w2))) := by lib_ring
        _ = w2 := by rw [huu]; lib_ring
    rw [ei]; lib_ring
  show K.mul (pw K (inv (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2))) k)
      (F (K.mul (K.add (K.mul (castZ K M.m00) w1) (K.mul (castZ K M.m01) w2))
        (inv (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2)))))
    = K.mul (pw K (inv w2) k) (F (K.mul w1 (inv w2)))
  rw [← em, hF _ hj, ej, pw_mul']
  have hc := hinv _ hw'
  rw [show K.mul (pw K (inv (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2))) k)
        (K.mul (K.mul (pw K (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2)) k) (pw K (inv w2) k))
          (F (K.mul w1 (inv w2))))
      = K.mul (K.mul (pw K (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2)) k)
          (pw K (inv (K.add (K.mul (castZ K M.m10) w1) (K.mul (castZ K M.m11) w2))) k))
          (K.mul (pw K (inv w2) k) (F (K.mul w1 (inv w2)))) by lib_ring,
    ← pw_mul', hc, pw_one']
  lib_ring

include hinv in
/-- F is recovered as f(z, 1). -/
theorem fL_Fz (k : Nat) (F : V → V) (z : V) (h10 : K.one ≠ K.zero) : Fz K (fL K inv k F) z = F z := by
  have h := hinv K.one h10
  have e : inv K.one = K.one := by
    calc inv K.one = K.mul K.one (inv K.one) := by lib_ring
      _ = K.one := h
  show K.mul (pw K (inv K.one) k) (F (K.mul z (inv K.one))) = F z
  rw [e, pw_one']
  rw [show K.mul z K.one = z by lib_ring]; lib_ring
end

end LibTlatClassical2

#print axioms LibTlatClassical2.inv_ne_zero
#print axioms LibTlatClassical2.fL_homog
#print axioms LibTlatClassical2.fL_inv
#print axioms LibTlatClassical2.fL_Fz
