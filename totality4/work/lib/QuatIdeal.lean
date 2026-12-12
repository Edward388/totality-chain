/-
  lib/QuatIdeal.lean — T46 shared library (G2161, for agent1 T51/G4 (E1b-ii), left ideals Λx + pΛ): in the
  Cayley–Dickson double O ⊕ Oj (LibCDQuat), if p is fixed by the involution and p ∣ N(x), then every element
  y x + p z of the left ideal Λx + pΛ has norm divisible by p.
    padd                componentwise sum of two elements
    qB                  the polar form B(a, b) = a₁b̄₁ + b₁ā₁ − c(a₂b̄₂ + b₂ā₂)
    qn_add              N(a + b) = N(a) + N(b) + B(a, b)
    qB_sc               B(a, (p, 0)·z) = p·B(a, z) when p̄ = p
    qn_sc               N((p, 0)·z) = p²·N(z) when p̄ = p
    ideal_norm          N(y x + p z) = N(y)N(x) + p·(B(yx, z) + p N(z))
    ideal_dvd           N(x) = p m ⇒ N(y x + p z) = p·(N(y) m + B(yx, z) + p N(z))
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.CDQuat

namespace LibQuatIdeal
open DetChain LibRing LibCDQuat

variable {R : Type} {K : CRing R} (S : Inv K) (c : R)

def padd (_S : Inv K) (a b : R × R) : R × R := (K.add a.1 b.1, K.add a.2 b.2)

def qB (a b : R × R) : R :=
  K.add (K.add (K.mul a.1 (S.sg b.1)) (K.mul b.1 (S.sg a.1)))
    (K.neg (K.mul c (K.add (K.mul a.2 (S.sg b.2)) (K.mul b.2 (S.sg a.2)))))

/-- **N(a + b) = N(a) + N(b) + B(a, b).** -/
theorem qn_add (a b : R × R) : qn S c (padd S a b) = K.add (K.add (qn S c a) (qn S c b)) (qB S c a b) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  show K.add (K.mul (K.add a1 b1) (S.sg (K.add a1 b1))) (K.neg (K.mul c (K.mul (K.add a2 b2) (S.sg (K.add a2 b2)))))
    = K.add (K.add (K.add (K.mul a1 (S.sg a1)) (K.neg (K.mul c (K.mul a2 (S.sg a2)))))
        (K.add (K.mul b1 (S.sg b1)) (K.neg (K.mul c (K.mul b2 (S.sg b2))))))
      (K.add (K.add (K.mul a1 (S.sg b1)) (K.mul b1 (S.sg a1)))
        (K.neg (K.mul c (K.add (K.mul a2 (S.sg b2)) (K.mul b2 (S.sg a2))))))
  rw [S.add, S.add]
  generalize S.sg a1 = sa1; generalize S.sg a2 = sa2; generalize S.sg b1 = sb1; generalize S.sg b2 = sb2
  lib_ring

/-- (p, 0)·z = (p z₁, p z₂) -/
theorem sc_l (p : R) (z : R × R) : qm S c (p, K.zero) z = (K.mul p z.1, K.mul p z.2) := by
  show (K.add (K.mul p z.1) (K.mul c (K.mul K.zero (S.sg z.2))), K.add (K.mul p z.2) (K.mul K.zero (S.sg z.1))) = _
  exact pair_eq (by lib_ring) (by lib_ring)

/-- **B(a, p z) = p B(a, z)** for p̄ = p -/
theorem qB_sc {p : R} (hp : S.sg p = p) (a z : R × R) :
    qB S c a (qm S c (p, K.zero) z) = K.mul p (qB S c a z) := by
  rw [sc_l]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨z1, z2⟩ := z
  show K.add (K.add (K.mul a1 (S.sg (K.mul p z1))) (K.mul (K.mul p z1) (S.sg a1)))
      (K.neg (K.mul c (K.add (K.mul a2 (S.sg (K.mul p z2))) (K.mul (K.mul p z2) (S.sg a2)))))
    = K.mul p (K.add (K.add (K.mul a1 (S.sg z1)) (K.mul z1 (S.sg a1)))
      (K.neg (K.mul c (K.add (K.mul a2 (S.sg z2)) (K.mul z2 (S.sg a2))))))
  rw [S.mul, S.mul, hp]
  generalize S.sg a1 = sa1; generalize S.sg a2 = sa2; generalize S.sg z1 = sz1; generalize S.sg z2 = sz2
  lib_ring

/-- **N(p z) = p² N(z)** for p̄ = p -/
theorem qn_sc {p : R} (hp : S.sg p = p) (z : R × R) :
    qn S c (qm S c (p, K.zero) z) = K.mul p (K.mul p (qn S c z)) := by
  rw [sc_l]
  obtain ⟨z1, z2⟩ := z
  show K.add (K.mul (K.mul p z1) (S.sg (K.mul p z1))) (K.neg (K.mul c (K.mul (K.mul p z2) (S.sg (K.mul p z2)))))
    = K.mul p (K.mul p (K.add (K.mul z1 (S.sg z1)) (K.neg (K.mul c (K.mul z2 (S.sg z2))))))
  rw [S.mul, S.mul, hp]
  generalize S.sg z1 = sz1; generalize S.sg z2 = sz2
  lib_ring

/-- **N(y x + p z) = N(y) N(x) + p (B(yx, z) + p N(z)).** -/
theorem ideal_norm (hc : S.sg c = c) {p : R} (hp : S.sg p = p) (x y z : R × R) :
    qn S c (padd S (qm S c y x) (qm S c (p, K.zero) z))
      = K.add (K.mul (qn S c y) (qn S c x)) (K.mul p (K.add (qB S c (qm S c y x) z) (K.mul p (qn S c z)))) := by
  rw [qn_add, qn_mul S c hc, qn_sc S c hp, qB_sc S c hp]
  generalize qn S c y = ny; generalize qn S c x = nx; generalize qn S c z = nz
  generalize qB S c (qm S c y x) z = bb
  lib_ring

/-- **p ∣ N(x) ⇒ p ∣ N(y x + p z)** (explicit cofactor). -/
theorem ideal_dvd (hc : S.sg c = c) {p m : R} (hp : S.sg p = p) {x : R × R} (hx : qn S c x = K.mul p m) (y z : R × R) :
    qn S c (padd S (qm S c y x) (qm S c (p, K.zero) z))
      = K.mul p (K.add (K.add (K.mul (qn S c y) m) (qB S c (qm S c y x) z)) (K.mul p (qn S c z))) := by
  rw [ideal_norm S c hc hp, hx]
  generalize qn S c y = ny; generalize qn S c z = nz
  generalize qB S c (qm S c y x) z = bb
  lib_ring

end LibQuatIdeal

#print axioms LibQuatIdeal.qn_add
#print axioms LibQuatIdeal.sc_l
#print axioms LibQuatIdeal.qB_sc
#print axioms LibQuatIdeal.qn_sc
#print axioms LibQuatIdeal.ideal_norm
#print axioms LibQuatIdeal.ideal_dvd
