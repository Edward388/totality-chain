/-
  lang/HenselFac — multiplicative Hensel lifting (P2d-0.c, first part) in any commutative ring S, modulo the ideal
  (m^(k+1), H): a factorisation g ≡ G1 G2 with a Bezout relation a G1 + b G2 ≡ 1 mod (m, H) lifts to every power
  of m, with a fixed pair (a, b). Taking S a polynomial ring (coefficients ℤ[y], H the tower polynomial, m = ℓ)
  gives the factor lifting over ℤ_ℓ[y]/(H); degree control (monic G1) is a separate step.
  The lifting data are carried as a structure (no choice): r and d are part of the state.
    FacSt          G1, G2, r, s, d, t with g − G1 G2 = m^(k+1) r + H s and a G1 + b G2 = 1 + m d + H t
    facStep        G1' = G1 + m^(k+1) b r, G2' = G2 + m^(k+1) a r is a state at level k + 1
    facSeq         the sequence of states from a state at level 0
    facSeq_d1      G1 (k+1) − G1 k = m^(k+1) (b r_k)
    facSeq_d2      G2 (k+1) − G2 k = m^(k+1) (a r_k)
  Lean 4 core plus lang/HenselPoly (lib_ring); proofs by hand, no axioms.
-/
import lang.HenselPoly

namespace HenselFac

open DetChain LibRing

variable {R : Type} (K : CRing R)

/-- a factorisation of g modulo (m^(k+1), H) with a Bezout relation modulo (m, H). -/
structure FacSt (g a b m H : R) (k : Nat) where
  G1 : R
  G2 : R
  r : R
  s : R
  d : R
  t : R
  hg : sub K g (K.mul G1 G2) = K.add (K.mul (pw K m (k + 1)) r) (K.mul H s)
  hb : K.add (K.mul a G1) (K.mul b G2) = K.add K.one (K.add (K.mul m d) (K.mul H t))

/-- the factorisation identity at level k + 1 after one lifting step. -/
theorem step_hg (g a b m H G1 G2 r s d t P : R)
    (hg : sub K g (K.mul G1 G2) = K.add (K.mul (K.mul P m) r) (K.mul H s))
    (hb : K.add (K.mul a G1) (K.mul b G2) = K.add K.one (K.add (K.mul m d) (K.mul H t))) :
    sub K g (K.mul (K.add G1 (K.mul (K.mul P m) (K.mul b r))) (K.add G2 (K.mul (K.mul P m) (K.mul a r))))
      = K.add (K.mul (K.mul (K.mul P m) m)
          (K.add (K.neg (K.mul r d)) (K.neg (K.mul P (K.mul (K.mul a b) (K.mul r r))))))
          (K.mul H (K.add s (K.neg (K.mul (K.mul P m) (K.mul r t))))) := by
  have hg2 : g = K.add (K.mul G1 G2) (K.add (K.mul (K.mul P m) r) (K.mul H s)) := by
    rw [← hg]; lib_ring
  rw [hg2]
  calc _ = K.add (K.mul (K.mul P m) r) (K.add (K.mul H s) (K.neg (K.add
            (K.mul (K.mul (K.mul P m) r) (K.add (K.mul a G1) (K.mul b G2)))
            (K.mul (K.mul (K.mul P m) (K.mul P m)) (K.mul (K.mul a b) (K.mul r r)))))) := by lib_ring
    _ = _ := by rw [hb]; lib_ring

/-- the Bezout relation after one lifting step. -/
theorem step_hb (a b m H G1 G2 r d t P : R)
    (hb : K.add (K.mul a G1) (K.mul b G2) = K.add K.one (K.add (K.mul m d) (K.mul H t))) :
    K.add (K.mul a (K.add G1 (K.mul (K.mul P m) (K.mul b r)))) (K.mul b (K.add G2 (K.mul (K.mul P m) (K.mul a r))))
      = K.add K.one (K.add (K.mul m (K.add d (K.mul (K.add K.one K.one) (K.mul P (K.mul (K.mul a b) r)))))
          (K.mul H t)) := by
  calc _ = K.add (K.add (K.mul a G1) (K.mul b G2)) (K.mul (K.add K.one K.one) (K.mul (K.mul P m) (K.mul (K.mul a b) r))) := by
        lib_ring
    _ = _ := by rw [hb]; lib_ring

/-- **one lifting step**: G1' = G1 + m^(k+1) b r, G2' = G2 + m^(k+1) a r. -/
def facStep {g a b m H : R} {k : Nat} (S : FacSt K g a b m H k) : FacSt K g a b m H (k + 1) where
  G1 := K.add S.G1 (K.mul (pw K m (k + 1)) (K.mul b S.r))
  G2 := K.add S.G2 (K.mul (pw K m (k + 1)) (K.mul a S.r))
  r := K.add (K.neg (K.mul S.r S.d)) (K.neg (K.mul (pw K m k) (K.mul (K.mul a b) (K.mul S.r S.r))))
  s := K.add S.s (K.neg (K.mul (pw K m (k + 1)) (K.mul S.r S.t)))
  d := K.add S.d (K.mul (K.add K.one K.one) (K.mul (pw K m k) (K.mul (K.mul a b) S.r)))
  t := S.t
  hg := step_hg K g a b m H S.G1 S.G2 S.r S.s S.d S.t (pw K m k) S.hg S.hb
  hb := step_hb K a b m H S.G1 S.G2 S.r S.d S.t (pw K m k) S.hb

/-- the lifting sequence from a factorisation modulo (m, H). -/
def facSeq {g a b m H : R} (S0 : FacSt K g a b m H 0) : (k : Nat) → FacSt K g a b m H k
  | 0 => S0
  | k + 1 => facStep K (facSeq S0 k)

/-- consecutive first factors differ by a multiple of m^(k+1). -/
theorem facSeq_d1 {g a b m H : R} (S0 : FacSt K g a b m H 0) (k : Nat) :
    sub K (facSeq K S0 (k + 1)).G1 (facSeq K S0 k).G1 = K.mul (pw K m (k + 1)) (K.mul b (facSeq K S0 k).r) := by
  show sub K (K.add (facSeq K S0 k).G1 (K.mul (pw K m (k + 1)) (K.mul b (facSeq K S0 k).r))) (facSeq K S0 k).G1 = _
  lib_ring

/-- consecutive second factors differ by a multiple of m^(k+1). -/
theorem facSeq_d2 {g a b m H : R} (S0 : FacSt K g a b m H 0) (k : Nat) :
    sub K (facSeq K S0 (k + 1)).G2 (facSeq K S0 k).G2 = K.mul (pw K m (k + 1)) (K.mul a (facSeq K S0 k).r) := by
  show sub K (K.add (facSeq K S0 k).G2 (K.mul (pw K m (k + 1)) (K.mul a (facSeq K S0 k).r))) (facSeq K S0 k).G2 = _
  lib_ring

end HenselFac

#print axioms HenselFac.FacSt
#print axioms HenselFac.step_hg
#print axioms HenselFac.step_hb
#print axioms HenselFac.facStep
#print axioms HenselFac.facSeq
#print axioms HenselFac.facSeq_d1
#print axioms HenselFac.facSeq_d2
