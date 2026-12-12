/-
  lib/HamIso.lean — T46 shared library: H(F_p) ≅ M_2(F_p) (lib/HamSplit) with an explicit inverse, and basic
  structure of the quaternions (commutative ring R; x² + y² = −1 and 2 h = 1 where stated):
    psi            the inverse map M_2 → H:  a = h(P00 + P11), b = h(P01 − P10),
                   c = −(x α + y β), d = −(y α − x β),  α = h(P00 − P11), β = h(P01 + P10)
    phi_psi        φ(ψ P) = P
    psi_phi        ψ(φ u) = u
    norm_psi       det P = 1 ⇒ N(ψ P) = 1        (norm-one quaternions ↔ SL_2)
    center         u i = i u, u j = j u ⇒ b = c = d = 0    (2 ≠ 0, no zero divisors)
    pure_sq        (0, v)² = −(v·v)
    inv_of_norm    N(u) s = 1 ⇒ u (s ū) = 1 ∧ (s ū) u = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HamPow

namespace LibHamIso
open DetChain LibRing LibHamSplit LibHamSplitInj LibHamSL2 LibHamRotKer LibHamAxis

variable {R : Type} (K : CRing R)

def psi (x y h : R) (P : M2 R) : Q4 R :=
  ⟨K.mul h (K.add P.m00 P.m11), K.mul h (K.add P.m01 (K.neg P.m10)),
   K.neg (K.add (K.mul x (K.mul h (K.add P.m00 (K.neg P.m11)))) (K.mul y (K.mul h (K.add P.m01 P.m10)))),
   K.neg (K.add (K.mul y (K.mul h (K.add P.m00 (K.neg P.m11)))) (K.neg (K.mul x (K.mul h (K.add P.m01 P.m10)))))⟩

theorem phi_psi (x y h : R) (hxy : K.add (K.mul x x) (K.mul y y) = K.neg K.one) (hh : K.mul (K.add K.one K.one) h = K.one) :
    ∀ P : M2 R, phi K x y (psi K x y h P) = P
  | ⟨p, q, r, s⟩ => by
    -- every entry is an identity after replacing 1 by 2h and −1 by x² + y²
    have e1 : ∀ t : R, t = K.mul (K.mul (K.add K.one K.one) h) t := fun t => by rw [hh]; lib_ring
    apply m2_ext
    · show K.add (K.mul h (K.add p s)) (K.add (K.mul (K.neg (K.add (K.mul x (K.mul h (K.add p (K.neg s)))) (K.mul y (K.mul h (K.add q r))))) x)
          (K.mul (K.neg (K.add (K.mul y (K.mul h (K.add p (K.neg s)))) (K.neg (K.mul x (K.mul h (K.add q r)))))) y)) = p
      conv => rhs; rw [e1 p]
      rw [show K.mul (K.mul (K.add K.one K.one) h) p
          = K.add (K.mul h (K.add p s)) (K.mul (K.mul h (K.add p (K.neg s))) K.one) by lib_ring]
      rw [show K.mul (K.mul h (K.add p (K.neg s))) K.one = K.mul (K.mul h (K.add p (K.neg s))) (K.neg (K.neg K.one)) by lib_ring, ← hxy]
      lib_ring
    · show K.add (K.mul h (K.add q (K.neg r))) (K.add (K.mul (K.neg (K.add (K.mul x (K.mul h (K.add p (K.neg s)))) (K.mul y (K.mul h (K.add q r))))) y)
          (K.neg (K.mul (K.neg (K.add (K.mul y (K.mul h (K.add p (K.neg s)))) (K.neg (K.mul x (K.mul h (K.add q r)))))) x))) = q
      conv => rhs; rw [e1 q]
      rw [show K.mul (K.mul (K.add K.one K.one) h) q
          = K.add (K.mul h (K.add q (K.neg r))) (K.mul (K.mul h (K.add q r)) K.one) by lib_ring]
      rw [show K.mul (K.mul h (K.add q r)) K.one = K.mul (K.mul h (K.add q r)) (K.neg (K.neg K.one)) by lib_ring, ← hxy]
      lib_ring
    · show K.add (K.neg (K.mul h (K.add q (K.neg r)))) (K.add (K.mul (K.neg (K.add (K.mul x (K.mul h (K.add p (K.neg s)))) (K.mul y (K.mul h (K.add q r))))) y)
          (K.neg (K.mul (K.neg (K.add (K.mul y (K.mul h (K.add p (K.neg s)))) (K.neg (K.mul x (K.mul h (K.add q r)))))) x))) = r
      conv => rhs; rw [e1 r]
      rw [show K.mul (K.mul (K.add K.one K.one) h) r
          = K.add (K.neg (K.mul h (K.add q (K.neg r)))) (K.mul (K.mul h (K.add q r)) K.one) by lib_ring]
      rw [show K.mul (K.mul h (K.add q r)) K.one = K.mul (K.mul h (K.add q r)) (K.neg (K.neg K.one)) by lib_ring, ← hxy]
      lib_ring
    · show K.add (K.mul h (K.add p s)) (K.neg (K.add (K.mul (K.neg (K.add (K.mul x (K.mul h (K.add p (K.neg s)))) (K.mul y (K.mul h (K.add q r))))) x)
          (K.mul (K.neg (K.add (K.mul y (K.mul h (K.add p (K.neg s)))) (K.neg (K.mul x (K.mul h (K.add q r)))))) y))) = s
      conv => rhs; rw [e1 s]
      rw [show K.mul (K.mul (K.add K.one K.one) h) s
          = K.add (K.mul h (K.add p s)) (K.neg (K.mul (K.mul h (K.add p (K.neg s))) K.one)) by lib_ring]
      rw [show K.mul (K.mul h (K.add p (K.neg s))) K.one = K.mul (K.mul h (K.add p (K.neg s))) (K.neg (K.neg K.one)) by lib_ring, ← hxy]
      lib_ring

theorem half (h : R) (hh : K.mul (K.add K.one K.one) h = K.one) (t : R) : K.mul h (K.add t t) = t :=
  calc K.mul h (K.add t t) = K.mul (K.mul (K.add K.one K.one) h) t := by lib_ring
    _ = t := by rw [hh]; lib_ring

theorem psi_phi (x y h : R) (hxy : K.add (K.mul x x) (K.mul y y) = K.neg K.one) (hh : K.mul (K.add K.one K.one) h = K.one) :
    ∀ u : Q4 R, psi K x y h (phi K x y u) = u
  | ⟨a, b, c, d⟩ => by
    have hX := half K h hh (K.add (K.mul c x) (K.mul d y))
    have hY := half K h hh (K.add (K.mul c y) (K.neg (K.mul d x)))
    apply q4_ext
    · calc (psi K x y h (phi K x y ⟨a, b, c, d⟩)).a = K.mul h (K.add a a) := by simp only [psi, phi]; lib_ring
        _ = a := half K h hh a
    · calc (psi K x y h (phi K x y ⟨a, b, c, d⟩)).b = K.mul h (K.add b b) := by simp only [psi, phi]; lib_ring
        _ = b := half K h hh b
    · calc (psi K x y h (phi K x y ⟨a, b, c, d⟩)).c
          = K.neg (K.add (K.mul x (K.mul h (K.add (K.add (K.mul c x) (K.mul d y)) (K.add (K.mul c x) (K.mul d y)))))
              (K.mul y (K.mul h (K.add (K.add (K.mul c y) (K.neg (K.mul d x))) (K.add (K.mul c y) (K.neg (K.mul d x))))))) := by
            simp only [psi, phi]; lib_ring
        _ = K.neg (K.mul c (K.add (K.mul x x) (K.mul y y))) := by rw [hX, hY]; lib_ring
        _ = c := by rw [hxy]; lib_ring
    · calc (psi K x y h (phi K x y ⟨a, b, c, d⟩)).d
          = K.neg (K.add (K.mul y (K.mul h (K.add (K.add (K.mul c x) (K.mul d y)) (K.add (K.mul c x) (K.mul d y)))))
              (K.neg (K.mul x (K.mul h (K.add (K.add (K.mul c y) (K.neg (K.mul d x))) (K.add (K.mul c y) (K.neg (K.mul d x)))))))) := by
            simp only [psi, phi]; lib_ring
        _ = K.neg (K.mul d (K.add (K.mul x x) (K.mul y y))) := by rw [hX, hY]; lib_ring
        _ = d := by rw [hxy]; lib_ring

/-- **Norm-one quaternions correspond to SL_2.** -/
theorem norm_psi (x y h : R) (hxy : K.add (K.mul x x) (K.mul y y) = K.neg K.one) (hh : K.mul (K.add K.one K.one) h = K.one)
    (P : M2 R) (hP : det2 K P = K.one) : hnorm K (psi K x y h P) = K.one := by
  calc hnorm K (psi K x y h P) = det2 K (phi K x y (psi K x y h P)) := (det_phi K x y hxy (psi K x y h P)).symm
    _ = det2 K P := by rw [phi_psi K x y h hxy hh P]
    _ = K.one := hP

def qi : Q4 R := ⟨K.zero, K.one, K.zero, K.zero⟩
def qj : Q4 R := ⟨K.zero, K.zero, K.one, K.zero⟩

theorem neg_self_zero (hK : NoZD K) (h2 : K.add K.one K.one ≠ K.zero) (t : R) (h : t = K.neg t) : t = K.zero :=
  two_cancel K hK h2 t (calc K.mul (K.add K.one K.one) t = K.add t (K.neg (K.neg t)) := by lib_ring
    _ = K.zero := by rw [← h]; lib_ring)

/-- **The center of the quaternions is the base ring.** -/
theorem center (hK : NoZD K) (h2 : K.add K.one K.one ≠ K.zero) :
    ∀ u : Q4 R, hmul K u (qi K) = hmul K (qi K) u → hmul K u (qj K) = hmul K (qj K) u →
      u.b = K.zero ∧ u.c = K.zero ∧ u.d = K.zero
  | ⟨a, b, c, d⟩, hi, hj => by
    have ec : (hmul K ⟨a, b, c, d⟩ (qi K)).c = (hmul K (qi K) ⟨a, b, c, d⟩).c := congrArg Q4.c hi
    have ed : (hmul K ⟨a, b, c, d⟩ (qi K)).d = (hmul K (qi K) ⟨a, b, c, d⟩).d := congrArg Q4.d hi
    have eb : (hmul K ⟨a, b, c, d⟩ (qj K)).d = (hmul K (qj K) ⟨a, b, c, d⟩).d := congrArg Q4.d hj
    have hd : d = K.neg d := calc d = (hmul K ⟨a, b, c, d⟩ (qi K)).c := by simp only [hmul, hmulG, qi]; lib_ring
      _ = (hmul K (qi K) ⟨a, b, c, d⟩).c := ec
      _ = K.neg d := by simp only [hmul, hmulG, qi]; lib_ring
    have hc : c = K.neg c := calc c = (hmul K (qi K) ⟨a, b, c, d⟩).d := by simp only [hmul, hmulG, qi]; lib_ring
      _ = (hmul K ⟨a, b, c, d⟩ (qi K)).d := ed.symm
      _ = K.neg c := by simp only [hmul, hmulG, qi]; lib_ring
    have hb : b = K.neg b := calc b = (hmul K ⟨a, b, c, d⟩ (qj K)).d := by simp only [hmul, hmulG, qj]; lib_ring
      _ = (hmul K (qj K) ⟨a, b, c, d⟩).d := eb
      _ = K.neg b := by simp only [hmul, hmulG, qj]; lib_ring
    exact ⟨neg_self_zero K hK h2 b hb, neg_self_zero K hK h2 c hc, neg_self_zero K hK h2 d hd⟩

theorem pure_sq : ∀ v : R × R × R,
    hmul K (LibHamAxis.pure K v) (LibHamAxis.pure K v) = ⟨K.neg (dot K v v), K.zero, K.zero, K.zero⟩
  | (x1, x2, x3) => by
    apply q4_ext <;> (simp only [LibHamAxis.pure, hmul, hmulG, dot]; lib_ring)

def hsm (s : R) (u : Q4 R) : Q4 R := ⟨K.mul s u.a, K.mul s u.b, K.mul s u.c, K.mul s u.d⟩

theorem inv_of_norm (s : R) : ∀ u : Q4 R, K.mul (hnorm K u) s = K.one →
    hmul K u (hsm K s (hconj K u)) = hone K ∧ hmul K (hsm K s (hconj K u)) u = hone K
  | ⟨a, b, c, d⟩, hs => by
    refine ⟨q4_ext ?_ ?_ ?_ ?_, q4_ext ?_ ?_ ?_ ?_⟩
    · calc (hmul K ⟨a, b, c, d⟩ (hsm K s (hconj K ⟨a, b, c, d⟩))).a = K.mul (hnorm K ⟨a, b, c, d⟩) s := by
            simp only [hmul, hmulG, hsm, hconj, hnorm]; lib_ring
        _ = K.one := hs
    · simp only [hmul, hmulG, hsm, hconj, hone]; lib_ring
    · simp only [hmul, hmulG, hsm, hconj, hone]; lib_ring
    · simp only [hmul, hmulG, hsm, hconj, hone]; lib_ring
    · calc (hmul K (hsm K s (hconj K ⟨a, b, c, d⟩)) ⟨a, b, c, d⟩).a = K.mul (hnorm K ⟨a, b, c, d⟩) s := by
            simp only [hmul, hmulG, hsm, hconj, hnorm]; lib_ring
        _ = K.one := hs
    · simp only [hmul, hmulG, hsm, hconj, hone]; lib_ring
    · simp only [hmul, hmulG, hsm, hconj, hone]; lib_ring
    · simp only [hmul, hmulG, hsm, hconj, hone]; lib_ring

end LibHamIso

#print axioms LibHamIso.phi_psi
#print axioms LibHamIso.half
#print axioms LibHamIso.psi_phi
#print axioms LibHamIso.norm_psi
#print axioms LibHamIso.neg_self_zero
#print axioms LibHamIso.center
#print axioms LibHamIso.pure_sq
#print axioms LibHamIso.inv_of_norm
