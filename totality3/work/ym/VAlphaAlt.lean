/-
  ym/VAlphaAlt — T45, G56e-4b5f (a), large L: α_L as an alternating theta partial sum (exact).
  With T_L = Σ_{k ≤ L} Z^{|2k − L|²}, G_i = Z^{i²} and Alt_n(G) = Σ_{i<n} (−1)^i G_i:
      alphaL Z L = T_L − T_{L+1} + Z^{(L+1)²}                               (alpha_T)
      T_{L+2} = T_L + 2·Z^{(L+2)²}                                           (T_two)
      α_L = (−1)^L·(2·Alt_{L+1}(G) − 1) − Z^{(L+1)²}                        (alpha_alt)
  so BooleAlt.boole applies to α_L.  Lean 4 core only, no axioms.
-/
import ym.VXL
import ym.VSum
import ym.ThetaDup4
import ym.BooleAlt
import ym.TailBig

namespace VAlphaAlt

open DetChain LibRing PolyBox VSparse SU2Char LinkIntegral

variable {R : Type} (K : CRing R)

def T (Z : R) (L : Nat) : R :=
  QBinom.sumN K (fun k => pw K Z (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L)) (L + 1)

def G (Z : R) (i : Nat) : R := pw K Z (i * i)

theorem alpha_T (Z : R) (L : Nat) :
    VXL.alphaL K Z L = K.add (K.add (T K Z L) (K.neg (T K Z (L + 1)))) (pw K Z ((L + 1) * (L + 1))) := by
  unfold VXL.alphaL VXL.sub T
  rw [QBinom.sumN_add, VSum.neg_sum]
  have e : QBinom.sumN K (fun k => pw K Z (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1))) (L + 1 + 1)
      = K.add (QBinom.sumN K (fun k => pw K Z (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1))) (L + 1))
          (pw K Z ((L + 1) * (L + 1))) := by
    show K.add _ (pw K Z (CgSplit.dist (2 * (L + 1)) (L + 1) * CgSplit.dist (2 * (L + 1)) (L + 1))) = _
    rw [show 2 * (L + 1) = (L + 1) + (L + 1) by lib_nat, ThetaDup4.dist_right]
  rw [e]
  generalize QBinom.sumN K (fun k => pw K Z (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L)) (L + 1) = a
  generalize QBinom.sumN K (fun k => pw K Z (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1))) (L + 1) = b
  generalize pw K Z ((L + 1) * (L + 1)) = p
  lib_ring

theorem T_two (Z : R) (L : Nat) :
    T K Z (L + 2) = K.add (T K Z L) (K.add (pw K Z ((L + 2) * (L + 2))) (pw K Z ((L + 2) * (L + 2)))) := by
  unfold T
  rw [show L + 2 + 1 = (L + 2) + 1 from rfl, QBinom.sumN_shift]
  have last : QBinom.sumN K (fun k => pw K Z (CgSplit.dist (2 * (k + 1)) (L + 2) * CgSplit.dist (2 * (k + 1)) (L + 2))) (L + 2)
      = K.add (QBinom.sumN K (fun k => pw K Z (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L)) (L + 1))
          (pw K Z ((L + 2) * (L + 2))) := by
    show K.add _ (pw K Z (CgSplit.dist (2 * (L + 1 + 1)) (L + 2) * CgSplit.dist (2 * (L + 1 + 1)) (L + 2))) = _
    rw [show 2 * (L + 1 + 1) = (L + 2) + (L + 2) by lib_nat, ThetaDup4.dist_right]
    rfl
  rw [last]
  show K.add (pw K Z ((L + 2) * (L + 2))) (K.add _ _) = _
  generalize QBinom.sumN K (fun k => pw K Z (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L)) (L + 1) = a
  generalize pw K Z ((L + 2) * (L + 2)) = p
  lib_ring

theorem S_eq (Z : R) : ∀ L,
    K.add (T K Z L) (K.neg (T K Z (L + 1)))
      = K.add (K.mul (AltSplit.sgn K L) (K.add (K.add (BooleAlt.alt K (G K Z) (L + 1)) (BooleAlt.alt K (G K Z) (L + 1)))
            (K.neg K.one)))
          (K.neg (K.add (pw K Z ((L + 1) * (L + 1))) (pw K Z ((L + 1) * (L + 1)))))
  | 0 => by
    show K.add (K.add K.zero (pw K Z 0)) (K.neg (K.add (K.add K.zero (pw K Z 1)) (pw K Z 1)))
      = K.add (K.mul (pwR K (K.neg K.one) 0) (K.add (K.add (K.add K.zero (K.mul (pwR K (K.neg K.one) 0) (pw K Z 0)))
          (K.add K.zero (K.mul (pwR K (K.neg K.one) 0) (pw K Z 0)))) (K.neg K.one)))
        (K.neg (K.add (pw K Z 1) (pw K Z 1)))
    show K.add (K.add K.zero K.one) (K.neg (K.add (K.add K.zero (pw K Z 1)) (pw K Z 1)))
      = K.add (K.mul K.one (K.add (K.add (K.add K.zero (K.mul K.one K.one))
          (K.add K.zero (K.mul K.one K.one))) (K.neg K.one)))
        (K.neg (K.add (pw K Z 1) (pw K Z 1)))
    generalize pw K Z 1 = p
    lib_ring
  | L + 1 => by
    have ih := S_eq Z L
    have hT := T_two K Z L
    have ha : BooleAlt.alt K (G K Z) (L + 1 + 1)
        = K.add (BooleAlt.alt K (G K Z) (L + 1)) (K.mul (AltSplit.sgn K (L + 1)) (pw K Z ((L + 1) * (L + 1)))) := rfl
    have e := AltSplit.sgn_sq K L
    rw [ha, AltSplit.sgn_succ, show L + 1 + 1 = L + 2 from rfl, hT]
    generalize AltSplit.sgn K L = σ at ih e ⊢
    generalize BooleAlt.alt K (G K Z) (L + 1) = a at ih ⊢
    generalize T K Z L = t0 at ih ⊢
    generalize T K Z (L + 1) = t1 at ih ⊢
    generalize pw K Z ((L + 1) * (L + 1)) = p1 at ih ⊢
    generalize pw K Z ((L + 2) * (L + 2)) = p2
    have h1 : t1 = K.add (K.add t0 (K.neg (K.mul σ (K.add (K.add a a) (K.neg K.one))))) (K.add p1 p1) := by
      rw [show t1 = K.add t0 (K.neg (K.add t0 (K.neg t1))) by lib_ring, ih]; lib_ring
    rw [h1]
    have key : K.add (K.mul (K.neg σ) (K.add (K.add (K.add a (K.mul (K.neg σ) p1)) (K.add a (K.mul (K.neg σ) p1))) (K.neg K.one)))
          (K.neg (K.add p2 p2))
        = K.add (K.add (K.neg (K.mul σ (K.add (K.add a a) (K.neg K.one)))) (K.mul (K.mul σ σ) (K.add p1 p1))) (K.neg (K.add p2 p2)) := by
      lib_ring
    rw [key, e]
    lib_ring

theorem alpha_alt (Z : R) (L : Nat) :
    VXL.alphaL K Z L = K.add (K.mul (AltSplit.sgn K L) (K.add (K.add (BooleAlt.alt K (G K Z) (L + 1))
        (BooleAlt.alt K (G K Z) (L + 1))) (K.neg K.one))) (K.neg (pw K Z ((L + 1) * (L + 1)))) := by
  rw [alpha_T, S_eq]
  lib_ring

def H (Z : R) (i : Nat) : R := K.add (pw K Z (i * i)) (K.neg (pw K Z ((i + 1) * (i + 1))))

/-- **α_L = (−1)^L · Σ_{i ≤ L} (−1)^i (Z^{i²} − Z^{(i+1)²})** -/
theorem alpha_H (Z : R) (L : Nat) :
    VXL.alphaL K Z L = K.mul (AltSplit.sgn K L) (BooleAlt.alt K (H K Z) (L + 1)) := by
  have t := BooleAlt.two_alt K (G K Z) (L + 1)
  have d : BooleAlt.alt K (BooleAlt.dlt K (G K Z)) (L + 1) = K.neg (BooleAlt.alt K (H K Z) (L + 1)) := by
    rw [← TailBig.alt_neg]
    unfold BooleAlt.alt
    apply QBinom.sumN_ext
    intro i
    show K.mul (AltSplit.sgn K i) (BooleAlt.dlt K (G K Z) i) = K.mul (AltSplit.sgn K i) (K.neg (H K Z i))
    unfold BooleAlt.dlt G H
    generalize AltSplit.sgn K i = σ
    generalize pw K Z (i * i) = a
    generalize pw K Z ((i + 1) * (i + 1)) = b
    lib_ring
  have g0 : G K Z 0 = K.one := rfl
  have gL : G K Z (L + 1) = pw K Z ((L + 1) * (L + 1)) := rfl
  rw [d, AltSplit.sgn_succ, g0, gL] at t
  have e := AltSplit.sgn_sq K L
  rw [alpha_alt]
  generalize AltSplit.sgn K L = σ at t e ⊢
  generalize BooleAlt.alt K (G K Z) (L + 1) = A at t ⊢
  generalize BooleAlt.alt K (H K Z) (L + 1) = B at t ⊢
  generalize pw K Z ((L + 1) * (L + 1)) = p at t ⊢
  have hA : K.add A A = K.add (K.add K.one (K.mul σ p)) B := by
    rw [show K.add A A = K.mul (K.add K.one K.one) A by lib_ring, t]
    lib_ring
  rw [hA, show K.add (K.mul σ (K.add (K.add (K.add K.one (K.mul σ p)) B) (K.neg K.one))) (K.neg p)
      = K.add (K.mul (K.mul σ σ) p) (K.add (K.mul σ B) (K.neg p)) by lib_ring, e]
  lib_ring

end VAlphaAlt

#print axioms VAlphaAlt.alpha_T
#print axioms VAlphaAlt.T_two
#print axioms VAlphaAlt.S_eq
#print axioms VAlphaAlt.alpha_alt
#print axioms VAlphaAlt.alpha_H
