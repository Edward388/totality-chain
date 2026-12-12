/-
  lang/HenselDisc — the degree-preserving Hensel step with a non-unit Bézout constant (LGL P2d-0, T4, Tr23f-3a:
  factorizations over ℤ_ℓ of a separable polynomial, lifted from a precision controlled by the discriminant). In
  R[x], from
      g = G1 G2 + (c Q m) e + H f,     a G1 + b G2 = c + m d + H t,     G1 = g1 ++ [1] monic of degree r,
  (c = ℓ^ρ with ρ ≤ v_ℓ(Res(G1, G2)) instead of c = 1 in lang/HenselDeg), divide b e by G1: b e = q G1 + ρ', and put
      G1' = G1 + (Q m) ρ',     G2' = G2 + (Q m)(a e + q G2).
  Then g = G1' G2' + (Q m m) e' + H f' and G1' = g1' ++ [1] keeps its degree: the step loses the factor c once and
  gains m, so starting from precision ℓ^k with k > 2ρ the factorization converges (the bookkeeping of exponents is
  done by the caller).
    step_alg_c       the identity in any commutative ring
    deg_step_c       the step in polRing
  Lean 4 core plus lang/HenselDeg; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselDeg

namespace HenselDisc

open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl)
open Found.Mot58 (addR scal mulR coef_add add_congr mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk)
open HenselDeg (mk_add mk_mul mk_scal mk_cmul len_scal len_addR addR_monic)

theorem step_alg_c {S : Type} (K : CRing S) (C G X1 X2 A B Ee Qq Rh CQ CM CH F D T P P' : S)
    (hP : P = K.mul CQ CM) (hP' : P' = K.mul P CM)
    (hg : G = K.add (K.mul X1 X2) (K.add (K.mul (K.mul C P) Ee) (K.mul CH F)))
    (hb : K.add (K.mul A X1) (K.mul B X2) = K.add C (K.add (K.mul CM D) (K.mul CH T)))
    (hd : K.mul B Ee = K.add (K.mul Qq X1) Rh) :
    G = K.add (K.mul (K.add X1 (K.mul P Rh)) (K.add X2 (K.mul P (K.add (K.mul A Ee) (K.mul Qq X2)))))
        (K.add (K.mul P'
            (K.add (K.neg (K.mul D Ee)) (K.neg (K.mul CQ (K.mul Rh (K.add (K.mul A Ee) (K.mul Qq X2)))))))
          (K.mul CH (K.add F (K.neg (K.mul P (K.mul T Ee)))))) := by
  subst hP' hP
  have hR : Rh = sub K (K.mul B Ee) (K.mul Qq X1) := by rw [hd]; lib_ring
  rw [hg, hR]
  apply Eq.symm
  calc _ = K.add (K.add (K.mul X1 X2) (K.mul (K.mul CQ CM) (K.mul Ee (K.add (K.mul A X1) (K.mul B X2)))))
          (K.add (K.neg (K.mul (K.mul (K.mul CQ CM) CM) (K.mul D Ee)))
            (K.add (K.neg (K.mul (K.mul CQ CM) (K.mul CH (K.mul T Ee)))) (K.mul CH F))) := by lib_ring
    _ = _ := by rw [hb]; lib_ring

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

theorem deg_step_c (g g1 G2 a b e f d t : List R) (c Q m H : R)
    (hg : mk K Z g = (polRing K Z).add ((polRing K Z).mul (mk K Z (g1 ++ [K.one])) (mk K Z G2))
      ((polRing K Z).add ((polRing K Z).mul (mk K Z [K.mul c (K.mul Q m)]) (mk K Z e))
        ((polRing K Z).mul (mk K Z [H]) (mk K Z f))))
    (hb : (polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z (g1 ++ [K.one])))
        ((polRing K Z).mul (mk K Z b) (mk K Z G2))
      = (polRing K Z).add (mk K Z [c]) ((polRing K Z).add ((polRing K Z).mul (mk K Z [m]) (mk K Z d))
        ((polRing K Z).mul (mk K Z [H]) (mk K Z t)))) :
    (addR K g1 (scal K (K.mul Q m) (MonicDiv.divM K g1 (mulR K b e)).2)).length = g1.length ∧
    Exists fun e' : PolT K Z => Exists fun f' : PolT K Z =>
      mk K Z g = (polRing K Z).add
        ((polRing K Z).mul (mk K Z (addR K g1 (scal K (K.mul Q m) (MonicDiv.divM K g1 (mulR K b e)).2) ++ [K.one]))
          (mk K Z (addR K G2 (scal K (K.mul Q m)
            (addR K (mulR K a e) (mulR K (MonicDiv.divM K g1 (mulR K b e)).1 G2))))))
        ((polRing K Z).add ((polRing K Z).mul (mk K Z [K.mul (K.mul Q m) m]) e')
          ((polRing K Z).mul (mk K Z [H]) f')) := by
  have hl : (scal K (K.mul Q m) (MonicDiv.divM K g1 (mulR K b e)).2).length = g1.length := by
    rw [len_scal]; exact MonicDiv.divM_len K g1 (mulR K b e)
  refine ⟨len_addR K _ _ hl, ?_⟩
  have hd : (polRing K Z).mul (mk K Z b) (mk K Z e)
      = (polRing K Z).add ((polRing K Z).mul (mk K Z (MonicDiv.divM K g1 (mulR K b e)).1) (mk K Z (g1 ++ [K.one])))
        (mk K Z (MonicDiv.divM K g1 (mulR K b e)).2) := by
    rw [← mk_mul, ← mk_mul, ← mk_add]
    exact mk_eq K Z _ _ (MonicDiv.divM_ext K g1 (mulR K b e))
  rw [← addR_monic K K.one g1 _ hl, mk_add, mk_add, mk_scal, mk_scal, mk_add, mk_mul, mk_mul]
  rw [mk_cmul K Z c (K.mul Q m)] at hg
  exact ⟨_, _, step_alg_c (polRing K Z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (mk_cmul K Z Q m) (mk_cmul K Z (K.mul Q m) m) hg hb hd⟩

end

end HenselDisc

#print axioms HenselDisc.step_alg_c
#print axioms HenselDisc.deg_step_c
