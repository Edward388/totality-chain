/-
  bsd/KRing.lean — BSD goal T39F-E1c-0 (fourth piece): the operations kadd, kmul, kneg of stmt/bsdf/Sha satisfy the
  commutative ring laws on ℚ[t]/(g) for monic g (length n + 1, coefficient 1 at n), as equalities of lists on
  canonical elements. Congruence modulo g is compatible with padd and pmul (cong_padd, cong_pmul), so each law
  reduces through pmod_eq to the coefficient laws of bsd/KPoly.
    cong_padd, cong_pmulL, cong_pmul, pmod_nil, kadd_comm, kadd_assoc, kmul_comm, kmul_assoc, kmul_kadd,
    kadd_nil, kmul_one, kadd_kneg
  Lean 4 core plus bsd/KRem.
-/
import bsd.KRem

namespace KRing
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem

/-! ## Compatibility of congruence -/

theorem qe (a a' b b' x y : Q) (ha : a = addQ a' x) (hb : b = addQ b' y) :
    addQ a b = addQ (addQ a' b') (addQ x y) := by
  rw [ha, hb]
  show ratR.add (ratR.add a' x) (ratR.add b' y) = ratR.add (ratR.add a' b') (ratR.add x y)
  lib_ring

theorem cong_padd (g : QP) {a a' b b' : QP} (h1 : Cong g a a') (h2 : Cong g b b') :
    Cong g (padd a b) (padd a' b') := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨padd u v, fun k => ?_⟩
  rw [coef_padd a b, coef_padd (padd a' b'), coef_padd a' b', pmul_padd g u v k, coef_padd (pmul u g)]
  have e1 : coef a k = addQ (coef a' k) (coef (pmul u g) k) := (hu k).trans (coef_padd a' (pmul u g) k)
  have e2 : coef b k = addQ (coef b' k) (coef (pmul v g) k) := (hv k).trans (coef_padd b' (pmul v g) k)
  exact qe _ _ _ _ _ _ e1 e2

/-- a ≡ a' ⇒ a·b ≡ a'·b. -/
theorem cong_pmulL (g : QP) {a a' : QP} (b : QP) (h : Cong g a a') : Cong g (pmul a b) (pmul a' b) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨pmul u b, ?_⟩
  -- a·b ≃ (a' + u·g)·b ≃ a'·b + (u·g)·b ≃ a'·b + (u·b)·g
  have s1 := pmul_congrL b a _ hu
  have s2 := pmul_padd b a' (pmul u g)
  have s3 : CEq (pmul (pmul u g) b) (pmul (pmul u b) g) :=
    ceq_trans (pmul_assoc g b u) (ceq_trans (pmul_congrR (pmul_comm b g) u) (ceq_symm (pmul_assoc b g u)))
  exact ceq_trans s1 (ceq_trans s2 (padd_congr (ceq_refl _) s3))

theorem cong_pmul (g : QP) {a a' b b' : QP} (h1 : Cong g a a') (h2 : Cong g b b') :
    Cong g (pmul a b) (pmul a' b') := by
  refine cong_trans g (cong_pmulL g b h1) ?_
  have t := cong_pmulL g a' h2
  exact cong_trans g (cong_of_ceq g (pmul_comm b a')) (cong_trans g t (cong_of_ceq g (pmul_comm a' b')))

/-! ## The laws -/

section Laws
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
theorem pmod_nil : pmod g [] = [] :=
  rem_unique g n hg hg1 (pmod g []) [] (pmod_spec g n hg hg1 []).2 rfl (pmod_spec g n hg hg1 []).1
    (by rw [hg]; exact Nat.succ_pos n) (cong_symm g (pmod_cong g []))

theorem padd_comm_c (a b : QP) : CEq (padd a b) (padd b a) := fun k => by
  rw [coef_padd a b, coef_padd b a]
  show ratR.add (coef a k) (coef b k) = ratR.add (coef b k) (coef a k)
  generalize coef a k = x
  generalize coef b k = y
  lib_ring

theorem padd_assoc_c (a b c : QP) : CEq (padd (padd a b) c) (padd a (padd b c)) := fun k => by
  rw [coef_padd (padd a b), coef_padd a b, coef_padd a (padd b c), coef_padd b c]
  show ratR.add (ratR.add (coef a k) (coef b k)) (coef c k) = ratR.add (coef a k) (ratR.add (coef b k) (coef c k))
  generalize coef a k = x
  generalize coef b k = y
  generalize coef c k = z
  lib_ring

include hg hg1 in
theorem kadd_comm (a b : QP) : kadd g a b = kadd g b a :=
  pmod_eq g n hg hg1 (cong_of_ceq g (padd_comm_c a b))

include hg hg1 in
theorem kadd_assoc (a b c : QP) : kadd g (kadd g a b) c = kadd g a (kadd g b c) :=
  pmod_eq g n hg hg1 (cong_trans g (cong_padd g (cong_symm g (pmod_cong g (padd a b))) (cong_refl g c))
    (cong_trans g (cong_of_ceq g (padd_assoc_c a b c)) (cong_padd g (cong_refl g a) (pmod_cong g (padd b c)))))

include hg hg1 in
theorem kmul_comm (a b : QP) : kmul g a b = kmul g b a :=
  pmod_eq g n hg hg1 (cong_of_ceq g (pmul_comm b a))

include hg hg1 in
theorem kmul_assoc (a b c : QP) : kmul g (kmul g a b) c = kmul g a (kmul g b c) :=
  pmod_eq g n hg hg1 (cong_trans g (cong_pmul g (cong_symm g (pmod_cong g (pmul a b))) (cong_refl g c))
    (cong_trans g (cong_of_ceq g (pmul_assoc b c a)) (cong_pmul g (cong_refl g a) (pmod_cong g (pmul b c)))))

theorem pmul_padd_l (a b c : QP) : CEq (pmul a (padd b c)) (padd (pmul a b) (pmul a c)) :=
  ceq_trans (pmul_comm (padd b c) a) (ceq_trans (pmul_padd a b c)
    (padd_congr (pmul_comm a b) (pmul_comm a c)))

include hg hg1 in
theorem kmul_kadd (a b c : QP) : kmul g a (kadd g b c) = kadd g (kmul g a b) (kmul g a c) :=
  pmod_eq g n hg hg1 (cong_trans g (cong_pmul g (cong_refl g a) (cong_symm g (pmod_cong g (padd b c))))
    (cong_trans g (cong_of_ceq g (pmul_padd_l a b c))
      (cong_padd g (pmod_cong g (pmul a b)) (pmod_cong g (pmul a c)))))

theorem padd_nil_eq : ∀ a : QP, padd a [] = a
  | [] => rfl
  | _ :: _ => rfl

theorem kadd_nil (a : QP) (ha : KElt g a) : kadd g a [] = a := by
  show pmod g (padd a []) = a
  rw [padd_nil_eq]
  exact ha

theorem pmul_one_c (a : QP) : CEq (pmul a [oneQ]) a :=
  ceq_trans (pmul_comm [oneQ] a) (ceq_symm (pshift_mul a 0))

theorem qI_one : qI 1 = oneQ := rfl

include hg hg1 in
theorem kmul_one (a : QP) (ha : KElt g a) : kmul g a (kone g) = a := by
  show kmul g a (pmod g [qI 1]) = a
  rw [qI_one]
  have e : kmul g a (pmod g [oneQ]) = pmod g a :=
    pmod_eq g n hg hg1 (cong_trans g (cong_pmul g (cong_refl g a) (cong_symm g (pmod_cong g [oneQ])))
      (cong_of_ceq g (pmul_one_c a)))
  rw [e]
  exact ha

theorem qf (x : Q) : addQ x (mulQ (negQ oneQ) x) = zeroQ := by
  show ratR.add x (ratR.mul (ratR.neg ratR.one) x) = ratR.zero
  lib_ring

include hg hg1 in
theorem kadd_kneg (a : QP) : kadd g a (kneg g a) = [] := by
  have e : kadd g a (kneg g a) = pmod g [] :=
    pmod_eq g n hg hg1 (cong_trans g (cong_padd g (cong_refl g a) (cong_symm g (pmod_cong g (pscale (negQ oneQ) a))))
      (cong_of_ceq g (fun k => by rw [coef_padd, coef_pscale, coef_nil]; exact qf _)))
  rw [e]
  exact pmod_nil g n hg hg1

end Laws

end KRing

#print axioms KRing.cong_padd
#print axioms KRing.cong_pmulL
#print axioms KRing.cong_pmul
#print axioms KRing.pmod_nil
#print axioms KRing.kadd_comm
#print axioms KRing.kadd_assoc
#print axioms KRing.kmul_comm
#print axioms KRing.kmul_assoc
#print axioms KRing.kmul_kadd
#print axioms KRing.kadd_nil
#print axioms KRing.qI_one
#print axioms KRing.kmul_one
#print axioms KRing.kadd_kneg
