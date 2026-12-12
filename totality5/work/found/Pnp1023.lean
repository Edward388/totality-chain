/-
  T330 piece 1023. found/Pnp1023 -- the inner test Q3L is a computed one-bit test (route (a)-3,
  toward V0c in P_RM: each part of Q3L of Pnp1020 -- the length tests against pow2 m and L, the
  truth-table equalities tabZ m d = q and tabZ m d' = p, and the comparison loop lexS -- is a
  computed one-bit test by Pnp1004, Pnp1010, Pnp1020, and they combine by the Boolean connectives).

  bf_q3L: when p, q, d', d, m and L are computed, pow2 m is polynomially bounded, the truth tables
  are polynomially bounded and the comparison loop is polynomially bounded, [Q3L m L p q d' d] is
  computed.
    * cf_lenOf, bf_q3L.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1020
import found.Pnp1004

namespace Found.Pnp1023

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp1010 (BF bf_and bf_not bf_imp bf_ble bf_beq bf_eqL)
open Found.Pnp1015 (lexS)
open Found.Pnp1020 (Q3L cf_pow2 cf_lexG)

theorem cf_lenOf (R : List Bool -> Prop) (X : List Bool -> List Bool) (cX : CompF R X) :
    CompF R (fun z => tr (X z).length) :=
  cf_comp R (fun _ => True) X _ cX (Found.Owf222.cf_len _) (fun _ _ => True.intro)

theorem bf_q3L (R : List Bool -> Prop) (P Q D' D : List Bool -> List Bool) (M L : List Bool -> Nat)
    (cP : CompF R P) (cQ : CompF R Q) (cD' : CompF R D') (cD : CompF R D)
    (cM : CompF R (fun z => tr (M z))) (cL : CompF R (fun z => tr (L z))) (B : PE)
    (h1 : forall z, R z -> pow2 (M z) <= pe B z.length)
    (h2 : forall z, R z -> pow2 (M z) * (M z + M z + 2) <= pe B z.length)
    (h3 : forall z, R z -> 2 * (Q z).length + 2 * (P z).length + 12 <= pe B z.length) :
    BF R (fun z => Q3L (M z) (L z) (P z) (Q z) (D' z) (D z)) := by
  have cW : CompF R (fun z => tr (pow2 (M z))) := cf_pow2 R M cM B h1
  have tD' : CompF R (fun z => Found.Pnp989.tabZ (M z) (D' z)) := Found.Pnp1004.cf_tabZ R M D' cM cD' B h2
  have tD : CompF R (fun z => Found.Pnp989.tabZ (M z) (D z)) := Found.Pnp1004.cf_tabZ R M D cM cD B h2
  have b1 : BF R (fun z => Nat.beq (P z).length (pow2 (M z))) :=
    bf_beq R (fun z => (P z).length) (fun z => pow2 (M z)) (cf_lenOf R P cP) cW
  have b2 : BF R (fun z => Found.Pnp920.imp (Nat.ble (D' z).length (L z))
      (!(Found.Pnp17.eqL (Found.Pnp989.tabZ (M z) (D' z)) (P z)))) :=
    bf_imp R _ _ (bf_ble R (fun z => (D' z).length) L (cf_lenOf R D' cD') cL)
      (bf_not R _ (bf_eqL R _ P tD' cP))
  have b4 : BF R (fun z => Nat.beq (lexS 0 (Q z) (P z)) 1) :=
    bf_beq R (fun z => lexS 0 (Q z) (P z)) (fun _ => 1) (cf_lexG R Q P cQ cP B h3) (Found.Owf274.cf_one R)
  have b5 : BF R (fun z => Nat.ble (D z).length (L z) && Found.Pnp17.eqL (Found.Pnp989.tabZ (M z) (D z)) (Q z)) :=
    bf_and R _ _ (bf_ble R (fun z => (D z).length) L (cf_lenOf R D cD) cL) (bf_eqL R _ Q tD cQ)
  have b3 : BF R (fun z => Found.Pnp920.imp (Nat.beq (Q z).length (pow2 (M z)))
      (Found.Pnp920.imp (Nat.beq (lexS 0 (Q z) (P z)) 1)
        (Nat.ble (D z).length (L z) && Found.Pnp17.eqL (Found.Pnp989.tabZ (M z) (D z)) (Q z)))) :=
    bf_imp R _ _ (bf_beq R (fun z => (Q z).length) (fun z => pow2 (M z)) (cf_lenOf R Q cQ) cW) (bf_imp R _ _ b4 b5)
  exact cf_ext R _ _ (bf_and R _ _ b1 (bf_and R _ _ b2 b3)) (fun _ _ => rfl)

end Found.Pnp1023

#print axioms Found.Pnp1023.cf_lenOf
#print axioms Found.Pnp1023.bf_q3L
