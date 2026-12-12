/-
  lang/NormCoprime — a factor of the norm is not coprime to g (LGL P2d-0, T4, Tr19). Over a ring L with a zero
  test and 1 ≠ 0:
      MonicD p e, q zero above f  ⇒  coef (p q) (e + f) = coef q f,                            (top_mul)
      a monic polynomial of degree ≥ 1 is not a unit in L[x].                                  (monic_not_unit)
  For a field K with a zero test and 1 ≠ 0, G = h ++ [1] separable, K0 = K[y]/(G), g ∈ K0[x] and H ∈ K[x] monic of
  degree ≥ 1 dividing N(g) (lang/NormAbs on lang/PolCoord), there are no a, b ∈ K0[x] with
      a g + b H = 1.                                                                             (no_bezout_H)
  Proof: apply each conjugate σ_k (lang/NormPolSplit.hat_iota) and multiply over k: the product is
  Π σ_k(a) · φ(N g) + φ(H) R = Π σ_k(a) φ(E) φ(H) + φ(H) R = 1, so φ(H) would be a unit in the splitting ring.
    coef_app_len, coef_app_gt, top_mul, monic_not_unit, prod_lin, unit_of_eq, prodT_mul, prodT_one, no_bezout_H
  Lean 4 core plus lang/TragerAbs; proofs by hand (lib_ring), no axioms.
-/
import lang.TragerAbs

namespace NormCoprime

open DetChain
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans)
open Found.Mot58 (addR scal mulR coef_add coef_scal mul_congr_l mul_congr_r mul_zero_l)
open Found.Mot59 (mul_comm' one_mul)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open PolQuotZ (qRing topNZ topNZ_none topNZ_some)
open ResEuclid (FieldT)
open HenselPoly (derivP)
open MonicD (MonicD monic_ext)
open NormProd (prodT)
open QuotEval (sigH)
open QuotMap (polMapH)
open SplitRing (SR)

section
variable {R : Type} (K : CRing R)

theorem coef_app_len (c : R) : ∀ b : List R, coef K (b ++ [c]) b.length = c
  | [] => rfl
  | _ :: b => coef_app_len c b

theorem coef_app_gt (c : R) : ∀ (b : List R) (i : Nat), b.length < i → coef K (b ++ [c]) i = K.zero
  | [], 0, hi => absurd hi (Nat.lt_irrefl 0)
  | [], _ + 1, _ => rfl
  | _ :: _, 0, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: b, i + 1, hi => coef_app_gt c b i (Nat.lt_of_succ_lt_succ hi)

/-- **the top coefficient of a monic times q.** -/
theorem top_mul (q : List R) (f : Nat) (hq : ∀ i, f < i → coef K q i = K.zero) :
    ∀ (e : Nat) (p : List R), MonicD K p e → coef K (mulR K p q) (e + f) = coef K q f
  | 0, p, hp => by
    have hp1 : Ext K p [K.one] := fun i => by
      cases i with
      | zero => exact hp.1
      | succ j => exact (hp.2 (j + 1) (Nat.zero_lt_succ j)).trans rfl
    rw [Nat.zero_add]
    exact ((mul_congr_l K q p _ hp1) f).trans ((one_mul K q) f)
  | e + 1, [], hp => by
    have h10 : K.zero = K.one := hp.1
    have triv : ∀ x : R, x = K.zero := fun x => by
      have e1 : x = K.mul x K.one := by rw [K.mul_comm, K.one_mul]
      rw [e1, ← h10, mul_zero K]
    exact (triv _).trans (triv _).symm
  | e + 1, a :: p, hp => by
    have ih := top_mul q f hq e p ⟨hp.1, fun i hi => hp.2 (i + 1) (Nat.succ_lt_succ hi)⟩
    have hq0 : coef K q (Nat.succ (e + f)) = K.zero := hq _ (Nat.lt_succ_of_le (Nat.le_add_left f e))
    show coef K (addR K (scal K a q) (K.zero :: mulR K p q)) (e + 1 + f) = coef K q f
    rw [coef_add, coef_scal, Nat.succ_add, hq0]
    show K.add (K.mul a K.zero) (coef K (mulR K p q) (e + f)) = coef K q f
    rw [ih, mul_zero K, K.zero_add]

/-- **a monic polynomial of degree ≥ 1 is not a unit.** -/
theorem monic_not_unit (Z : ZTest K) (h10 : K.one = K.zero → False) (P W : PolT K Z) (e : Nat)
    (hP : MonicD K P.1 (e + 1)) (hW : (polRing K Z).mul P W = (polRing K Z).one) : False := by
  have ev : (mk K Z (mulR K P.1 W.1)).1 = (mk K Z [K.one]).1 := congrArg Subtype.val hW
  have ec : ∀ i, coef K (mulR K P.1 W.1) i = coef K [K.one] i := fun i =>
    ((ext_mk K Z (mulR K P.1 W.1)) i).symm.trans ((congrArg (fun l => coef K l i) ev).trans ((ext_mk K Z [K.one]) i))
  cases hs : topNZ K Z W.1 with
  | none =>
    have hz : Ext K (mulR K P.1 W.1) [] := ext_trans K _ _ _ (mul_congr_r K _ _ (topNZ_none K Z W.1 hs) P.1)
      (ext_trans K _ _ _ (mul_comm' K P.1 []) (mul_zero_l K P.1 [] (ext_refl K [])))
    exact h10 ((ec 0).symm.trans (hz 0))
  | some bc =>
    have ts := topNZ_some K Z W.1 bc hs
    have hW' : Ext K (mulR K P.1 W.1) (mulR K P.1 (bc.1 ++ [bc.2])) := mul_congr_r K _ _ ts.2.1 P.1
    have ht := top_mul K (bc.1 ++ [bc.2]) bc.1.length (coef_app_gt K bc.2 bc.1) (e + 1) P.1 hP
    rw [coef_app_len] at ht
    have h0 : bc.2 = K.zero := by
      rw [← ht, ← hW' (e + 1 + bc.1.length), ec, Nat.succ_add]
      rfl
    have hz := ts.1
    rw [h0, Z.zero] at hz
    exact Bool.noConfusion hz
end

section
variable {A : Type} (KA : CRing A)

/-- Π (X_k + Y_k P) = Π X_k + P R. -/
theorem prod_lin (P : A) : ∀ (n : Nat) (X Y : Nat → A), Exists fun Rr : A =>
    prodT KA n (fun k => KA.add (X k) (KA.mul (Y k) P)) = KA.add (prodT KA n X) (KA.mul P Rr)
  | 0, _, _ => ⟨KA.zero, by
      show KA.one = KA.add KA.one (KA.mul P KA.zero)
      lib_ring⟩
  | n + 1, X, Y => by
    cases prod_lin P n (fun k => X (k + 1)) (fun k => Y (k + 1)) with
    | intro R' hR =>
      refine ⟨KA.add (KA.add (KA.mul (Y 0) (prodT KA n (fun k => X (k + 1)))) (KA.mul (X 0) R'))
        (KA.mul (KA.mul (Y 0) P) R'), ?_⟩
      show KA.mul (KA.add (X 0) (KA.mul (Y 0) P)) (prodT KA n (fun k => KA.add (X (k + 1)) (KA.mul (Y (k + 1)) P)))
        = KA.add (KA.mul (X 0) (prodT KA n (fun k => X (k + 1)))) _
      rw [hR]
      lib_ring

theorem unit_of_eq (P x y z : A) (h : KA.one = KA.add (KA.mul x (KA.mul P y)) (KA.mul P z)) :
    KA.mul P (KA.add (KA.mul x y) z) = KA.one := by
  rw [h]
  lib_ring

theorem prodT_mul : ∀ (n : Nat) (a g : Nat → A),
    prodT KA n (fun k => KA.mul (a k) (g k)) = KA.mul (prodT KA n a) (prodT KA n g)
  | 0, _, _ => by
    show KA.one = KA.mul KA.one KA.one
    rw [KA.one_mul]
  | n + 1, a, g => by
    show KA.mul (KA.mul (a 0) (g 0)) (prodT KA n (fun k => KA.mul (a (k + 1)) (g (k + 1))))
      = KA.mul (KA.mul (a 0) (prodT KA n (fun k => a (k + 1)))) (KA.mul (g 0) (prodT KA n (fun k => g (k + 1))))
    rw [prodT_mul n (fun k => a (k + 1)) (fun k => g (k + 1))]
    lib_ring

theorem prodT_one : ∀ n : Nat, prodT KA n (fun _ => KA.one) = KA.one
  | 0 => rfl
  | n + 1 => by
    show KA.mul KA.one (prodT KA n (fun _ => KA.one)) = KA.one
    rw [prodT_one n, KA.one_mul]
end

/-- **a monic factor of degree ≥ 1 of N(g) is not coprime to g.** -/
theorem no_bezout_H {S : Type} (K : CRing S) (F : FieldT K) (h10 : K.one = K.zero → False)
    (h0 : S) (hs : List S) (aG cG : List S)
    (hB : Ext K (addR K (mulR K aG ((h0 :: hs) ++ [K.one])) (mulR K cG (derivP K ((h0 :: hs) ++ [K.one]))))
      [K.one])
    (g : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))) (H E : PolT K F.Z) (e : Nat)
    (hH : MonicD K H.1 (e + 1))
    (hN : NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) g
      = (polRing K F.Z).mul H E)
    (a b : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)))
    (hab : (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).add
        ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul a g)
        ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul b
          ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H))
      = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).one) : False := by
  have h10' : (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L.one = (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L.zero →
      False :=
    NormDown.nd_nontriv K _ _ (NormDown.ndSR (h0 :: hs).length S K F.Z (h0 :: hs) (Nat.le_refl _)) h10
  -- each conjugate of the Bezout identity
  have eqk : ∀ k, (polRing (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z).add
      ((polRing _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z).mul
        ((polMapH (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z
          (sigH K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs k)
            (NormSplit.roots_root S K F.Z h0 hs k))).f a)
        ((polMapH (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z
          (sigH K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs k)
            (NormSplit.roots_root S K F.Z h0 hs k))).f g))
      ((polRing _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z).mul
        ((polMapH (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z
          (sigH K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs k)
            (NormSplit.roots_root S K F.Z h0 hs k))).f b)
        ((polMapH K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ).f H))
      = (polRing _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z).one := fun k => by
    have e1 := congrArg (polMapH (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) _
      (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z
      (sigH K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs k)
        (NormSplit.roots_root S K F.Z h0 hs k))).f hab
    rw [RHom.add, RHom.mul, RHom.mul, RHom.one,
      NormPolSplit.hat_iota K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z
        (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs)
        (NormSplit.roots_root S K F.Z h0 hs) k H] at e1
    exact e1
  -- multiply over k
  cases prod_lin (polRing (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z)
      ((polMapH K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ).f H)
      (h0 :: hs).length
      (fun k => (polRing _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z).mul
        ((polMapH (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z
          (sigH K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs k)
            (NormSplit.roots_root S K F.Z h0 hs k))).f a)
        ((polMapH (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z
          (sigH K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs k)
            (NormSplit.roots_root S K F.Z h0 hs k))).f g))
      (fun k => (polMapH (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) _
        (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z
        (sigH K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs k)
          (NormSplit.roots_root S K F.Z h0 hs k))).f b) with
  | intro Rr hR =>
    rw [TragerAbs.prodT_congr _ _ _ (fun _ => (polRing _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z).one)
        (fun k _ => eqk k),
      prodT_one, prodT_mul,
      ← NormPolSplit.norm_pol_split K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z
        (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs)
        (NormSplit.roots_root S K F.Z h0 hs) (NormSplit.roots_unit S K F.Z h0 hs aG cG hB) g,
      hN, RHom.mul] at hR
    exact monic_not_unit _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z h10'
      ((polMapH K F.Z _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ).f H)
      _ e
      (monic_ext _ _ _ _ (ext_symm _ _ _ (ext_mk _ _ _))
        (CompMonic.map_monic K _ (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ H.1 (e + 1) hH))
      (unit_of_eq _ _ _ _ _ hR)

end NormCoprime

#print axioms NormCoprime.coef_app_len
#print axioms NormCoprime.coef_app_gt
#print axioms NormCoprime.top_mul
#print axioms NormCoprime.monic_not_unit
#print axioms NormCoprime.prod_lin
#print axioms NormCoprime.unit_of_eq
#print axioms NormCoprime.prodT_mul
#print axioms NormCoprime.prodT_one
#print axioms NormCoprime.no_bezout_H
