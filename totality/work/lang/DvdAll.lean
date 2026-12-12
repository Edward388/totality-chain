/-
  lang/DvdAll — a separable polynomial divides Q when each of its irreducible factors does (LGL P2d-0, T4,
  Tr23e-2: irreducible polynomials of degree 2^m over 𝔽_ℓ). Over a field K with a zero test, 1 ≠ 0 and a factor
  oracle (OracleLift.FacOr, e.g. ℤ/ℓ by FinFac.facOr_Zp):
      a separable monic f is a product of irreducible monics                                     (fac_allF)
  (IrrProd.fac_all without the characteristic-0 part of GoodField.Good);
      f separable, f = H · H · r with H monic of degree ≥ 1  ⇒  False                              (sq_sep)
  (A f + u f′ = 1 and f′ = H (H′ r + (H r)′) make H a unit, NormCoprime.monic_not_unit);
      f separable, every irreducible monic factor H of f divides Q  ⇒  f divides Q               (dvd_all)
  (along the factor list: Q = (Π Hs) b, H ∣ (Π Hs) b, H ∤ Π Hs by sq_sep, so H ∣ b, LibIrrDomain.irr_prime_pol).
    fac_allF, sq_sep, mem_dvd, prod_dvd, dvd_all
  Lean 4 core plus lang/IrrProd and lang/NormCoprime; proofs by hand (lib_ring), no axioms.
-/
import lang.IrrProd
import lang.NormCoprime

namespace DvdAll

open DetChain
open Found.Mot57 (Ext ext_symm ext_trans)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_add mk_mul ext_of_mk)
open HenselPoly (derivP)
open ResEuclid (FieldT)
open MonicD (MonicD)
open DerProd (Sep)
open IrrProd (prodP)
open LibIrrDomain (Irr Dvd')

section
variable {S : Type} (K : CRing S) (F : FieldT K)

/-- **complete factorization of a separable monic polynomial** over a field with a factor oracle. -/
theorem fac_allF (h10 : K.one = K.zero → False) (hFO : OracleLift.FacOr K F) :
    ∀ (N : Nat) (f : List S) (n : Nat), n ≤ N → MonicD K f n → Sep K f →
    Exists fun Hs : List (PolT K F.Z) =>
      (∀ H, H ∈ Hs → Exists fun e : Nat => MonicD K H.1 (e + 1) ∧ Irr (polRing K F.Z) H) ∧
      mk K F.Z f = prodP K F.Z Hs
  | _, f, 0, _, hf, _ => Exists.intro [] (And.intro (fun H h => (IrrProd.nil_false H h).elim) (IrrProd.one_of_monic0 K F.Z f hf))
  | 0, _, _ + 1, hn, _, _ => absurd hn (Nat.not_succ_le_zero _)
  | N + 1, f, n + 1, hn, hf, hs => by
    obtain ⟨A, u, hA⟩ := hs
    obtain ⟨D, e', hD, hirr, W, hW⟩ := hFO f n hf A u hA
    have hW' : mk K F.Z f = (polRing K F.Z).mul (mk K F.Z D.1) W := by
      rw [mk_val K F.Z D]
      exact hW
    obtain ⟨q', k, hq', hk, hfq⟩ := IrrProd.cofactor_gen K F h10 f D.1 e' hD W (n + 1) hf hW'
    have hkN : k ≤ N := by
      have e1 : k + e' = n := Nat.succ.inj ((FTAChain.nadd_assoc k e' 1).symm.trans hk)
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right k e') (Nat.le_of_eq e1)) (Nat.le_of_succ_le_succ hn)
    have hsq := DerProd.sep_factor K F.Z f D.1 q' ⟨A, u, hA⟩ hfq
    obtain ⟨Hs, hHs, hprod⟩ := fac_allF h10 hFO N q' k hkN hq' hsq
    refine ⟨D :: Hs, fun H hH => ?_, ?_⟩
    · cases hH with
      | head => exact ⟨e', hD, hirr⟩
      | tail _ h2 => exact hHs H h2
    · show mk K F.Z f = (polRing K F.Z).mul D (prodP K F.Z Hs)
      rw [hfq, hprod, mk_val K F.Z D]

/-- **a separable polynomial has no square factor of degree ≥ 1.** -/
theorem sq_sep (h10 : K.one = K.zero → False) (f : List S) (hs : Sep K f) (H r : PolT K F.Z) (e : Nat)
    (hH : MonicD K H.1 (e + 1))
    (hf : mk K F.Z f = (polRing K F.Z).mul H ((polRing K F.Z).mul H r)) : False := by
  obtain ⟨A, u, hA⟩ := hs
  have hfe : Ext K f (mulR K H.1 ((polRing K F.Z).mul H r).1) := ext_of_mk K F.Z _ _ (by
    rw [mk_mul, mk_val, mk_val]
    exact hf)
  have hd1 : mk K F.Z (derivP K f) = (polRing K F.Z).add
      ((polRing K F.Z).mul (mk K F.Z (derivP K H.1)) ((polRing K F.Z).mul H r))
      ((polRing K F.Z).mul H (mk K F.Z (derivP K (mulR K H.1 r.1)))) := by
    have hd0 : mk K F.Z (derivP K ((polRing K F.Z).mul H r).1) = mk K F.Z (derivP K (mulR K H.1 r.1)) :=
      DerivCoef.mk_deriv K F.Z (mulR K H.1 r.1)
    rw [mk_eq K F.Z _ _ (DerivCoef.deriv_ext K _ _ hfe), DerProd.der_mul, hd0, mk_val, mk_val]
  have hd2 : mk K F.Z (derivP K (mulR K H.1 r.1)) = (polRing K F.Z).add
      ((polRing K F.Z).mul (mk K F.Z (derivP K H.1)) r) ((polRing K F.Z).mul H (mk K F.Z (derivP K r.1))) := by
    rw [DerProd.der_mul, mk_val, mk_val]
  have h1 := congrArg (fun x => x) (mk_eq K F.Z _ _ hA)
  rw [mk_add, mk_mul, mk_mul, hf, hd1, hd2] at h1
  apply NormCoprime.monic_not_unit K F.Z h10 H
    ((polRing K F.Z).add ((polRing K F.Z).mul (mk K F.Z A) ((polRing K F.Z).mul H r))
      ((polRing K F.Z).mul (mk K F.Z u) ((polRing K F.Z).add
        ((polRing K F.Z).mul (mk K F.Z (derivP K H.1)) r)
        ((polRing K F.Z).add ((polRing K F.Z).mul (mk K F.Z (derivP K H.1)) r)
          ((polRing K F.Z).mul H (mk K F.Z (derivP K r.1))))))) e hH
  rw [← (IrrProd.one_of_monic0 K F.Z [K.one] (MonicD.one_monic K)), ← h1]
  lib_ring

theorem mem_dvd : ∀ (Hs : List (PolT K F.Z)) (H : PolT K F.Z), H ∈ Hs → Dvd' (polRing K F.Z) H (prodP K F.Z Hs)
  | [], H, h => (IrrProd.nil_false H h).elim
  | H' :: Hs, H, h => by
    have h' : List.Mem H (H' :: Hs) := h
    cases h' with
    | head => exact Exists.intro (prodP K F.Z Hs) rfl
    | tail _ h2 =>
      obtain ⟨s, hs⟩ := mem_dvd Hs H h2
      refine Exists.intro ((polRing K F.Z).mul H' s) ?_
      show (polRing K F.Z).mul H' (prodP K F.Z Hs) = _
      rw [hs]
      lib_ring

/-- the product of the factors divides Q. -/
theorem prod_dvd (h10 : K.one = K.zero → False) (Q : PolT K F.Z) : ∀ (Hs : List (PolT K F.Z)) (f : List S),
    (∀ H, H ∈ Hs → Exists fun e : Nat => MonicD K H.1 (e + 1) ∧ Irr (polRing K F.Z) H) →
    (∀ H, H ∈ Hs → Dvd' (polRing K F.Z) H Q) → Sep K f → mk K F.Z f = prodP K F.Z Hs →
    Dvd' (polRing K F.Z) (prodP K F.Z Hs) Q
  | [], _, _, _, _, _ => Exists.intro Q (by
      show Q = (polRing K F.Z).mul (polRing K F.Z).one Q
      lib_ring)
  | H :: Hs, f, hirr, hdq, hs, hf => by
    have hf' : mk K F.Z f = (polRing K F.Z).mul (mk K F.Z H.1) (mk K F.Z (prodP K F.Z Hs).1) := by
      rw [mk_val, mk_val]
      exact hf
    obtain ⟨b, hb⟩ := prod_dvd h10 Q Hs (prodP K F.Z Hs).1 (fun H' h' => hirr H' (List.Mem.tail _ h'))
      (fun H' h' => hdq H' (List.Mem.tail _ h')) (DerProd.sep_factor K F.Z f H.1 _ hs hf') (mk_val K F.Z _)
    obtain ⟨e, hH, hI⟩ := hirr H (List.Mem.head _)
    have hI' : Irr (polRing K F.Z) (mk K F.Z H.1) := by
      rw [mk_val]
      exact hI
    have hHQ : Dvd' (polRing K F.Z) (mk K F.Z H.1) ((polRing K F.Z).mul (mk K F.Z (prodP K F.Z Hs).1) (mk K F.Z b.1)) := by
      rw [mk_val, mk_val, mk_val, ← hb]
      exact hdq H (List.Mem.head _)
    cases LibIrrDomain.irr_prime_pol K F H.1.length (prodP K F.Z Hs).1 b.1 H.1 (Nat.le_refl _) hI' hHQ with
    | inl h1 =>
      obtain ⟨s, hs1⟩ := h1
      rw [mk_val, mk_val] at hs1
      exact (sq_sep K F h10 f hs H s e hH (by rw [hf]; show (polRing K F.Z).mul H (prodP K F.Z Hs) = _; rw [hs1])).elim
    | inr h2 =>
      obtain ⟨c, hc⟩ := h2
      rw [mk_val, mk_val] at hc
      refine Exists.intro c ?_
      show Q = (polRing K F.Z).mul ((polRing K F.Z).mul H (prodP K F.Z Hs)) c
      rw [hb, hc]
      lib_ring

/-- **f separable monic, every irreducible monic factor of f divides Q ⇒ f divides Q.** -/
theorem dvd_all (h10 : K.one = K.zero → False) (hFO : OracleLift.FacOr K F) (f : List S) (n : Nat) (hf : MonicD K f n)
    (hs : Sep K f) (Q : PolT K F.Z)
    (hQ : ∀ H : PolT K F.Z, (Exists fun e : Nat => MonicD K H.1 (e + 1)) → Irr (polRing K F.Z) H →
      Dvd' (polRing K F.Z) H (mk K F.Z f) → Dvd' (polRing K F.Z) H Q) :
    Dvd' (polRing K F.Z) (mk K F.Z f) Q := by
  obtain ⟨Hs, hHs, hprod⟩ := fac_allF K F h10 hFO n f n (Nat.le_refl n) hf hs
  rw [hprod]
  exact prod_dvd K F h10 Q Hs f hHs (fun H hH =>
    match hHs H hH with
    | ⟨e, hm, hi⟩ => hQ H ⟨e, hm⟩ hi (by rw [hprod]; exact mem_dvd K F Hs H hH)) hs hprod

end

end DvdAll

#print axioms DvdAll.fac_allF
#print axioms DvdAll.sq_sep
#print axioms DvdAll.mem_dvd
#print axioms DvdAll.prod_dvd
#print axioms DvdAll.dvd_all
