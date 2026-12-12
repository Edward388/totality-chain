/-
  lang/CycBase — T49 (residue fields of degree f > 1): **base change of K[C_ℓ]/(N) along a ring map ι : K → F**,
  and the evaluation K[C_ℓ]/(N) → F at z ∈ F with z^ℓ = 1, Σ_(a<ℓ) z^a = 0: a ring map sending u to z. With
  K = 𝔽_q and F a field of order q^f containing an element of order ℓ, this is the residue map at a prime of
  degree f above q, so lang/EisRhoF applies to every prime above q, not only those of degree one.
    hom_zero, hom_neg, hom_sumK, hom_delta     a ring map preserves 0, −, Σ, δ
    mapV, gt_mapV, mapC, gt_mapC               coefficientwise image
    mapC_add, mapC_mul, mapC_one, mapC_u       mapC is a ring map with u ↦ u
    evI, evI_mul, evI_one, evI_u               evI = evK_z ∘ mapC
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycEvalK
import lib.RingTac

namespace CycBase

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {R T : Type} (K : CRing R) (F : CRing T) (ι : R → T)
  (hadd : ∀ x y, ι (K.add x y) = F.add (ι x) (ι y)) (hmul : ∀ x y, ι (K.mul x y) = F.mul (ι x) (ι y))
  (hone : ι K.one = F.one)

include hadd in
theorem hom_zero : ι K.zero = F.zero := by
  have h : ι K.zero = F.add (ι K.zero) (ι K.zero) := by
    rw [← hadd, K.zero_add]
  calc ι K.zero = F.add (F.add (ι K.zero) (ι K.zero)) (F.neg (ι K.zero)) := by lib_ring
    _ = F.add (ι K.zero) (F.neg (ι K.zero)) := by rw [← h]
    _ = F.zero := F.add_neg _

include hadd in
theorem hom_neg (x : R) : ι (K.neg x) = F.neg (ι x) := by
  have h : F.add (ι x) (ι (K.neg x)) = F.zero := by
    rw [← hadd, K.add_neg, hom_zero K F ι hadd]
  calc ι (K.neg x) = F.add (F.add (ι x) (ι (K.neg x))) (F.neg (ι x)) := by lib_ring
    _ = F.add F.zero (F.neg (ι x)) := by rw [h]
    _ = F.neg (ι x) := F.zero_add _

include hadd in
theorem hom_sumK {A : Type} (f : A → R) : ∀ l : List A, ι (sumK K f l) = sumK F (fun a => ι (f a)) l
  | [] => hom_zero K F ι hadd
  | a :: as => by
    show ι (K.add (f a) (sumK K f as)) = F.add (ι (f a)) (sumK F (fun a => ι (f a)) as)
    rw [hadd, hom_sumK f as]

include hadd hone in
theorem hom_delta {G : Type} [DecidableEq G] (y z : G) : ι (delta K y z) = delta F y z := by
  unfold FiniteRecChain.delta
  by_cases h : y = z
  · rw [ite_pos' _ _ h, ite_pos' _ _ h]
    exact hone
  · rw [ite_neg' _ _ h, ite_neg' _ _ h]
    exact hom_zero K F ι hadd

variable (n : Nat)

/-- the coefficientwise image of an element of K[C_ℓ]. -/
def mapV (u : V R (n + 1)) : V T (n + 1) := tb n (fun a => ι (gt K n u a))

theorem gt_mapV (u : V R (n + 1)) (a : Zp n) : gt F n (mapV K ι n u) a = ι (gt K n u a) := gt_tb F n _ a

/-- **the base change K[C_ℓ]/(N) → F[C_ℓ]/(N)**. -/
def mapC (x : CycRing.C K n) : CycRing.C F n := CycRing.qmap F n (mapV K ι n x.val)

include hadd in
theorem gt_mapC (x : CycRing.C K n) (a : Zp n) : gt F n (mapC K F ι n x).val a = ι (gt K n x.val a) := by
  show gt F n (CycRing.red F n (mapV K ι n x.val)) a = _
  rw [CycRing.gt_red, gt_mapV, gt_mapV, x.property, hom_zero K F ι hadd]
  lib_ring

include hadd in
theorem mapC_add (x y : CycRing.C K n) :
    mapC K F ι n ((CycRing.cyc K n).add x y) = (CycRing.cyc F n).add (mapC K F ι n x) (mapC K F ι n y) :=
  CycRing.cext F n _ _ (GroupRing.ext F n _ _ (fun a => by
    rw [gt_mapC K F ι hadd n]
    have e1 : gt K n ((CycRing.cyc K n).add x y).val a = K.add (gt K n x.val a) (gt K n y.val a) :=
      gt_tb K n (fun c => K.add (gt K n x.val c) (gt K n y.val c)) a
    have e2 : gt F n ((CycRing.cyc F n).add (mapC K F ι n x) (mapC K F ι n y)).val a
        = F.add (gt F n (mapC K F ι n x).val a) (gt F n (mapC K F ι n y).val a) :=
      gt_tb F n (fun c => F.add (gt F n (mapC K F ι n x).val c) (gt F n (mapC K F ι n y).val c)) a
    rw [e1, e2, hadd, gt_mapC K F ι hadd n, gt_mapC K F ι hadd n]))

include hadd hmul in
theorem hom_gmul (x y : CycRing.C K n) (c : Zp n) :
    ι (gt K n (gmul K n x.val y.val) c) = gt F n (gmul F n (mapC K F ι n x).val (mapC K F ι n y).val) c := by
  rw [GroupRing.gt_mul, GroupRing.gt_mul, hom_sumK K F ι hadd]
  exact sumK_ext F _ _ (fun b => by rw [hmul, gt_mapC K F ι hadd n, gt_mapC K F ι hadd n]) (L n)

include hadd hmul in
theorem mapC_mul (x y : CycRing.C K n) :
    mapC K F ι n ((CycRing.cyc K n).mul x y) = (CycRing.cyc F n).mul (mapC K F ι n x) (mapC K F ι n y) :=
  CycRing.cext F n _ _ (GroupRing.ext F n _ _ (fun a => by
    rw [gt_mapC K F ι hadd n]
    show ι (gt K n (CycRing.red K n (gmul K n x.val y.val)) a)
      = gt F n (CycRing.red F n (gmul F n (mapC K F ι n x).val (mapC K F ι n y).val)) a
    rw [CycRing.gt_red, CycRing.gt_red, hadd, hom_neg K F ι hadd, hom_gmul K F ι hadd hmul n,
      hom_gmul K F ι hadd hmul n]))

include hadd hone in
theorem mapC_one : mapC K F ι n (CycRing.cyc K n).one = (CycRing.cyc F n).one :=
  CycRing.cext F n _ _ (GroupRing.ext F n _ _ (fun a => by
    rw [gt_mapC K F ι hadd n]
    show ι (gt K n (CycRing.red K n (gone K n)) a) = gt F n (CycRing.red F n (gone F n)) a
    rw [CycRing.gt_red, CycRing.gt_red, hadd, hom_neg K F ι hadd]
    have e1 : ∀ c, gt K n (gone K n) c = delta K c (ring n).zero := fun c => gt_tb K n _ c
    have e2 : ∀ c, gt F n (gone F n) c = delta F c (ring n).zero := fun c => gt_tb F n _ c
    rw [e1, e1, e2, e2, hom_delta K F ι hadd hone, hom_delta K F ι hadd hone]))

include hadd hmul hone in
theorem mapC_u : mapC K F ι n (CycUnit.u K n) = CycUnit.u F n :=
  CycRing.cext F n _ _ (GroupRing.ext F n _ _ (fun a => by
    rw [gt_mapC K F ι hadd n]
    show ι (gt K n (CycRing.red K n (mono K n (ring n).one K.one)) a)
      = gt F n (CycRing.red F n (mono F n (ring n).one F.one)) a
    rw [CycRing.gt_red, CycRing.gt_red, hadd, hom_neg K F ι hadd, gt_mono, gt_mono, gt_mono, gt_mono, hmul, hmul, hone,
      hom_delta K F ι hadd hone, hom_delta K F ι hadd hone]))

variable (z : T)

/-- **evaluation at z ∈ F after base change**. -/
def evI (x : CycRing.C K n) : T := CycEvalK.evK F n z (mapC K F ι n x)

include hadd hmul in
theorem evI_mul (hz : pw F z (n + 1) = F.one) (hs : CycChar.gs F z (n + 1) = F.zero) (x y : CycRing.C K n) :
    evI K F ι n z ((CycRing.cyc K n).mul x y) = F.mul (evI K F ι n z x) (evI K F ι n z y) := by
  unfold evI
  rw [mapC_mul K F ι hadd hmul n]
  exact CycEvalK.evK_mul F n z hz hs _ _

include hadd hone in
theorem evI_one (hz : pw F z (n + 1) = F.one) (hs : CycChar.gs F z (n + 1) = F.zero) :
    evI K F ι n z (CycRing.cyc K n).one = F.one := by
  unfold evI
  rw [mapC_one K F ι hadd hone n]
  exact CycEvalK.evK_one F n z hz hs

include hadd hmul hone in
theorem evI_u (hz : pw F z (n + 1) = F.one) (hs : CycChar.gs F z (n + 1) = F.zero) :
    evI K F ι n z (CycUnit.u K n) = z := by
  unfold evI
  rw [mapC_u K F ι hadd hmul hone n]
  exact CycEvalK.evK_u F n z hz hs

end CycBase

#print axioms CycBase.hom_zero
#print axioms CycBase.hom_neg
#print axioms CycBase.hom_sumK
#print axioms CycBase.hom_delta
#print axioms CycBase.gt_mapV
#print axioms CycBase.gt_mapC
#print axioms CycBase.mapC_add
#print axioms CycBase.hom_gmul
#print axioms CycBase.mapC_mul
#print axioms CycBase.mapC_one
#print axioms CycBase.mapC_u
#print axioms CycBase.evI_mul
#print axioms CycBase.evI_one
#print axioms CycBase.evI_u
