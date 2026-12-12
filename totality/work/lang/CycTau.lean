/-
  lang/CycTau — T49 (from A to α, step 2): **the Galois automorphism τ_c of E = R[C_ℓ]/(N)**, u ↦ u^c, and
  ring maps commute with evaluation:
    hom_zero, hom_neg, hom_castN, hom_castZ, hom_pw, hom_sumK    a map preserving +, ·, 1 is a ring map
    hom_phz      f(φ_z(v)) = φ_(f z)(v)
    tau          τ(x) := [σ_c(x)]  (CycGal.gsig with c·d = 1)
    tau_qmap     τ([v]) = [σ_c v]
    tau_add, tau_mul, tau_one        τ is a ring map E → E
    tau_u        τ(u) = u^c
    tau_phz      τ(φ_u(v)) = φ_(u^c)(v)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycGal
import lang.CycUnit
import lang.PhzSum
import lib.RingTac
import lib.Semi

namespace CycTau

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open LibRing (castZ castN)

section Hom

variable {S T : Type} (E : CRing S) (F : CRing T) (f : S → T)
  (hadd : ∀ x y, f (E.add x y) = F.add (f x) (f y)) (hmul : ∀ x y, f (E.mul x y) = F.mul (f x) (f y))
  (hone : f E.one = F.one)

include hadd in
theorem hom_zero : f E.zero = F.zero := by
  have h := hadd E.zero E.zero
  rw [show E.add E.zero E.zero = E.zero by lib_ring] at h
  calc f E.zero = F.add (F.add (f E.zero) (f E.zero)) (F.neg (f E.zero)) := by lib_ring
    _ = F.add (f E.zero) (F.neg (f E.zero)) := by rw [← h]
    _ = F.zero := by lib_ring

include hadd in
theorem hom_neg (x : S) : f (E.neg x) = F.neg (f x) := by
  have h := hadd (E.neg x) x
  rw [show E.add (E.neg x) x = E.zero by lib_ring, hom_zero E F f hadd] at h
  calc f (E.neg x) = F.add (F.add (f (E.neg x)) (f x)) (F.neg (f x)) := by lib_ring
    _ = F.add F.zero (F.neg (f x)) := by rw [← h]
    _ = F.neg (f x) := by lib_ring

include hadd hone in
theorem hom_castN : ∀ n, f (castN E n) = castN F n
  | 0 => hom_zero E F f hadd
  | n + 1 => by
    show f (E.add E.one (castN E n)) = F.add F.one (castN F n)
    rw [hadd, hone, hom_castN n]

include hadd hone in
theorem hom_castZ : ∀ k, f (castZ E k) = castZ F k
  | .ofNat n => hom_castN E F f hadd hone n
  | .negSucc n => by
    show f (E.neg (castN E (n + 1))) = F.neg (castN F (n + 1))
    rw [hom_neg E F f hadd, hom_castN E F f hadd hone]

include hmul hone in
theorem hom_pw (a : S) : ∀ n, f (pw E a n) = pw F (f a) n
  | 0 => hone
  | n + 1 => by
    show f (E.mul (pw E a n) a) = F.mul (pw F (f a) n) (f a)
    rw [hmul, hom_pw a n]

include hadd in
theorem hom_sumK {A : Type} (g : A → S) : ∀ l : List A, f (sumK E g l) = sumK F (fun a => f (g a)) l
  | [] => hom_zero E F f hadd
  | a :: l => by
    show f (E.add (g a) (sumK E g l)) = F.add (f (g a)) (sumK F (fun a => f (g a)) l)
    rw [hadd, hom_sumK g l]

include hadd hmul hone in
/-- **f(φ_z(v)) = φ_(f z)(v)** for a ring map f. -/
theorem hom_phz (m : Nat) (z : S) (v : V Int (m + 1)) : f (CycEis.phz E m z v) = CycEis.phz F m (f z) v := by
  rw [PhzSum.phz_sum, PhzSum.phz_sum, hom_sumK E F f hadd]
  exact sumK_ext F _ _ (fun b => by
    show f (E.mul (castZ E (gt LibInt.intR m v b)) (pw E z b.val)) = F.mul (castZ F (gt LibInt.intR m v b)) (pw F (f z) b.val)
    rw [hmul, hom_castZ E F f hadd hone, hom_pw E F f hmul hone]) _

end Hom

variable {R : Type} (K : CRing R) (m : Nat) (c d : Zp m) (hcd : (ring m).mul c d = (ring m).one)

/-- τ_c on R[C_ℓ]/(N). -/
def tau (x : CycRing.C K m) : CycRing.C K m := CycRing.qmap K m (CycGal.gsig K m d x.val)

theorem tau_qmap (v : V R (m + 1)) : tau K m d (CycRing.qmap K m v) = CycRing.qmap K m (CycGal.gsig K m d v) :=
  CycRing.cext K m _ _ (CycRing.red_shift K m _ _ (K.neg (gt K m v (CycRing.top m))) (fun a => by
    rw [CycGal.gt_gsig]
    show gt K m (CycRing.red K m v) ((ring m).mul a d) = _
    rw [CycRing.gt_red, CycGal.gt_gsig]))

theorem tau_add (x y : CycRing.C K m) :
    tau K m d ((CycRing.cyc K m).add x y) = (CycRing.cyc K m).add (tau K m d x) (tau K m d y) := by
  show CycRing.qmap K m (CycGal.gsig K m d (gadd K m x.val y.val)) = _
  rw [CycGal.gsig_add, CycRing.qmap_add]
  rfl

include hcd in
theorem tau_mul (x y : CycRing.C K m) :
    tau K m d ((CycRing.cyc K m).mul x y) = (CycRing.cyc K m).mul (tau K m d x) (tau K m d y) := by
  show tau K m d (CycRing.qmap K m (gmul K m x.val y.val)) = _
  rw [tau_qmap, CycGal.gsig_mul K m c d hcd, CycRing.qmap_mul]
  rfl

include hcd in
theorem tau_one : tau K m d (CycRing.cyc K m).one = (CycRing.cyc K m).one := by
  show tau K m d (CycRing.qmap K m (gone K m)) = _
  rw [tau_qmap, CycGal.gsig_one K m c d hcd]
  rfl

include hcd in
/-- **τ_c(u) = u^c**. -/
theorem tau_u : tau K m d (CycUnit.u K m) = pw (CycRing.cyc K m) (CycUnit.u K m) c.val := by
  show tau K m d (CycRing.qmap K m (mono K m (ring m).one K.one)) = _
  rw [tau_qmap, CycGal.gsig_mono K m c d hcd, CycUnit.u_pow, CycUnit.nsm_mk]
  have e : (ring m).mul (ring m).one c = mk m c.val := by
    calc (ring m).mul (ring m).one c = c := by lib_ring
      _ = mk m c.val := Subtype.ext (md_small m c.val c.property).symm
  rw [e]

include hcd in
/-- **τ_c(φ_u(v)) = φ_(u^c)(v)**. -/
theorem tau_phz (v : V Int (m + 1)) :
    tau K m d (CycEis.phz (CycRing.cyc K m) m (CycUnit.u K m) v)
      = CycEis.phz (CycRing.cyc K m) m (pw (CycRing.cyc K m) (CycUnit.u K m) c.val) v := by
  rw [hom_phz (CycRing.cyc K m) (CycRing.cyc K m) (tau K m d) (tau_add K m d) (tau_mul K m c d hcd)
    (tau_one K m c d hcd), tau_u K m c d hcd]

end CycTau

#print axioms CycTau.hom_zero
#print axioms CycTau.hom_neg
#print axioms CycTau.hom_castN
#print axioms CycTau.hom_castZ
#print axioms CycTau.hom_pw
#print axioms CycTau.hom_sumK
#print axioms CycTau.hom_phz
#print axioms CycTau.tau_qmap
#print axioms CycTau.tau_add
#print axioms CycTau.tau_mul
#print axioms CycTau.tau_one
#print axioms CycTau.tau_u
#print axioms CycTau.tau_phz
