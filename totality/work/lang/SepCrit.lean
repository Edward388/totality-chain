/-
  lang/SepCrit — a separability criterion through a splitting (LGL P2d-0, T4, separability of the shifted norm).
  Let K be a field with a zero test, N = h ++ [1] monic of degree m ≥ 1, φ : K → B a ring map into a ring with
  1 ≠ 0, and γ_a (all a) roots of φ(N) whose Vandermonde determinant (a < m) is a unit and with φ(N)'(γ_a) a unit
  for a < m. Then N is separable:
      A N + u N' = 1   for some A, u ∈ K[x].                                                      (sep_crit)
  (φ(N_(K[x]/(N))(N')) det V = Π N'(γ_a) det V (lang/NormProd), so the norm of N' is not 0, hence invertible;
  N' divides its norm in K[x]/(N) (lang/NormQ), and the inverse lifts to a Bezout identity.)
    bez_alg, cg_one, sep_crit
  Lean 4 core plus lang/NormProd, lang/NormQ, lang/SepUnit, lang/ShiftProd, lang/NormSplit, lang/ResEuclid;
  proofs by hand (lib_ring), no axioms.
-/
import lang.NormProd
import lang.NormQ
import lang.SepUnit
import lang.ShiftProd
import lang.NormSplit
import lang.ResEuclid

namespace SepCrit

open DetChain DetN
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred red Gm red_cg)
open PolQuot (Cg)
open AdjRootZ (iota)
open MulMat (colsF normQ)
open NormDvd (pw)
open ResEuclid (FieldT)
open SplitUnit (Unit)
open HenselPoly (derivP)
open QuotEval (sigH sig_qred)
open NormProd (prodT norm_prod)

/-- the ring algebra of the lift. -/
theorem bez_alg {S : Type} (P : CRing S) (D u t s G : S) (e2 : P.mul (P.add D (P.mul s G)) u = P.add P.one (P.mul t G)) :
    P.add (P.mul (P.add (P.mul s u) (P.neg t)) G) (P.mul u D) = P.one := by
  have e : P.add (P.mul (P.add (P.mul s u) (P.neg t)) G) (P.mul u D)
      = P.add (P.mul (P.add D (P.mul s G)) u) (P.neg (P.mul t G)) := by lib_ring
  rw [e, e2]
  lib_ring

/-- equal remainders: x = 1 + t G. -/
theorem cg_one {S : Type} (P : CRing S) (G x y rx : S) (hx : Cg P G rx x) (hy : Cg P G rx y) :
    Exists fun t : S => x = P.add y (P.mul t G) := by
  cases hx with
  | intro s1 h1 => cases hy with
    | intro s2 h2 => exact ⟨P.add s2 (P.neg s1), by
        have e : x = P.add (P.add x (P.mul s1 G)) (P.neg (P.mul s1 G)) := by lib_ring
        rw [e, ← h1, h2]
        lib_ring⟩

/-- **the separability criterion.** -/
theorem sep_crit {S B : Type} (K : CRing S) (F : FieldT K) (h : List S) (m' : Nat) (hm : h.length = m' + 1)
    (L : CRing B) (φ : RHom K L) (h10 : L.one = L.zero → False) (γ : Nat → B)
    (hγ : ∀ a, ev L ((h ++ [K.one]).map φ.f) (γ a) = L.zero)
    (hV : Unit L (det L h.length (colsF (fun a j => pw L (γ a) j) h.length)))
    (hD : ∀ a, a < h.length → Unit L (ev L (derivP L ((h ++ [K.one]).map φ.f)) (γ a))) :
    Exists fun A : PolT K F.Z => Exists fun u : PolT K F.Z =>
      (polRing K F.Z).add ((polRing K F.Z).mul A (Gm K F.Z h))
        ((polRing K F.Z).mul u (mk K F.Z (derivP K (h ++ [K.one])))) = (polRing K F.Z).one := by
  -- the class of N' and its conjugates
  have hsig : ∀ a, (sigH K F.Z L φ h (γ a) (hγ a)).f (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one]))))
      = ev L (derivP L ((h ++ [K.one]).map φ.f)) (γ a) := fun a => by
    show QuotEval.sigma K F.Z L φ h (γ a) (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))) = _
    rw [sig_qred K F.Z L φ h (γ a) (hγ a)]
    show FactorRoot.EV K L φ F.Z (γ a) (mk K F.Z (derivP K (h ++ [K.one]))) = _
    rw [FactorRoot.EV_mk, SepUnit.derivP_map K L φ]
  have hnp := norm_prod K F.Z L φ h γ hγ (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one]))))
  have hN := NormSplit.cancel_unit L _ _ _ hV hnp
  have hU : Unit L (φ.f (normQ K F.Z h (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))))) := by
    rw [hN]
    exact ShiftProd.prodT_unit L h.length _ (fun a ha => by rw [hsig a]; exact hD a ha)
  -- the norm is not 0
  have hnz : F.Z.isZ (normQ K F.Z h (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one]))))) = false := by
    cases GoodT.bcase (F.Z.isZ (normQ K F.Z h (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))))) with
    | inr hf => exact hf
    | inl ht =>
      have e0 := F.Z.sound _ ht
      rw [e0, φ.zero] at hU
      cases hU with
      | intro w hw =>
        rw [zero_mul' L] at hw
        exact absurd hw.symm h10
  -- N' is a unit modulo N
  cases NormQ.norm_dvd_q K F.Z h m' hm (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))) with
  | intro W hW =>
    have hinv := F.inv_mul _ hnz
    have hu : (qRing K F.Z h).mul (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one]))))
        ((qRing K F.Z h).mul W ((iota K F.Z h).f (F.inv (normQ K F.Z h (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one]))))))))
        = (qRing K F.Z h).one := by
      rw [← (qRing K F.Z h).mul_assoc, ← hW, ← (iota K F.Z h).mul, K.mul_comm, hinv, (iota K F.Z h).one]
    have hr : red K F.Z h ((polRing K F.Z).mul (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))).1
          ((qRing K F.Z h).mul W ((iota K F.Z h).f
            (F.inv (normQ K F.Z h (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))))))).1)
        = red K F.Z h (polRing K F.Z).one := congrArg Subtype.val hu
    have hy : Cg (polRing K F.Z) (Gm K F.Z h)
        (red K F.Z h ((polRing K F.Z).mul (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))).1
          ((qRing K F.Z h).mul W ((iota K F.Z h).f
            (F.inv (normQ K F.Z h (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))))))).1))
        (polRing K F.Z).one := by
      rw [hr]
      exact red_cg K F.Z h (polRing K F.Z).one
    cases cg_one (polRing K F.Z) (Gm K F.Z h) _ _ _ (red_cg K F.Z h _) hy with
    | intro t ht =>
      cases red_cg K F.Z h (mk K F.Z (derivP K (h ++ [K.one]))) with
      | intro s hs =>
        have e2 : (polRing K F.Z).mul ((polRing K F.Z).add (mk K F.Z (derivP K (h ++ [K.one])))
              ((polRing K F.Z).mul s (Gm K F.Z h)))
            ((qRing K F.Z h).mul W ((iota K F.Z h).f
              (F.inv (normQ K F.Z h (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))))))).1
            = (polRing K F.Z).add (polRing K F.Z).one ((polRing K F.Z).mul t (Gm K F.Z h)) := by
          rw [← hs]
          exact ht
        exact ⟨(polRing K F.Z).add ((polRing K F.Z).mul s ((qRing K F.Z h).mul W ((iota K F.Z h).f
            (F.inv (normQ K F.Z h (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))))))).1)
            ((polRing K F.Z).neg t),
          ((qRing K F.Z h).mul W ((iota K F.Z h).f
            (F.inv (normQ K F.Z h (qred K F.Z h (mk K F.Z (derivP K (h ++ [K.one])))))))).1,
          bez_alg (polRing K F.Z) _ _ t s (Gm K F.Z h) e2⟩

end SepCrit

#print axioms SepCrit.bez_alg
#print axioms SepCrit.cg_one
#print axioms SepCrit.sep_crit
