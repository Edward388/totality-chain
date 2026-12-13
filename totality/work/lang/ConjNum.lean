/-
  lang/ConjNum — every root of a monic integer polynomial in the number field ℚ[θ] = ℚ[x]/(h) has a numerator
  relation in ℤ[x] (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-9a). If a ∈ ℚ[θ] is a root of the monic polynomial
  rv(C0 :: Cs) ++ [1] with integer coefficients, then for some k and P̃, s ∈ ℤ[x]
      hq(P̃; k + 1) = s · (h ++ [1])     with coefficients C0 :: Cs                               (conj_rel)
  the input hrel of lang/LayerConj: a numerator P with ψ(P) = (k + 1) a (lang/NumExist.num_exists), the relation
  Q(P; k + 1) = 0 in ℤ[θ] through the injective map ℤ[θ] → ℚ[θ] (lang/NumRel.num_rel_q, ℤ → ℚ injective:
  cast_inj), lifted to ℤ[x] (lang/QuotRel.rel_lift).
    cast_inj, map_qred, conj_rel
  Lean 4 core plus lang/NumExist, lang/NumRel, lang/QuotRel, lang/GaussDesc, lang/RootSeqLayer; proofs by hand, no axioms.
-/
import lang.NumExist
import lang.NumRel
import lang.QuotRel
import lang.GaussDesc
import lang.RootSeqLayer

namespace ConjNum

open DetChain LibRing HomVal
open LibInt (intR)
open LibRat (Q ratR)
open LibPoly (ev)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open QuotMap (quotMapH)
open KronDivZ (castH)
open RatFieldT (ratFT)
open LocDich (intZT)
open HqEv (rv)

/-- **ℤ → ℚ is injective.** -/
theorem cast_inj (x y : Int) (h : castH.f x = castH.f y) : x = y :=
  GaussDesc.cast_inj_list [x] [y] (fun i => match i with
    | 0 => h
    | _ + 1 => rfl) 0

theorem map_qred (h : List Int) : ∀ Cs : List Int,
    (Cs.map (fun c => mk intR intZT [c])).map (qred intR intZT h) = Cs.map (iota intR intZT h).f
  | [] => rfl
  | c :: Cs => congrArg (List.cons ((iota intR intZT h).f c)) (map_qred h Cs)

/-- **the numerator relation of a root in the number field.** -/
theorem conj_rel (h : List Int) (C0 : Int) (Cs : List Int) (a : QT ratR ratFT.Z (h.map castH.f))
    (ha : ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) a = (qRing ratR ratFT.Z (h.map castH.f)).zero) :
    Exists fun k : Nat => Exists fun P : PolT intR intZT => Exists fun s : PolT intR intZT =>
      hq (polRing intR intZT) P (mk intR intZT [Int.ofNat (k + 1)]) 0 ((C0 :: Cs).map (fun c => mk intR intZT [c]))
        (polRing intR intZT).one = (polRing intR intZT).mul s (Gm intR intZT h) := by
  obtain ⟨k, P, hP⟩ := NumExist.num_exists h a
  have e := NumRel.num_rel_q intR intZT ratR ratFT.Z castH h cast_inj P ((iota intR intZT h).f (Int.ofNat (k + 1))) a
    ((C0 :: Cs).map (iota intR intZT h).f) hP ha
  have e' : hq (qRing intR intZT h) (qred intR intZT h P.1) (qred intR intZT h (mk intR intZT [Int.ofNat (k + 1)])) 0
      (((C0 :: Cs).map (fun c => mk intR intZT [c])).map (qred intR intZT h)) (qRing intR intZT h).one
      = (qRing intR intZT h).zero := by
    rw [map_qred, RootSeqLayer.qred_val]
    exact e
  obtain ⟨s, hs⟩ := QuotRel.rel_lift intR intZT h P.1 (mk intR intZT [Int.ofNat (k + 1)])
    ((C0 :: Cs).map (fun c => mk intR intZT [c])) e'
  exact ⟨k, P.1, s, hs⟩

end ConjNum

#print axioms ConjNum.cast_inj
#print axioms ConjNum.map_qred
#print axioms ConjNum.conj_rel
