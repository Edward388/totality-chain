/-
  lang/NormMap — Trager norms commute with maps of coordinate systems (LGL P2d-0, T4). Let C, C' be coordinate
  systems (lang/NormAbs) for A over S and A' over S', of the same rank, and φ_S : S → S', φ_A : A → A' ring maps
  with φ_A(θ) = θ' and coord'_i(φ_A a) = φ_S(coord_i a). Then
      N'(φ_A g) = φ_S(N(g)).                                                                  (norm_map)
  Used with evaluation x ↦ z̄ : Q[x] → L and K0[x] → L[y]/(G): a zero z̄ of R = N(f(x − cθ)) makes
  f(z̄ − c ȳ) a non-unit of L[y]/(G) (lang/NormUnit).
    pw_map, map_colsF, norm_map
  Lean 4 core plus lang/NormAbs; proofs by hand, no axioms.
-/
import lang.NormAbs

namespace NormMap

open DetChain DetN
open Found.Mot55 (RHom mapCol mapC det_map)
open NormAbs (CoordSys normA pwA Tcol)
open MulMat (colsF)
open NormScalar (peq_cols2)

theorem pw_map {T U : Type} (L : CRing T) (M : CRing U) (φ : RHom L M) (x : T) :
    ∀ j : Nat, φ.f (NormDvd.pw L x j) = NormDvd.pw M (φ.f x) j
  | 0 => φ.one
  | j + 1 => by
    show φ.f (L.mul (NormDvd.pw L x j) x) = M.mul (NormDvd.pw M (φ.f x) j) (φ.f x)
    rw [φ.mul, pw_map L M φ x j]

theorem map_colsF {T U : Type} (L : CRing T) (M : CRing U) (φ : RHom L M) :
    ∀ (t : Nat) (F : Nat → Nat → T), mapC L M φ (colsF F t) = colsF (fun i => mapCol L M φ (F i)) t
  | 0, _ => rfl
  | t + 1, F => congrArg (List.cons (mapCol L M φ (F 0))) (map_colsF L M φ t (fun i => F (i + 1)))

variable {S A S' A' : Type} {KS : CRing S} {KA : CRing A} {KS' : CRing S'} {KA' : CRing A'}

/-- **N'(φ_A g) = φ_S(N(g)).** -/
theorem norm_map (C : CoordSys KS KA) (C' : CoordSys KS' KA') (φS : RHom KS KS') (φA : RHom KA KA')
    (hθ : φA.f C.θ = C'.θ) (hm : C'.m = C.m) (hc : ∀ i a, C'.coord i (φA.f a) = φS.f (C.coord i a)) (g : A) :
    normA C' (φA.f g) = φS.f (normA C g) := by
  show det KS' C'.m (colsF (Tcol C' (φA.f g)) C'.m) = φS.f (det KS C.m (colsF (Tcol C g) C.m))
  rw [hm, det_map KS KS' φS C.m, map_colsF KS KS' φS C.m]
  exact det_congr KS' C.m _ _ (peq_cols2 C.m C.m _ _ (fun i j _ _ => by
    show C'.coord i (KA'.mul (φA.f g) (NormDvd.pw KA' C'.θ j)) = φS.f (C.coord i (KA.mul g (NormDvd.pw KA C.θ j)))
    rw [← hθ, ← pw_map KA KA' φA C.θ j, ← φA.mul, hc]))

end NormMap

#print axioms NormMap.pw_map
#print axioms NormMap.map_colsF
#print axioms NormMap.norm_map
