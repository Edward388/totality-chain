/-
  lang/NormProdA — the Trager norm as a product of conjugates for any coordinate system (LGL P2d-0, T4). Let C be
  a coordinate system of rank m for A over S (lang/NormAbs), φ : S → L a ring map and σ_k : A → L ring maps with
  σ_k ∘ ι = φ; put b_k = σ_k(θ) and V = (b_k^j). Then for every g ∈ A
      φ(N g) · det V = Π_(k<m) σ_k(g) · det V                                                 (norm_prodA)
  (as lang/NormProd, with C.expand in place of the quotient's expansion). This applies to K0[x] over K[x]
  (lang/PolCoord) with σ_k acting on coefficients.
    sig_ssumA, col_conjA, norm_prodA
  Lean 4 core plus lang/NormProd; proofs by hand (lib_ring), no axioms.
-/
import lang.NormProd

namespace NormProdA

open DetChain DetN
open Found.Mot55 (RHom mapCol mapC det_map)
open MulMat (colsF len_colsF)
open NormScalar (peq_cols2)
open NormDvd (pw)
open NormAbs (CoordSys Ssum Tcol TM normA pwA)
open VandN (sumT sumT_congr sumT_mul comb_sum)
open NormProd (prodT scale_all)

variable {S A B : Type} {KS : CRing S} {KA : CRing A} (C : CoordSys KS KA) (L : CRing B) (φ : RHom KS L)

/-- σ(Σ ι(f_s) θ^s) = Σ σ(θ)^s φ(f_s). -/
theorem sig_ssumA (σ : RHom KA L) (hσ : ∀ s, σ.f (C.ι.f s) = φ.f s) : ∀ (t : Nat) (f : Nat → S),
    σ.f (Ssum KA C.ι.f C.θ t f) = sumT L t (fun l => L.mul (pw L (σ.f C.θ) l) (φ.f (f l)))
  | 0, _ => σ.zero
  | t + 1, f => by
    show σ.f (KA.add (C.ι.f (f 0)) (KA.mul C.θ (Ssum KA C.ι.f C.θ t (shc f))))
      = L.add (L.mul L.one (φ.f (f 0))) (sumT L t (fun l => L.mul (pw L (σ.f C.θ) (l + 1)) (φ.f (f (l + 1)))))
    rw [σ.add, σ.mul, hσ, sig_ssumA σ hσ t (shc f)]
    have e : sumT L t (fun l => L.mul (pw L (σ.f C.θ) (l + 1)) (φ.f (f (l + 1))))
        = L.mul (σ.f C.θ) (sumT L t (fun l => L.mul (pw L (σ.f C.θ) l) (φ.f (shc f l)))) := by
      rw [← sumT_mul]
      exact sumT_congr L t _ _ (fun l => by
        show L.mul (L.mul (pw L (σ.f C.θ) l) (σ.f C.θ)) (φ.f (f (l + 1)))
          = L.mul (σ.f C.θ) (L.mul (pw L (σ.f C.θ) l) (φ.f (f (l + 1))))
        lib_ring)
    rw [e]
    lib_ring

/-- **column k of φ(T_g) V is σ(g) V_k.** -/
theorem col_conjA (σ : RHom KA L) (hσ : ∀ s, σ.f (C.ι.f s) = φ.f s) (g : A) (j : Nat) :
    DetMulN.mulC L (mapC KS L φ (TM C g)) (fun i => pw L (σ.f C.θ) i) j = L.mul (σ.f g) (pw L (σ.f C.θ) j) := by
  have e1 : σ.f (KA.mul g (pwA C j)) = L.mul (σ.f g) (pw L (σ.f C.θ) j) := by
    rw [σ.mul]
    exact congrArg (L.mul _) (NormMap.pw_map KA L σ C.θ j)
  have e2 := congrArg σ.f (C.expand (KA.mul g (pwA C j)))
  rw [sig_ssumA C L φ σ hσ] at e2
  show comb L (zipL (DetMulN.vals (mapC KS L φ (colsF (Tcol C g) C.m)).length (fun i => pw L (σ.f C.θ) i))
    (mapC KS L φ (colsF (Tcol C g) C.m))) j = _
  rw [NormMap.map_colsF KS L φ C.m, len_colsF, comb_sum]
  exact e2.trans e1

/-- **φ(N g) · det V = Π_k σ_k(g) · det V.** -/
theorem norm_prodA (σ : Nat → RHom KA L) (hσ : ∀ k s, (σ k).f (C.ι.f s) = φ.f s) (g : A) :
    L.mul (φ.f (normA C g)) (det L C.m (colsF (fun k j => pw L ((σ k).f C.θ) j) C.m))
      = L.mul (prodT L C.m (fun k => (σ k).f g)) (det L C.m (colsF (fun k j => pw L ((σ k).f C.θ) j) C.m)) := by
  have hm := DetMulN.det_mul L C.m (mapC KS L φ (TM C g)) (colsF (fun k j => pw L ((σ k).f C.θ) j) C.m)
    ((len_map' _ _).trans (len_colsF _ _)) (len_colsF _ _)
  rw [VandN.map_colsG, det_congr L C.m _ _ (peq_cols2 C.m C.m
    (fun k => DetMulN.mulC L (mapC KS L φ (TM C g)) (fun j => pw L ((σ k).f C.θ) j))
    (fun k j => L.mul ((σ k).f g) (pw L ((σ k).f C.θ) j))
    (fun k j _ _ => col_conjA C L φ (σ k) (hσ k) g j)), ← det_map KS L φ C.m] at hm
  have hs : det L C.m (colsF (fun k j => L.mul ((σ k).f g) (pw L ((σ k).f C.θ) j)) C.m)
      = L.mul (prodT L C.m (fun k => (σ k).f g)) (det L C.m (colsF (fun k j => pw L ((σ k).f C.θ) j) C.m)) :=
    scale_all L C.m C.m [] (fun k => (σ k).f g) (fun k j => pw L ((σ k).f C.θ) j) (Nat.zero_add _)
  rw [hs] at hm
  exact hm.symm

end NormProdA

#print axioms NormProdA.sig_ssumA
#print axioms NormProdA.col_conjA
#print axioms NormProdA.norm_prodA
