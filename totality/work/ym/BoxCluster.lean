/-
  ym/BoxCluster — T27, cycle 92: **exponential clustering on the full hypercubic box** (ℤ₂, strong coupling).
  Box n^(k+2), d ≥ 2 directions, all box plaquettes PB, D = 2(d−1), s = 2^(4D)·t with 2s ≤ 1, 0 ≤ t ≤ 1; for box plaquettes
  p = (v, μ, ν), q = (v', μ', ν') with v₀ + 1 + m ≤ v'₀:
      G_{p+q} Z ≤ G_p G_q + Z² · 2^(D|supp p|+1) · 2 s^m,
  i.e. 0 ≤ ⟨U_pU_q⟩ − ⟨U_p⟩⟨U_q⟩ ≤ 2^(D|supp p|+2) (2^(8(d−1)) t)^m — exponential decay in the separation, uniformly in n.
    c0_plL        the links of a plaquette have first coordinate v₀ or v₀ + 1
    lip_box       box plaquettes are Lipschitz for the height hgt
    box_cluster   the bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.BoxHeight

namespace BoxCluster

open YMChain LinkIntegral GKS StrongZ2 LatEnc LatList PlaqCert CertIdx LoopDot PlaqDot AreaRT BoxPlaq BoxDeg PlaqSize DegIdx
  HeightCert BoxHeight Cluster CorrBound AnimalDeg AnimalSupp AnimalArea AreaExp S2cFinal AnimalSum

theorem c0_shift (v : List Nat) (hv : v ≠ []) : ∀ m, c0 v ≤ c0 (shiftC v m) ∧ c0 (shiftC v m) ≤ c0 v + 1
  | 0 => by rw [c0_s0 v hv]; exact ⟨Nat.le_succ _, Nat.le_refl _⟩
  | m + 1 => by rw [c0_s1 m v]; exact ⟨Nat.le_refl _, Nat.le_succ _⟩

theorem c0_plL (v : List Nat) (hv : v ≠ []) (μ ν : Nat) (ℓ : List Nat × Nat) (h : memL ℓ (plL v μ ν)) :
    c0 v ≤ c0 ℓ.1 ∧ c0 ℓ.1 ≤ c0 v + 1 := by
  rcases h with e | e | e | e | e
  · rw [e]; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  · rw [e]; exact c0_shift v hv ν
  · rw [e]; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  · rw [e]; exact c0_shift v hv μ
  · exact absurd e id

theorem hgt_plaq (n d k : Nat) (v : List Nat) (μ ν : Nat) (hP : validP n d k v μ ν) (i : Nat)
    (hi : gt (plV n d k v μ ν) i ≠ 0) : c0 v ≤ hgt n d k i ∧ hgt n d k i ≤ c0 v + 1 := by
  obtain ⟨ℓ, hℓ, e⟩ := witness n d k v μ ν i hi
  have hv : v ≠ [] := fun c => by rw [c] at hP; exact nomatch hP.1
  rw [← e, hgt_enc n d k ℓ (plL_valid n d k v μ ν hP ℓ hℓ)]
  exact c0_plL v hv μ ν ℓ hℓ

theorem lip_box (n d k : Nat) : ∀ P : List (List Nat), (∀ q, memL q P → isPlaq n d k q) → lipAll (hgt n d k) P
  | [], _ => trivial
  | q :: P, h => by
    refine ⟨?_, lip_box n d k P (fun q' hq' => h q' (Or.inr hq'))⟩
    obtain ⟨v, μ, ν, hv, e⟩ := h q (Or.inl rfl)
    intro i j hi hj
    rw [e] at hi hj
    have a := hgt_plaq n d k v μ ν hv i hi
    have b := hgt_plaq n d k v μ ν hv j hj
    exact Nat.le_trans b.2 (Nat.succ_le_succ a.1)

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Exponential clustering on the full box.** -/
theorem box_cluster (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (n d k D m : Nat) (hd : 1 ≤ d) (hD : D + 2 = d + d)
    (v : List Nat) (μ ν : Nat) (hp : validP n d k v μ ν) (v' : List Nat) (μ' ν' : Nat) (hq : validP n d k v' μ' ν')
    (hsep : c0 v + 1 + m ≤ c0 v')
    (hs : O.le (K.add (K.mul (nsm K (2 ^ (D * 4)) K.one) t) (K.mul (nsm K (2 ^ (D * 4)) K.one) t)) K.one) :
    O.le (K.mul (G K t (zadd (plV n d k v μ ν) (plV n d k v' μ' ν')) (PB n d k)) (G K t (zl (Lt n d k)) (PB n d k)))
      (K.add (K.mul (G K t (plV n d k v μ ν) (PB n d k)) (G K t (plV n d k v' μ' ν') (PB n d k)))
        (K.mul (K.mul (G K t (zl (Lt n d k)) (PB n d k)) (G K t (zl (Lt n d k)) (PB n d k)))
          (K.mul (nsm K (2 ^ (D * nz (plV n d k v μ ν) + 1)) K.one)
            (K.add (pwR K (K.mul (nsm K (2 ^ (D * 4)) K.one) t) m) (pwR K (K.mul (nsm K (2 ^ (D * 4)) K.one) t) m))))) := by
  have hPl : ∀ r, memL r (PB n d k) → r.length = Lt n d k := fun r hr => by
    obtain ⟨_, _, _, _, e⟩ := PB_plaq n d k r hr
    rw [e]; exact len_indV _ _ _
  refine cluster K O h1 h10 t ht0 ht1 (Lt n d k) _ _ (len_indV _ _ _) (PB n d k) hPl D 4 m
    (box_degV n d k D hd hD) (allQ_box n d k _ (PB_plaq n d k)) hs ?_
  exact height_dist (hgt n d k) (PB n d k) _ _ (c0 v + 1) m (lip_box n d k _ (PB_plaq n d k))
    (fun i hi => (hgt_plaq n d k v μ ν hp i hi).2)
    (fun i hi => Nat.le_trans hsep (hgt_plaq n d k v' μ' ν' hq i hi).1)

end Main

end BoxCluster

#print axioms BoxCluster.c0_shift
#print axioms BoxCluster.c0_plL
#print axioms BoxCluster.hgt_plaq
#print axioms BoxCluster.lip_box
#print axioms BoxCluster.box_cluster
