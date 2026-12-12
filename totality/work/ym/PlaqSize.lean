/-
  ym/PlaqSize — T27, cycle 65: box plaquettes lie on at most 4 links (the hypothesis w = 4 of area_RT is automatic).
    nz_le_dot     |supp x| ≤ ⟨x, 1⟩ for x a dense vector against the all-ones cochain of the same length
    nz_indV       |supp (indV k L S)| ≤ |S|
    allQ_box      every list of valid box plaquettes satisfies allQ P 4
    area_RT4      area_RT with w = 4: ⟨W_{R×T}⟩ ≤ 2^(D|supp W|+2) (2^(4D) t)^(RT)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaRT

namespace PlaqSize

open YMChain LinkIntegral GKS StrongZ2 S2cComp S2cSplit LatEnc LatList PlaqCert CertIdx LoopDot PlaqDot SparseDot
  AnimalDeg AnimalSupp AnimalArea AreaExp AreaRT

theorem nz_le_dot : ∀ (L k : Nat) (x : List Nat), x.length = L → nz x ≤ dot x (fvV k L (fun _ => true))
  | 0, _, [], _ => Nat.le_refl 0
  | L + 1, k, a :: x, h => by
    show (if a = 0 then 0 else 1) + nz x ≤ a * 1 + dot x (fvV (k + 1) L (fun _ => true))
    apply Nat.add_le_add _ (nz_le_dot L (k + 1) x (Nat.succ.inj h))
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      rw [FiniteRecChain.ite_neg' _ _ (fun e => Nat.noConfusion e), Nat.mul_one]
      exact Nat.succ_le_succ (Nat.zero_le a)

theorem cntP_le : ∀ (q : Nat → Bool) (S : List Nat), cntP q S ≤ S.length
  | _, [] => Nat.le_refl 0
  | q, s :: S => by
    show (if q s = true then 1 else 0) + cntP q S ≤ S.length + 1
    rw [Nat.add_comm]
    apply Nat.add_le_add (cntP_le q S)
    cases q s
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1

theorem nz_indV (k L : Nat) (S : List Nat) : nz (indV k L S) ≤ S.length := by
  have h := nz_le_dot L k (indV k L S) (len_indV L k S)
  rw [dot_sparse] at h
  exact Nat.le_trans h (cntP_le _ S)

theorem allQ_box (n d k : Nat) : ∀ P : List (List Nat), (∀ q, memL q P → isPlaq n d k q) → allQ P 4
  | [], _ => trivial
  | q :: P, h => by
    obtain ⟨v, μ, ν, _, e⟩ := h q (Or.inl rfl)
    refine ⟨?_, allQ_box n d k P (fun q' hq' => h q' (Or.inr hq'))⟩
    rw [e]
    exact nz_indV 0 (Lt n d k) _

section Main
variable {R' : Type} (K : DetChain.CRing R') (O : ORing K)

/-- **area_RT with the plaquette size bound discharged (w = 4).** -/
theorem area_RT4 (h1 : O.le K.zero K.one) (t : R') (ht : O.le K.zero t) (n d k R T : Nat) (r : List Nat)
    (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r) (hd : 2 ≤ d)
    (P : List (List Nat)) (hP : ∀ q, memL q P → isPlaq n d k q) (D : Nat) (hD : allLe (degV P) D)
    (hs : O.le (K.add (K.mul (nsm K (2 ^ (D * 4)) K.one) t) (K.mul (nsm K (2 ^ (D * 4)) K.one) t)) K.one) :
    O.le (N K t (Lt n d k) (Wv n d k R T r) P)
      (K.mul (K.mul (nsm K (2 ^ (D * nz (Wv n d k R T r) + 1)) K.one)
        (K.add (pwR K (K.mul (nsm K (2 ^ (D * 4)) K.one) t) (R * T)) (pwR K (K.mul (nsm K (2 ^ (D * 4)) K.one) t) (R * T))))
        (N K t (Lt n d k) (StrongZ2.zl (Lt n d k)) P)) :=
  area_RT K O h1 t ht n d k R T r hR hT hr hrv hd P hP D 4 hD (allQ_box n d k P hP) hs

end Main

end PlaqSize

#print axioms PlaqSize.nz_le_dot
#print axioms PlaqSize.cntP_le
#print axioms PlaqSize.nz_indV
#print axioms PlaqSize.allQ_box
#print axioms PlaqSize.area_RT4
