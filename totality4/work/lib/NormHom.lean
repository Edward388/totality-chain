/-
  lib/NormHom.lean — T46 shared library (G1623): ring homomorphisms commute with determinants and with the norm of R[x]/(G).
  For φ : R → S a ring map and G = x^(N+1) + g, the coefficientwise map R[x]/(G) → S[x]/(G^φ) is a ring map and
  φ(N(A)) = N(φ(A)).

    hom_sum / hom_sg / det_hom     φ(Σ) = Σφ, φ(sg j) = sg j, φ(det A) = det (φ A)
    mapQ φ A                       coefficientwise image
    map_hom                        mapQ is a ring homomorphism (universal property, t ↦ t)
    map_t                          mapQ t = t
    MA_map, norm_hom               M_{φA} = φ(M_A), N(φA) = φ(N(A))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QNorm
import lib.FrobCyc
import lib.ASFrob

namespace LibNormHom
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibQMono LibQuotEval LibSum LibSemi
  LibMat LibDet LibHeckeHom LibFrobCyc LibPhiProj LibQNorm

variable {R S : Type} (K : CRing R) (L : CRing S) (φ : R → S) (h : IsHom K L φ)

include h in
theorem hom_sum {A : Type} (f : A → R) : ∀ l : List A, φ (sum (toSemi K) f l) = sum (toSemi L) (fun a => φ (f a)) l
  | [] => h.1
  | a :: l => by
    show φ (K.add (f a) (sum (toSemi K) f l)) = L.add (φ (f a)) (sum (toSemi L) (fun a => φ (f a)) l)
    rw [h.2.2.1, hom_sum f l]

include h in
theorem hom_sg (j : Nat) : φ (LibDet.sg K j) = LibDet.sg L j := by
  unfold LibDet.sg; rw [hom_pw K L φ h, hom_neg K L φ h, h.2.1]

include h in
/-- **φ(det A) = det(φ A).** -/
theorem det_hom : ∀ (n : Nat) (A : Nat → Nat → R), φ (det K n A) = det L n (fun i j => φ (A i j))
  | 0, _ => h.2.1
  | n + 1, A => by
    show φ (sum (toSemi K) (fun j => K.mul (K.mul (LibDet.sg K j) (A 0 j)) (det K n (minor A j))) (rng (n + 1)))
      = sum (toSemi L) (fun j => L.mul (L.mul (LibDet.sg L j) (φ (A 0 j))) (det L n (minor (fun i j => φ (A i j)) j))) (rng (n + 1))
    rw [hom_sum K L φ h]
    apply sum_ext (toSemi L); intro j
    show φ (K.mul (K.mul (LibDet.sg K j) (A 0 j)) (det K n (minor A j))) = _
    rw [h.2.2.2, h.2.2.2, hom_sg K L φ h, det_hom n (minor A j)]
    rfl

variable (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))

include h hg in
theorem supp_map : Supp L (fun i => φ (g i)) (N + 1) := fun i hi => by
  show φ (g i) = L.zero; rw [hg i hi]; exact h.1

theorem evS_congr2 {R1 R2 T : Type} (M : CRing T) (φ1 : R1 → T) (φ2 : R2 → T) (z : T) (f1 : Nat → R1) (f2 : Nat → R2) :
    ∀ k, (∀ i, i < k → φ1 (f1 i) = φ2 (f2 i)) → evS M φ1 z f1 k = evS M φ2 z f2 k
  | 0, _ => rfl
  | k + 1, hh => by
    show M.add (evS M φ1 z f1 k) (M.mul (φ1 (f1 k)) (pw M z k)) = M.add (evS M φ2 z f2 k) (M.mul (φ2 (f2 k)) (pw M z k))
    rw [evS_congr2 M φ1 φ2 z f1 f2 k (fun i hi => hh i (Nat.lt_succ_of_lt hi)), hh k (Nat.lt_succ_self k)]

/-- coefficientwise image -/
def mapQ (A : TP R N) : TP S N := build N (fun i => φ (coeff K N A i))

include h in
theorem coeff_map (A : TP R N) (i : Nat) : coeff L N (mapQ K φ N A) i = φ (coeff K N A i) :=
  coeff_build_s L N (fun i hi => by show φ (coeff K N A i) = L.zero; rw [supp_coeff K N A i hi]; exact h.1) i

theorem c0_hom (g' : Nat → S) (hg' : Supp L g' (N + 1)) : IsHom L (qR L N g' hg') (fun a => mono L N 0 a) :=
  ⟨LibASFrob.mono0_zeroQ L N g' hg', rfl, fun x y => (mono0_add L N g' hg' x y).symm,
   fun x y => (mono0_mul L N g' hg' x y).symm⟩

include h in
theorem map_eq_evq (hN : 1 ≤ N) (A : TP R N) :
    evq K (qR L N (fun i => φ (g i)) (supp_map K L φ h N g hg)) (fun a => mono L N 0 (φ a)) (tt L N) N A = mapQ K φ N A := by
  show evS (qR L N _ (supp_map K L φ h N g hg)) (fun a => mono L N 0 (φ a)) (tt L N) (coeff K N A) (N + 1) = _
  refine (evS_congr2 (qR L N _ (supp_map K L φ h N g hg)) (fun a => mono L N 0 (φ a)) (c0 L N) (tt L N) (coeff K N A)
    (fun i => φ (coeff K N A i)) (N + 1) (fun _ _ => rfl)).trans ?_
  rw [evS_mono L N _ (supp_map K L φ h N g hg) hN _ (N + 1) (Nat.le_refl _)]
  exact build_ext N _ _ (fun i hi => trunc_lt L _ (N + 1) i (Nat.lt_succ_of_le hi))

include h in
/-- **The coefficientwise map is a ring homomorphism.** -/
theorem map_hom (hN : 1 ≤ N) : IsHom (qR K N g hg) (qR L N (fun i => φ (g i)) (supp_map K L φ h N g hg)) (mapQ K φ N) := by
  have hφ' := hom_comp K L (qR L N _ (supp_map K L φ h N g hg)) φ _ h (c0_hom L N _ (supp_map K L φ h N g hg))
  have hz : (qR L N _ (supp_map K L φ h N g hg)).add
      (evS (qR L N _ (supp_map K L φ h N g hg)) (fun a => mono L N 0 (φ a)) (tt L N) g (N + 1))
      (pw (qR L N _ (supp_map K L φ h N g hg)) (tt L N) (N + 1)) = (qR L N _ (supp_map K L φ h N g hg)).zero := by
    rw [evS_congr2 (qR L N _ (supp_map K L φ h N g hg)) (fun a => mono L N 0 (φ a)) (c0 L N) (tt L N) g
      (fun i => φ (g i)) (N + 1) (fun _ _ => rfl)]
    exact root_t L N _ (supp_map K L φ h N g hg) hN
  have he := evq_hom K _ _ hφ' (tt L N) N g hg hz
  have eq := map_eq_evq K L φ h N g hg hN
  refine ⟨?_, ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [← eq]; exact he.1
  · rw [← eq]; exact he.2.1
  · rw [← eq, ← eq, ← eq]; exact he.2.2.1 x y
  · rw [← eq, ← eq, ← eq]; exact he.2.2.2 x y

include h in
theorem map_t (hN : 1 ≤ N) : mapQ K φ N (tt K N) = tt L N :=
  build_ext N _ _ (fun i _ => by
    show φ (coeff K N (mono K N 1 K.one) i) = shN L 1 (dl L L.one) i
    rw [coeff_mono K K.one hN]
    match i with
    | 0 => exact h.1
    | 1 => exact h.2.1
    | _ + 2 => exact h.1)

include h in
theorem MA_map (hN : 1 ≤ N) (A : TP R N) (i k : Nat) :
    MA L N (fun i => φ (g i)) (supp_map K L φ h N g hg) (mapQ K φ N A) i k = φ (MA K N g hg A i k) := by
  show coeff L N ((qR L N _ _).mul (mapQ K φ N A) (pw (qR L N _ _) (tt L N) k)) i = φ (coeff K N ((qR K N g hg).mul A (pw (qR K N g hg) (tt K N) k)) i)
  have hm := map_hom K L φ h N g hg hN
  rw [← map_t K L φ h N hN, ← hom_pw (qR K N g hg) _ _ hm, ← hm.2.2.2, coeff_map K L φ h]

include h in
/-- **φ(N(A)) = N(φ(A)).** -/
theorem norm_hom (hN : 1 ≤ N) (A : TP R N) :
    φ (normQ K N g hg A) = normQ L N (fun i => φ (g i)) (supp_map K L φ h N g hg) (mapQ K φ N A) := by
  unfold normQ
  rw [det_hom K L φ h]
  exact det_ext L (N + 1) _ _ (fun i j _ _ => (MA_map K L φ h N g hg hN A i j).symm)

end LibNormHom

#print axioms LibNormHom.det_hom
#print axioms LibNormHom.map_hom
#print axioms LibNormHom.map_t
#print axioms LibNormHom.norm_hom

#print axioms LibNormHom.hom_sum
#print axioms LibNormHom.hom_sg
#print axioms LibNormHom.supp_map
#print axioms LibNormHom.evS_congr2
#print axioms LibNormHom.coeff_map
#print axioms LibNormHom.c0_hom
#print axioms LibNormHom.map_eq_evq
#print axioms LibNormHom.MA_map
