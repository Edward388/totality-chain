/-
  ym/HaarPolyC — T45C-g1 step 3: ym/HaarPoly over the certified Haar structure HaarSOS.HaarC (positivity only on
  certified functions; the cluster identity uses no positivity, so the proofs are those of ym/HaarPoly verbatim).
  The exact cluster identity over an abstract Haar integral. Same statement as Poly.cluster_id with the normalised integral I in place of the
  finite sums (no |G|^L factor). Admissibility of the plaquette fluctuations and of χ is assumed.
    adm_prodW, adm_ite, I_sumK      products / masked terms are admissible; I commutes with finite mask sums
    ZW_exp_H, Z0_exp_H              polymer expansions
    pair_fact_H                     I(χ Π_{A∪D} f) = I(χ Π_A f) · I(Π_D f) for D detached (H.indep)
    cluster_id_H                    Z_W(M) = Σ_{A conn ⊆ M} c₀^{|(M∩X(A))∖A|} aW(A) Z₀(M ∖ X(A))

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.HaarFin
import ym.HaarSOS

namespace HaarPolyC

open YMChain LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Ratio Expand Approx Poly Signed
  HaarSOS

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarC K O G L)

theorem adm_prodW (f : Nat → List G → R) (hfa : ∀ i, H.adm (f i)) : ∀ (k : Nat) (A : List Bool), H.adm (prodW K f k A)
  | _, [] => H.adm_const K.one
  | k, true :: A => H.adm_mul (f k) (prodW K f (k + 1) A) (hfa k) (adm_prodW f hfa (k + 1) A)
  | k, false :: A => by
    have := H.adm_mul (fun _ => K.one) (prodW K f (k + 1) A) (H.adm_const K.one) (adm_prodW f hfa (k + 1) A)
    exact this

theorem I_sumK {β : Type} (g : β → List G → R) (hg : ∀ b, H.adm (g b)) : ∀ l : List β,
    H.adm (fun x => sumK K (fun b => g b x) l) ∧ H.I (fun x => sumK K (fun b => g b x) l) = sumK K (fun b => H.I (g b)) l
  | [] => ⟨H.adm_const K.zero, I_zero K O H⟩
  | b :: l => by
    have ih := I_sumK g hg l
    refine ⟨H.adm_add _ _ (hg b) ih.1, ?_⟩
    show H.I (fun x => K.add (g b x) (sumK K (fun b => g b x) l)) = K.add (H.I (g b)) (sumK K (fun b => H.I (g b)) l)
    rw [H.I_add _ _ (hg b) ih.1, ih.2]

section
variable (f : Nat → List G → R) (χ : List G → R) (c0 : R)

def aWH (A : List Bool) : R := H.I (fun x => K.mul (χ x) (prodW K f 0 A x))
def a0H (D : List Bool) : R := H.I (prodW K f 0 D)
def ZWH (M : List Bool) : R := H.I (fun x => K.mul (χ x) (prodW K (fun i x => K.add c0 (f i x)) 0 M x))
def Z0H (M : List Bool) : R := H.I (prodW K (fun i x => K.add c0 (f i x)) 0 M)

theorem ite_app {α β : Type} {c : Prop} [Decidable c] (F Z : α → β) (x : α) :
    (if c then F else Z) x = (if c then F x else Z x) := by
  by_cases h : c
  · rw [ip h, ip h]
  · rw [ineg h, ineg h]

theorem adm_ite {c : Prop} [Decidable c] (F : List G → R) (hF : H.adm F) :
    H.adm (if c then F else (fun _ => K.zero)) := by
  by_cases h : c
  · rw [ip h]; exact hF
  · rw [ineg h]; exact H.adm_const K.zero

theorem I_ite {c : Prop} [Decidable c] (F : List G → R) :
    H.I (if c then F else (fun _ => K.zero)) = (if c then H.I F else K.zero) := by
  by_cases h : c
  · rw [ip h, ip h]
  · rw [ineg h, ineg h]; exact I_zero K O H

theorem gen_exp (Ψ : List G → R) (hΨ : H.adm Ψ) (w : Nat → List G → R) (hfa : ∀ i, H.adm (f i))
    (hw : ∀ x, w 0 x = w 0 x) (M : List Bool) :
    H.I (fun x => K.mul (Ψ x) (prodW K (fun i x => K.add c0 (f i x)) 0 M x))
      = sumK K (fun S => if andB S M = S then
          K.mul (pwR K c0 (cnt (andB M (notB S)))) (H.I (fun x => K.mul (Ψ x) (prodW K f 0 S x))) else K.zero)
          (bools M.length) := by
  let g : List Bool → List G → R := fun S => if andB S M = S then
    (fun x => K.mul (pwR K c0 (cnt (andB M (notB S)))) (K.mul (Ψ x) (prodW K f 0 S x))) else (fun _ => K.zero)
  have hg : ∀ S, H.adm (g S) := fun S => adm_ite K O H _
    (H.adm_mul (fun _ => pwR K c0 (cnt (andB M (notB S)))) _ (H.adm_const _) (H.adm_mul Ψ _ hΨ (adm_prodW K O H f hfa 0 S)))
  have e1 : H.I (fun x => K.mul (Ψ x) (prodW K (fun i x => K.add c0 (f i x)) 0 M x))
      = H.I (fun x => sumK K (fun S => g S x) (bools M.length)) := by
    refine H.I_ext _ _ (fun x => ?_)
    rw [expand K c0 f x 0 M, mul_sumK]
    refine sumK_ext K _ _ (fun S => ?_) _
    have ia : g S x = (if andB S M = S then K.mul (pwR K c0 (cnt (andB M (notB S)))) (K.mul (Ψ x) (prodW K f 0 S x))
        else K.zero) := ite_app _ _ x
    rw [ia]
    by_cases e : andB S M = S
    · rw [ip e, ip e, ← K.mul_assoc, K.mul_comm (Ψ x), K.mul_assoc]
    · rw [ineg e, ineg e, DetChain.mul_zero]
  rw [e1, (I_sumK K O H g hg (bools M.length)).2]
  refine sumK_ext K _ _ (fun S => ?_) _
  show H.I (if andB S M = S then _ else _) = _
  rw [I_ite K O H]
  by_cases e : andB S M = S
  · rw [ip e, ip e, H.I_smul _ _ (H.adm_mul Ψ _ hΨ (adm_prodW K O H f hfa 0 S))]
  · rw [ineg e, ineg e]

theorem ZW_exp_H (hfa : ∀ i, H.adm (f i)) (hχa : H.adm χ) (M : List Bool) :
    ZWH K O H f χ c0 M = sumK K (fun S => if andB S M = S then
      K.mul (pwR K c0 (cnt (andB M (notB S)))) (aWH K O H f χ S) else K.zero) (bools M.length) :=
  gen_exp K O H f c0 χ hχa f hfa (fun _ => rfl) M

theorem Z0_exp_H (hfa : ∀ i, H.adm (f i)) (M : List Bool) :
    Z0H K O H f c0 M = sumK K (fun S => if andB S M = S then
      K.mul (pwR K c0 (cnt (andB M (notB S)))) (a0H K O H f S) else K.zero) (bools M.length) := by
  have e := gen_exp K O H f c0 (fun _ => K.one) (H.adm_const _) f hfa (fun _ => rfl) M
  have e1 : Z0H K O H f c0 M = H.I (fun x => K.mul K.one (prodW K (fun i x => K.add c0 (f i x)) 0 M x)) :=
    H.I_ext _ _ (fun x => (K.one_mul _).symm)
  rw [e1, e]
  refine sumK_ext K _ _ (fun S => ?_) _
  by_cases c : andB S M = S
  · rw [ip c, ip c]
    show _ = K.mul _ (H.I (prodW K f 0 S))
    rw [H.I_ext _ (prodW K f 0 S) (fun x => K.one_mul _)]
  · rw [ineg c, ineg c]

variable (P : List (List Nat)) (n : List Nat)

theorem pair_fact_H (hP : ∀ i, i < P.length → (nthL P i).length = L) (hn : n.length = L)
    (hχ : depOn (n.map nzb) χ) (hf : ∀ i, depOn (spP L P i) (f i)) (hfa : ∀ i, H.adm (f i)) (hχa : H.adm χ)
    (A D : List Bool) (hA : A.length = P.length) (hD : D.length = P.length) (hdisj : disjM A D)
    (hDs : ∀ i, i < P.length → nthB D i = true → touch (nthL P i) n = false ∧ anyT P A (nthL P i) = false) :
    aWH K O H f χ (orB A D) = K.mul (aWH K O H f χ A) (a0H K O H f D) := by
  have hsp : ∀ i, (spP L P i).length = L := fun i => len_padB L _
  have hsn : (n.map nzb).length = L := (len_map' n).trans hn
  have hF : depOn (orB (n.map nzb) (uSupp L (spP L P) 0 A)) (fun x => K.mul (χ x) (prodW K f 0 A x)) :=
    depOn_mul K _ _ χ (prodW K f 0 A) (hsn.trans (len_uSupp L _ hsp 0 A).symm) hχ (depOn_prodW K L _ hsp f hf 0 A)
  have hHd : depOn (uSupp L (spP L P) 0 D) (prodW K f 0 D) := depOn_prodW K L _ hsp f hf 0 D
  have ind := H.indep _ _ (fun x => K.mul (χ x) (prodW K f 0 A x)) (prodW K f 0 D)
    (H.adm_mul χ _ hχa (adm_prodW K O H f hfa 0 A)) (adm_prodW K O H f hfa 0 D)
    (len_orB L _ _ hsn (len_uSupp L _ hsp 0 A)) (len_uSupp L _ hsp 0 D) (supp_disj L P n hP hn A D hA hD hDs) hF hHd
  show H.I _ = K.mul (H.I _) (H.I _)
  rw [← ind]
  exact H.I_ext _ _ (fun x => by rw [prodW_or K f x 0 A D (hA.trans hD.symm) hdisj, K.mul_assoc])

theorem cluster_id_H (hP : ∀ i, i < P.length → (nthL P i).length = L) (hn : n.length = L)
    (hχ : depOn (n.map nzb) χ) (hf : ∀ i, depOn (spP L P i) (f i)) (hfa : ∀ i, H.adm (f i)) (hχa : H.adm χ) (M : List Bool) (hM : M.length = P.length) :
    ZWH K O H f χ c0 M
      = sumK K (fun A => if clS (fun q => touch q n) P A = A ∧ andB A M = A then
          K.mul (K.mul (pwR K c0 (cnt (andB (andB M (Xm n P A)) (notB A)))) (aWH K O H f χ A))
            (Z0H K O H f c0 (andB M (notB (Xm n P A)))) else K.zero) (bools P.length) := by
  let σ : List Nat → Bool := fun q => touch q n
  let N := P.length
  have hmem := ChangeVar2D.mem_bools_len N
  let cS : List Bool → List Bool := clS σ P
  let dS : List Bool → List Bool := fun S => andB S (notB (cS S))
  have hc : ∀ S, S.length = N → (cS S).length = N := fun S hS => cl_len (Vs σ P) N (hV σ P) S hS
  have hsplit : ∀ S, S.length = N → S = orB (cS S) (dS S) ∧ disjM (cS S) (dS S) ∧ (dS S).length = S.length :=
    fun S hS => split_mask (cS S) S (cl_le (Vs σ P) N (hV σ P) S hS)
  have hd : ∀ S, S.length = N → (dS S).length = N := fun S hS => (hsplit S hS).2.2.trans hS
  let Φ : List Bool → R := fun S => (if andB S M = S then
    K.mul (pwR K c0 (cnt (andB M (notB S)))) (aWH K O H f χ S) else K.zero)
  rw [ZW_exp_H K O H f χ c0 hfa hχa M, hM]
  show sumK K Φ (bools N) = _
  rw [Signed.bij_sum K N cS dS Φ hc hd (fun S hS => (hsplit S hS).1)]
  refine sumK_ext_mem K _ _ (bools N) (fun A hA => ?_)
  have hAl := hmem A hA
  have hXl : (Xm n P A).length = N := len_Xm n P A hAl
  have hMX : (andB M (notB (Xm n P A))).length = N := (len_andB M _ (by rw [len_notB, hXl, hM])).trans hM
  -- per D
  have term : ∀ D, D.length = N →
      (if A = cS (orB A D) ∧ D = dS (orB A D) then Φ (orB A D) else K.zero)
        = (if clS σ P A = A ∧ andB A M = A then
            (if andB D (andB M (notB (Xm n P A))) = D then
              K.mul (K.mul (pwR K c0 (cnt (andB (andB M (Xm n P A)) (notB A)))) (aWH K O H f χ A))
                (K.mul (pwR K c0 (cnt (andB (andB M (notB (Xm n P A))) (notB D)))) (a0H K O H f D))
            else K.zero) else K.zero) := by
    intro D hDl
    have ce := cond_eq P n A D hAl hDl
    have hADl : (orB A D).length = N := len_orB _ A D hAl hDl
    by_cases cnd : A = cS (orB A D) ∧ D = dS (orB A D)
    · rw [ip cnd]
      have c2 := ce.1 cnd
      have hDX : andB D (notB (Xm n P A)) = D := c2.2
      have off := fun i hi hDi => off_Xm n P A D hAl hDl hDX i hi hDi
      have hdisj : disjM A D := disj_of_off A D (hAl.trans hDl.symm) (fun i hDi => by
        by_cases hi : i < N
        · exact (off i hi hDi).1
        · rw [nthB_ge D i (by rw [hDl]; exact Nat.le_of_not_lt hi)] at hDi; exact absurd hDi Bool.noConfusion)
      show (if andB (orB A D) M = orB A D then _ else K.zero) = _
      by_cases cM : andB (orB A D) M = orB A D
      · have hAM : andB A M = A := sub_of_le A _ M (le_orB_l A D (hAl.trans hDl.symm)) cM
        have hDM : andB D M = D := sub_of_le D _ M (le_orB_r A D (hAl.trans hDl.symm)) cM
        rw [ip cM, ip ⟨c2.1, hAM⟩, ip (and_sub2 D M _ hDM hDX)]
        -- c0-power split
        have hAX : ∀ i, nthB A i = true → nthB (Xm n P A) i = true := fun i hi => by
          have hiN : i < N := by
            cases Nat.lt_or_ge i N with
            | inl h => exact h
            | inr h => rw [nthB_ge A i (by rw [hAl]; exact h)] at hi; exact absurd hi Bool.noConfusion
          rw [Xm, Cluster.nth_orB A _ i (hAl.trans (len_map _ P).symm), hi]; rfl
        have hDX' : ∀ i, nthB D i = true → nthB (Xm n P A) i = false := fun i hi => by
          have hiN : i < N := by
            cases Nat.lt_or_ge i N with
            | inl h => exact h
            | inr h => rw [nthB_ge D i (by rw [hDl]; exact h)] at hi; exact absurd hi Bool.noConfusion
          have o := off i hiN hi
          rw [Xm, Cluster.nth_orB A _ i (hAl.trans (len_map _ P).symm), nth_map _ P i hiN, o.1, o.2.1, o.2.2]; rfl
        have hcnt := cnt_split3 M (Xm n P A) A D (hM.trans hXl.symm) (hAl.trans hXl.symm) (hDl.trans hXl.symm) hAX hDX'
        rw [hcnt, GKS.pwR_add]
        have pf := pair_fact_H K O H f χ P n hP hn hχ hf hfa hχa A D hAl hDl hdisj (fun i hi hDi => ⟨(off i hi hDi).2.1, (off i hi hDi).2.2⟩)
        show K.mul (K.mul (pwR K c0 _) (pwR K c0 _)) (aWH K O H f χ (orB A D)) = _
        rw [pf]
        have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
          rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
        exact mul4 _ _ _ _
      · rw [ineg cM]
        by_cases cA : clS σ P A = A ∧ andB A M = A
        · rw [ip cA]
          by_cases cD : andB D (andB M (notB (Xm n P A))) = D
          · exact absurd (or_sub A D M cA.2 (Approx.andB_assoc_sub D M _ cD (hM.trans (by rw [len_notB, hXl])))) cM
          · rw [ineg cD]
        · rw [ineg cA]
    · rw [ineg cnd]
      by_cases cA : clS σ P A = A ∧ andB A M = A
      · rw [ip cA]
        by_cases cD : andB D (andB M (notB (Xm n P A))) = D
        · exact absurd (ce.2 ⟨cA.1, sub_right D M _ cD⟩) cnd
        · rw [ineg cD]
      · rw [ineg cA]
  rw [sumK_ext_mem K _ _ (bools N) (fun D hD => term D (hmem D hD))]
  by_cases cA : clS σ P A = A ∧ andB A M = A
  · rw [ip cA, Z0_exp_H K O H f c0 hfa _, hMX, mul_sumK]
    refine sumK_ext K _ _ (fun D => ?_) _
    rw [ip cA]
    by_cases cD : andB D (andB M (notB (Xm n P A))) = D
    · rw [ip cD, ip cD]
    · rw [ineg cD, ineg cD, DetChain.mul_zero]
  · rw [ineg cA]
    exact (sumK_ext K _ _ (fun D => ineg cA) _).trans (sum_zero K _)


end

end HaarPolyC

#print axioms HaarPolyC.I_sumK
#print axioms HaarPolyC.ZW_exp_H
#print axioms HaarPolyC.Z0_exp_H
#print axioms HaarPolyC.pair_fact_H
#print axioms HaarPolyC.cluster_id_H
