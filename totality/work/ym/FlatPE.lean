/-
  ym/FlatPE — T27, cycle 77 (two-sided area law, step 3): the flat surface sums to the loop mod 2, entry by entry.
    PE_of_gt        equal length and equal entry parities ⇒ PE
    gt_sumL_map     the i-th entry of Σ_{v} f v is Σ_v (i-th entry of f v)
    cntN_map        multiplicity of i in a list of indices = number of links with that index
    flat_PE         PE (zl L + Σ_{v ∈ FV} plV v 0 1) Wv
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.FlatBd
import ym.AreaLower

namespace FlatPE

open YMChain GKS StrongZ2 LatEnc LatList PlaqCert LoopCert CertIdx LoopDot BoxPlaq BoxDeg VertCnt PairSum PlaqDot FlatCnt FlatBd
  SparseDot DegIdx AreaLower S2cFinal AnimalSum

theorem PE_of_gt : ∀ (a b : List Nat), a.length = b.length → (∀ i, parity (gt a i) = parity (gt b i)) → PE a b
  | [], [], _, _ => trivial
  | _ :: a, _ :: b, hl, h => ⟨h 0, PE_of_gt a b (Nat.succ.inj hl) (fun i => h (i + 1))⟩

theorem gt_sumL_map (f : List Nat → List Nat) (i : Nat) : ∀ l : List (List Nat),
    gt (AreaLower.sumL (l.map f)) i = sumV (fun v => gt (f v) i) l
  | [] => by cases i <;> rfl
  | v :: l => by
    show gt (zadd (f v) (AreaLower.sumL (l.map f))) i = gt (f v) i + sumV (fun v => gt (f v) i) l
    rw [gt_zadd, gt_sumL_map f i l]

theorem cntN_map {A : Type} (e : A → Nat) (i : Nat) : ∀ l : List A, cntN i (l.map e) = cntL (fun a => e a == i) l
  | [] => rfl
  | a :: l => by
    show (if e a = i then 1 else 0) + cntN i (l.map e) = (if (e a == i) = true then 1 else 0) + cntL _ l
    rw [cntN_map e i l]
    by_cases h : e a = i
    · rw [FiniteRecChain.ite_pos' _ _ h, h, beq_self]; rfl
    · rw [FiniteRecChain.ite_neg' _ _ h, show (e a == i) = false from Bool.of_not_eq_true (fun c => h (Box3Area.beq_nat _ _ c))]; rfl

theorem gt_zl : ∀ (L i : Nat), gt (zl L) i = 0
  | 0, i => by cases i <;> rfl
  | _ + 1, 0 => rfl
  | L + 1, i + 1 => gt_zl L i

theorem sumV_pos (f : List Nat → Nat) : ∀ l : List (List Nat), sumV f l ≠ 0 → ∃ v, memL v l ∧ f v ≠ 0
  | [], h => absurd rfl h
  | v :: l, h => by
    by_cases hv : f v = 0
    · have h' : f v + sumV f l ≠ 0 := h
      rw [hv, Nat.zero_add] at h'
      obtain ⟨w, hw, fw⟩ := sumV_pos f l h'
      exact ⟨w, Or.inr hw, fw⟩
    · exact ⟨v, Or.inl rfl, hv⟩

theorem conv (n d k : Nat) (ℓ ℓ0 : List Nat × Nat) (hℓ : validL n d (k + 2) ℓ) (h0 : validL n d (k + 2) ℓ0) :
    (enc n d ℓ == enc n d ℓ0) = lpeq ℓ ℓ0 := by
  cases hl : lpeq ℓ ℓ0
  · cases he : (enc n d ℓ == enc n d ℓ0)
    · rfl
    · obtain ⟨a1, a2⟩ := encL_inj n d ℓ.1 ℓ0.1 ℓ.2 ℓ0.2 (hℓ.1.trans h0.1.symm) hℓ.2.1 h0.2.1 hℓ.2.2 h0.2.2 (Box3Area.beq_nat _ _ he)
      have : lpeq ℓ ℓ0 = true := by
        show (lbeq ℓ.1 ℓ0.1 && (ℓ.2 == ℓ0.2)) = true
        rw [a1, a2, lbeq_refl, beq_self]; rfl
      rw [hl] at this; exact absurd this (fun c => Bool.noConfusion c)
  · have e1 := lbeq_eq _ _ (AnimalTouch.and_l _ _ hl)
    have e2 := Box3Area.beq_nat _ _ (AnimalTouch.and_r _ _ hl)
    have : ℓ = ℓ0 := BoxDeg.pair_eq ℓ ℓ0 e1 e2
    rw [this]; exact beq_self _

theorem FV_validP (n d k R T : Nat) (r : List Nat) (hd : 2 ≤ d) (v : List Nat) (hv : memL v (FV n k R T r)) :
    validP n d k v 0 1 := by
  have h1 := (mem_filt_inv _ v _ hv).1
  have hf := mem_filt_inv _ v _ h1
  have vv := verts_valid n (k + 2) v hf.1
  exact ⟨vv.1, vv.2, allLtB_ok n _ (AnimalTouch.and_l _ _ hf.2), allLtB_ok n _ (AnimalTouch.and_r _ _ hf.2), Nat.le_refl 1, hd⟩

theorem cntL_ext_m (p q : List Nat × Nat → Bool) : ∀ l, (∀ a, memL a l → p a = q a) → cntL p l = cntL q l
  | [], _ => rfl
  | a :: l, h => by
    show (if p a = true then 1 else 0) + cntL p l = (if q a = true then 1 else 0) + cntL q l
    rw [h a (Or.inl rfl), cntL_ext_m p q l (fun b hb => h b (Or.inr hb))]

/-- **PE (zl + Σ flat plaquettes) Wv: the flat surface sums to the loop mod 2.** -/
theorem flat_PE (n d k R T : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r)
    (hd : 2 ≤ d) :
    PE (zadd (zl (Lt n d k)) (AreaLower.sumL ((FV n k R T r).map (fun v => plV n d k v 0 1)))) (Wv n d k R T r) := by
  have hlenS : ∀ q, memL q ((FV n k R T r).map (fun v => plV n d k v 0 1)) → q.length = Lt n d k := fun q hq => by
    obtain ⟨v, _, e⟩ := mem_map_inv _ q _ hq
    rw [← e]; exact AreaRT.len_indV _ _ _
  apply PE_of_gt
  · rw [len_zadd_le _ _ (by rw [len_zl]; exact len_sumL _ _ hlenS), len_zl]
    exact (AreaRT.len_indV _ _ _).symm
  · intro i
    rw [gt_zadd, gt_zl, Nat.zero_add, gt_sumL_map]
    rcases Nat.lt_or_ge i (Lt n d k) with hi | hi
    · have eS : ∀ v, gt (plV n d k v 0 1) i = cntL (fun ℓ => enc n d ℓ == i) (plL v 0 1) := fun v => by
        show gt (indV 0 (Lt n d k) ((plL v 0 1).map (enc n d))) i = _
        rw [gt_indV _ 0 i _ hi, Nat.zero_add, cntN_map]
      have eW : gt (Wv n d k R T r) i = cntL (fun ℓ => enc n d ℓ == i) (loopL R T r) := by
        show gt (indV 0 (Lt n d k) ((loopL R T r).map (enc n d))) i = _
        rw [gt_indV _ 0 i _ hi, Nat.zero_add, cntN_map]
      rw [sumV_ext _ _ eS, eW]
      have hvl := loop_valid n d k R T r hR hT hr hrv hd
      -- a witness link with index i, if any
      by_cases hS : sumV (fun v => cntL (fun ℓ => enc n d ℓ == i) (plL v 0 1)) (FV n k R T r) = 0
      · by_cases hW : cntL (fun ℓ => enc n d ℓ == i) (loopL R T r) = 0
        · rw [hS, hW]
        · obtain ⟨ℓ0, hℓ0, e0⟩ := BoxDeg.cntL_pos _ _ hW
          have v0 := hvl ℓ0 hℓ0
          have i0 : i = enc n d ℓ0 := (Box3Area.beq_nat _ _ e0).symm
          rw [i0]
          rw [sumV_ext_mem _ (fun v => cntL (fun m => lpeq m ℓ0) (plL v 0 1)) _ (fun v hv =>
              cntL_ext_m _ _ _ (fun ℓ hℓ => conv n d k ℓ ℓ0 (plL_valid n d k v 0 1 (FV_validP n d k R T r hd v hv) ℓ hℓ) v0)),
            cntL_ext_m _ (fun m => lpeq m ℓ0) _ (fun ℓ hℓ => conv n d k ℓ ℓ0 (hvl ℓ hℓ) v0)]
          exact flat_bd n k R T r hR hT hr hrv ℓ0
      · obtain ⟨v1, hv1, c1⟩ := sumV_pos _ _ hS
        obtain ⟨ℓ0, hℓ0, e0⟩ := BoxDeg.cntL_pos _ _ c1
        have v0 := plL_valid n d k v1 0 1 (FV_validP n d k R T r hd v1 hv1) ℓ0 hℓ0
        have i0 : i = enc n d ℓ0 := (Box3Area.beq_nat _ _ e0).symm
        rw [i0]
        rw [sumV_ext_mem _ (fun v => cntL (fun m => lpeq m ℓ0) (plL v 0 1)) _ (fun v hv =>
            cntL_ext_m _ _ _ (fun ℓ hℓ => conv n d k ℓ ℓ0 (plL_valid n d k v 0 1 (FV_validP n d k R T r hd v hv) ℓ hℓ) v0)),
          cntL_ext_m _ (fun m => lpeq m ℓ0) _ (fun ℓ hℓ => conv n d k ℓ ℓ0 (hvl ℓ hℓ) v0)]
        exact flat_bd n k R T r hR hT hr hrv ℓ0
    · rw [sumV_ext (fun v => gt (plV n d k v 0 1) i) (fun _ => 0) (fun v => gt_indV_out _ 0 i _ hi), sumV_zero,
        show gt (Wv n d k R T r) i = 0 from gt_indV_out _ 0 i _ hi]

end FlatPE

#print axioms FlatPE.PE_of_gt
#print axioms FlatPE.gt_sumL_map
#print axioms FlatPE.cntN_map
#print axioms FlatPE.gt_zl
#print axioms FlatPE.sumV_pos
#print axioms FlatPE.conv
#print axioms FlatPE.FV_validP
#print axioms FlatPE.cntL_ext_m
#print axioms FlatPE.flat_PE
