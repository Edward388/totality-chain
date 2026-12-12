/-
  ym/BoxDeg — T27, cycle 71 (link degree, step 6): every link of the box lies in at most 2(d − 1) plaquettes of PB.
    cntQ_eq, cnt_bindP, cntL_filt, cntL_pos, sumP_mono_mem, sumP_double     list counting
    hit_of_mem     (u, λ) ∈ plL v μ ν ⇒ hitB u λ μ ν v
    box_deg        cntQ i (PB n d k) + 2 ≤ d + d        (d ≥ 1)
    box_degV       allLe (degV (PB n d k)) D whenever D + 2 = d + d
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.BoxPlaq

namespace BoxDeg

open YMChain LatEnc LatList PlaqCert LoopCert CertIdx LoopDot PlaqDot AreaRT SparseDot DegIdx PairSum BoxPlaq VertCnt PlaqThrough
  S2cFinal AnimalSum AnimalDeg

theorem cntQ_eq (i : Nat) : ∀ P : List (List Nat), cntQ i P = cntL (fun q => !(gt q i == 0)) P
  | [] => rfl
  | q :: P => by
    show (if gt q i = 0 then 0 else 1) + cntQ i P = (if (!(gt q i == 0)) = true then 1 else 0) + cntL _ P
    rw [cntQ_eq i P]
    by_cases h : gt q i = 0
    · rw [FiniteRecChain.ite_pos' _ _ h, h]; rfl
    · rw [FiniteRecChain.ite_neg' _ _ h,
        show (gt q i == 0) = false from Bool.of_not_eq_true (fun e => h (Box3Area.beq_nat _ _ e))]; rfl

theorem cnt_bindP {A : Type} (p : A → Bool) (F : Nat × Nat → List A) : ∀ l : List (Nat × Nat),
    cntL p (bindL l F) = sumP (fun x => cntL p (F x)) l
  | [] => rfl
  | x :: l => by
    show cntL p (F x ++ bindL l F) = cntL p (F x) + sumP (fun x => cntL p (F x)) l
    rw [cntL_append, cnt_bindP p F l]

theorem cntL_filt {A : Type} (p f : A → Bool) : ∀ l : List A, cntL p (filt f l) ≤ cntL p l
  | [] => Nat.le_refl 0
  | a :: l => by
    show cntL p (if f a = true then a :: filt f l else filt f l) ≤ (if p a = true then 1 else 0) + cntL p l
    by_cases h : f a = true
    · rw [FiniteRecChain.ite_pos' _ _ h]; exact Nat.add_le_add_left (cntL_filt p f l) _
    · rw [FiniteRecChain.ite_neg' _ _ h]; exact Nat.le_trans (cntL_filt p f l) (Nat.le_add_left _ _)

theorem cntL_pos {A : Type} (p : A → Bool) : ∀ l : List A, cntL p l ≠ 0 → ∃ a, memL a l ∧ p a = true
  | [], h => absurd rfl h
  | a :: l, h => by
    by_cases hp : p a = true
    · exact ⟨a, Or.inl rfl, hp⟩
    · have h' : (if p a = true then 1 else 0) + cntL p l ≠ 0 := h
      rw [FiniteRecChain.ite_neg' _ _ hp, Nat.zero_add] at h'
      obtain ⟨b, hb, pb⟩ := cntL_pos p l h'
      exact ⟨b, Or.inr hb, pb⟩

theorem sumP_mono_mem (f g : Nat × Nat → Nat) : ∀ l, (∀ x, memL x l → f x ≤ g x) → sumP f l ≤ sumP g l
  | [], _ => Nat.le_refl 0
  | x :: l, h => Nat.add_le_add (h x (Or.inl rfl)) (sumP_mono_mem f g l (fun y hy => h y (Or.inr hy)))

theorem sumP_double (lam : Nat) : ∀ l : List (Nat × Nat),
    sumP (fun p => (ib (p.1 == lam) + ib (p.1 == lam)) + (ib (p.2 == lam) + ib (p.2 == lam))) l = sumP (g lam) l + sumP (g lam) l
  | [] => rfl
  | x :: l => by
    show (ib (x.1 == lam) + ib (x.1 == lam)) + (ib (x.2 == lam) + ib (x.2 == lam)) + sumP _ l =
      (ib (x.1 == lam) + ib (x.2 == lam) + sumP (g lam) l) + (ib (x.1 == lam) + ib (x.2 == lam) + sumP (g lam) l)
    rw [sumP_double lam l]
    generalize ib (x.1 == lam) = a; generalize ib (x.2 == lam) = b; generalize sumP (g lam) l = c
    lib_nat

theorem or_l (a b : Bool) (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_r (a b : Bool) (h : b = true) : (a || b) = true := by rw [h]; cases a <;> rfl
theorem and_t (a b : Bool) (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

theorem hit_of_mem (u : List Nat) (lam μ ν : Nat) (v : List Nat) (h : memL (u, lam) (plL v μ ν)) : hitB u lam μ ν v = true := by
  have b1 : ∀ (w : List Nat) (a : Nat), (w, a) = (u, lam) → lbeq w u = true ∧ (a == lam) = true := fun w a e => by
    have e1 : w = u := congrArg Prod.fst e
    have e2 : a = lam := congrArg Prod.snd e
    rw [e1, e2]; exact ⟨lbeq_refl u, beq_self lam⟩
  rcases h with e | e | e | e | e
  · obtain ⟨x, y⟩ := b1 v μ e.symm
    exact or_l _ _ (or_l _ _ (and_t _ _ x y))
  · obtain ⟨x, y⟩ := b1 (shiftC v ν) μ e.symm
    exact or_l _ _ (or_r _ _ (and_t _ _ x y))
  · obtain ⟨x, y⟩ := b1 v ν e.symm
    exact or_r _ _ (or_l _ _ (and_t _ _ x y))
  · obtain ⟨x, y⟩ := b1 (shiftC v μ) ν e.symm
    exact or_r _ _ (or_r _ _ (and_t _ _ x y))
  · exact absurd e id

theorem pair_eq (a b : List Nat × Nat) (h1 : a.1 = b.1) (h2 : a.2 = b.2) : a = b := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      have e1 : a1 = b1 := h1
      have e2 : a2 = b2 := h2
      rw [e1, e2]

/-- **Every link lies in at most 2(d − 1) plaquettes of the canonical box list.** -/
theorem box_deg (n d k : Nat) (hd : 1 ≤ d) (i : Nat) : cntQ i (PB n d k) + 2 ≤ d + d := by
  by_cases h0 : cntQ i (PB n d k) = 0
  · rw [h0]; have h11 : 1 + 1 ≤ d + d := Nat.add_le_add hd hd; exact h11
  · rw [cntQ_eq] at h0 ⊢
    obtain ⟨q0, hq0, hz⟩ := cntL_pos _ _ h0
    obtain ⟨v0, μ0, ν0, hv0, e0⟩ := PB_plaq n d k q0 hq0
    have hnz : gt (plV n d k v0 μ0 ν0) i ≠ 0 := by
      rw [← e0]; intro c; rw [c] at hz; exact absurd hz (fun c => Bool.noConfusion c)
    obtain ⟨ℓ0, hℓ0, eℓ0⟩ := witness n d k v0 μ0 ν0 i hnz
    have vℓ0 := plL_valid n d k v0 μ0 ν0 hv0 ℓ0 hℓ0
    obtain ⟨u, lam⟩ := ℓ0
    have hlam : lam + 1 ≤ d := vℓ0.2.2
    show cntL _ (bindL (prs d) (fun p => (inV n k p.1 p.2).map (fun v => plV n d k v p.1 p.2))) + 2 ≤ d + d
    rw [cnt_bindP]
    have step : ∀ p, memL p (prs d) →
        cntL (fun q => !(gt q i == 0)) ((inV n k p.1 p.2).map (fun v => plV n d k v p.1 p.2)) ≤
          (ib (p.1 == lam) + ib (p.1 == lam)) + (ib (p.2 == lam) + ib (p.2 == lam)) := by
      intro p hp
      rw [cntL_map]
      refine Nat.le_trans (cntL_mono_mem _ (hitB u lam p.1 p.2) _ ?_) ?_
      · intro v hv hq
        have hf := mem_filt_inv _ v _ hv
        have vv := verts_valid n (k + 2) v hf.1
        have hr := mem_prs d p hp
        have hvP : validP n d k v p.1 p.2 := ⟨vv.1, vv.2, allLtB_ok n _ (AnimalTouch.and_l _ _ hf.2),
          allLtB_ok n _ (AnimalTouch.and_r _ _ hf.2), hr.1, hr.2⟩
        have hnz' : gt (plV n d k v p.1 p.2) i ≠ 0 := by
          intro c
          have : (!(gt (plV n d k v p.1 p.2) i == 0)) = true := hq
          rw [c] at this; exact absurd this (fun c => Bool.noConfusion c)
        obtain ⟨ℓ, hℓ, eℓ⟩ := witness n d k v p.1 p.2 i hnz'
        have vℓ := plL_valid n d k v p.1 p.2 hvP ℓ hℓ
        obtain ⟨a1, a2⟩ := encL_inj n d ℓ.1 u ℓ.2 lam (vℓ.1.trans vℓ0.1.symm) vℓ.2.1 vℓ0.2.1 vℓ.2.2 vℓ0.2.2
          (eℓ.trans eℓ0.symm)
        have : ℓ = (u, lam) := pair_eq ℓ (u, lam) a1 a2
        rw [this] at hℓ
        exact hit_of_mem u lam p.1 p.2 v hℓ
      · exact through_le u lam p.1 p.2 _ (fun w => Nat.le_trans (cntL_filt _ _ _) (cnt_verts n (k + 2) w))
    have hs := sumP_mono_mem _ _ (prs d) step
    rw [sumP_double] at hs
    have pc := (pair_cnt lam d).1 hlam
    have : sumP (g lam) (prs d) + sumP (g lam) (prs d) + 2 = d + d := by
      generalize sumP (g lam) (prs d) = X at pc ⊢
      rw [← pc]; lib_nat
    rw [← this]
    exact Nat.add_le_add_right hs 2

/-- **The canonical box list satisfies the degree hypothesis with D = 2(d − 1).** -/
theorem box_degV (n d k D : Nat) (hd : 1 ≤ d) (hD : D + 2 = d + d) : allLe (degV (PB n d k)) D :=
  deg_of_cnt _ D (fun i => AnimalSupp.le_cancel _ D 2 (by rw [hD]; exact box_deg n d k hd i))

end BoxDeg

#print axioms BoxDeg.cntQ_eq
#print axioms BoxDeg.cnt_bindP
#print axioms BoxDeg.cntL_filt
#print axioms BoxDeg.cntL_pos
#print axioms BoxDeg.sumP_mono_mem
#print axioms BoxDeg.sumP_double
#print axioms BoxDeg.or_l
#print axioms BoxDeg.or_r
#print axioms BoxDeg.and_t
#print axioms BoxDeg.hit_of_mem
#print axioms BoxDeg.pair_eq
#print axioms BoxDeg.box_deg
#print axioms BoxDeg.box_degV
