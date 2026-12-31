/-
  T165 (general), part G3. found/IZ13 — the ultrafilter theorem inside a
  model of ZFC: every directed family F₀ of nonempty subsets of a set I
  extends to an ultrafilter on I (a set of the model). The subsets of I are
  enumerated by an ordinal δ (found/IZ12); the stage F_β is the upward
  closure of F₀ ∪ ⋃_{γ<β} F_γ cut down by the β-th subset S when S meets
  every member, and by its complement otherwise; F_δ is the ultrafilter.
  Every stage is a proper filter by induction (least failing ordinal).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ12

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

def SubS (a b : M.D) : Prop := ∀ t, In M t a → In M t b

theorem def_SubS (ai bi : Nat) : Def M (fun v => SubS M (v ai) (v bi)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (ai + 1)) (def_mem M 0 (bi + 1))))

/-- A is in F₀ or in an earlier stage -/
def InH (F0 g b A : M.D) : Prop := In M A F0 ∨ ∃ γ z, In M γ b ∧ InG M g γ z ∧ In M A z

theorem def_InH (fi gi bi ai : Nat) : Def M (fun v => InH M (v fi) (v gi) (v bi) (v ai)) :=
  def_congr M (fun _ => Iff.rfl) (def_or M (def_mem M ai fi) (def_ex M (def_ex M (def_and M
    (def_mem M 1 (bi + 2)) (def_and M (def_InG M (gi + 2) 1 0) (def_mem M (ai + 2) 0))))))

/-- S meets every member of the earlier stages -/
def Mt (F0 g b S : M.D) : Prop := ∀ A, InH M F0 g b A → ∃ t, In M t A ∧ In M t S

theorem def_Mt (fi gi bi si : Nat) : Def M (fun v => Mt M (v fi) (v gi) (v bi) (v si)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_InH M (fi + 1) (gi + 1) (bi + 1) 0)
    (def_ex M (def_and M (def_mem M 0 1) (def_mem M 0 (si + 2))))))

/-- t lies on the chosen side of the b-th subset -/
def Dec (F0 g b e t : M.D) : Prop :=
  ∀ S, InG M e b S → (Mt M F0 g b S → In M t S) ∧ (¬ Mt M F0 g b S → ¬ In M t S)

theorem def_Dec (fi gi bi ei ti : Nat) : Def M (fun v => Dec M (v fi) (v gi) (v bi) (v ei) (v ti)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_InG M (ei + 1) (bi + 1) 0)
    (def_and M (def_imp M (def_Mt M (fi + 1) (gi + 1) (bi + 1) 0) (def_mem M (ti + 1) 0))
      (def_imp M (def_not M (def_Mt M (fi + 1) (gi + 1) (bi + 1) 0)) (def_not M (def_mem M (ti + 1) 0))))))

/-- membership in the stage -/
def RU (I F0 e g b B : M.D) : Prop :=
  SubS M B I ∧ ∃ A, InH M F0 g b A ∧ ∀ t, In M t A → Dec M F0 g b e t → In M t B

theorem def_RU (ii fi ei gi bi Bi : Nat) : Def M (fun v => RU M (v ii) (v fi) (v ei) (v gi) (v bi) (v Bi)) :=
  def_congr M (fun _ => Iff.rfl) (def_and M (def_SubS M Bi ii) (def_ex M (def_and M
    (def_InH M (fi + 1) (gi + 1) (bi + 1) 0)
    (def_all M (def_imp M (def_mem M 0 1) (def_imp M (def_Dec M (fi + 2) (gi + 2) (bi + 2) (ei + 2) 0)
      (def_mem M 0 (Bi + 2))))))))

def GU (y b g : M.D) (ρ : Nat → M.D) : Prop := ∀ B, In M B y ↔ RU M (ρ 0) (ρ 1) (ρ 2) g b B

section L

variable {M} {F0 g g' b : M.D}

theorem inh_loc (ag : ∀ c, In M c b → ∀ z, InG M g c z ↔ InG M g' c z) (A : M.D) : InH M F0 g b A ↔ InH M F0 g' b A :=
  ⟨fun h => h.elim .inl (fun ⟨γ, z, hγ, hg, hA⟩ => .inr ⟨γ, z, hγ, (ag γ hγ z).1 hg, hA⟩),
   fun h => h.elim .inl (fun ⟨γ, z, hγ, hg, hA⟩ => .inr ⟨γ, z, hγ, (ag γ hγ z).2 hg, hA⟩)⟩

theorem mt_loc (ag : ∀ c, In M c b → ∀ z, InG M g c z ↔ InG M g' c z) (S : M.D) : Mt M F0 g b S ↔ Mt M F0 g' b S :=
  ⟨fun h A hA => h A ((inh_loc ag A).2 hA), fun h A hA => h A ((inh_loc ag A).1 hA)⟩

theorem dec_loc (ag : ∀ c, In M c b → ∀ z, InG M g c z ↔ InG M g' c z) (e t : M.D) : Dec M F0 g b e t ↔ Dec M F0 g' b e t :=
  ⟨fun h S hS => ⟨fun m => (h S hS).1 ((mt_loc ag S).2 m), fun nm => (h S hS).2 (fun m => nm ((mt_loc ag S).1 m))⟩,
   fun h S hS => ⟨fun m => (h S hS).1 ((mt_loc ag S).1 m), fun nm => (h S hS).2 (fun m => nm ((mt_loc ag S).2 m))⟩⟩

theorem ru_loc (ag : ∀ c, In M c b → ∀ z, InG M g c z ↔ InG M g' c z) (I e B : M.D) : RU M I F0 e g b B ↔ RU M I F0 e g' b B :=
  ⟨fun ⟨hs, A, hA, ht⟩ => ⟨hs, A, (inh_loc ag A).1 hA, fun t h1 h2 => ht t h1 ((dec_loc ag e t).2 h2)⟩,
   fun ⟨hs, A, hA, ht⟩ => ⟨hs, A, (inh_loc ag A).2 hA, fun t h1 h2 => ht t h1 ((dec_loc ag e t).1 h2)⟩⟩

end L

def stepU : StepP M where
  G := GU M
  dG := def_congr M (fun _ => Iff.rfl) (def_all M (def_iff M (def_mem M 0 1) (def_RU M 4 5 6 3 2 0)))
  loc := fun _ _ _ _ _ ag h B => (h B).trans (ru_loc ag _ _ B)
  fn := fun _ _ _ _ _ h1 h2 B => (h1 B).trans (h2 B).symm
  ex := fun ρ g b _ _ => match power_ex M (ρ 0) with
    | ⟨P, hP⟩ => match sep M (def_RU M 3 4 5 2 1 0) (vec2 ρ b g) P with
      | ⟨y, hy⟩ => ⟨y, fun B => (hy B).trans ⟨fun h => h.2, fun h => ⟨(hP B).2 h.1, h⟩⟩⟩

/-- a proper filter on I containing F₀ -/
def PF (I F0 y : M.D) : Prop :=
  (∀ B, In M B y → SubS M B I) ∧ (∀ A, In M A F0 → In M A y) ∧
  (∀ A B C, In M A y → In M B y → (∀ t, In M t C ↔ In M t A ∧ In M t B) → In M C y) ∧
  (∀ A B, In M A y → SubS M B I → SubS M A B → In M B y) ∧ (∀ A, In M A y → ∃ t, In M t A)

theorem def_PF (ii fi yi : Nat) : Def M (fun v => PF M (v ii) (v fi) (v yi)) :=
  def_congr M (fun _ => Iff.rfl) (def_and M
    (def_all M (def_imp M (def_mem M 0 (yi + 1)) (def_SubS M 0 (ii + 1))))
    (def_and M (def_all M (def_imp M (def_mem M 0 (fi + 1)) (def_mem M 0 (yi + 1))))
    (def_and M (def_all M (def_all M (def_all M (def_imp M (def_mem M 2 (yi + 3)) (def_imp M (def_mem M 1 (yi + 3))
        (def_imp M (def_all M (def_iff M (def_mem M 0 1) (def_and M (def_mem M 0 3) (def_mem M 0 2))))
          (def_mem M 0 (yi + 3))))))))
    (def_and M (def_all M (def_all M (def_imp M (def_mem M 1 (yi + 2)) (def_imp M (def_SubS M 0 (ii + 2))
        (def_imp M (def_SubS M 1 0) (def_mem M 0 (yi + 2)))))))
      (def_all M (def_imp M (def_mem M 0 (yi + 1)) (def_ex M (def_mem M 0 1))))))))

/-- a directed family of nonempty subsets of I -/
def Base (I F0 : M.D) : Prop :=
  (∀ A, In M A F0 → SubS M A I) ∧ (∃ A, In M A F0) ∧
  (∀ A B, In M A F0 → In M B F0 → ∃ C, In M C F0 ∧ SubS M C A ∧ SubS M C B) ∧
  (∀ A, In M A F0 → ∃ t, In M t A)

section St

variable (ρ : Nat → M.D)

theorem chainU (K : CP.Classical') {γ β z y : M.D} (hγβ : In M γ β) (hz : ValP (stepU M) ρ γ z) (hy : ValP (stepU M) ρ β y) :
    ∀ A, In M A z → SubS M A (ρ 0) → In M A y :=
  match valP_step (stepU M) ρ K hy with
  | ⟨_, hg, ag⟩ => fun A hA hs => (hg A).2 ⟨hs, A, .inr ⟨γ, z, hγβ, (ag γ hγβ z).2 hz, hA⟩, fun _ h _ => h⟩

theorem mt_resp {F0 g b S S' : M.D} (e : Ceq M.R S S') (h : Mt M F0 g b S) : Mt M F0 g b S' :=
  fun A hA => match h A hA with
  | ⟨t, h1, h2⟩ => ⟨t, h1, (e t).1 h2⟩

theorem inter_ex (A B : M.D) : ∃ C, ∀ t, In M t C ↔ In M t A ∧ In M t B :=
  match sep M (def_mem M 0 1) (fun _ => B) A with
  | ⟨C, hC⟩ => ⟨C, hC⟩

theorem step_pf (K : CP.Classical') (hB : Base M (ρ 0) (ρ 1)) (he : ∀ β S S', InG M (ρ 2) β S → InG M (ρ 2) β S' → Ceq M.R S S')
    {b y : M.D} (hb : Ord M b) (hy : ValP (stepU M) ρ b y)
    (IH : ∀ γ z, In M γ b → ValP (stepU M) ρ γ z → PF M (ρ 0) (ρ 1) z) : PF M (ρ 0) (ρ 1) y :=
  match valP_step (stepU M) ρ K hy with
  | ⟨g, hg, ag⟩ =>
    have hg' : ∀ B, In M B y ↔ RU M (ρ 0) (ρ 1) (ρ 2) g b B := hg
    have cases : ∀ A, InH M (ρ 1) g b A → In M A (ρ 1) ∨ ∃ γ z, In M γ b ∧ ValP (stepU M) ρ γ z ∧ In M A z :=
      fun _ h => h.elim .inl (fun ⟨γ, z, hγ, hz, hA⟩ => .inr ⟨γ, z, hγ, (ag γ hγ z).1 hz, hA⟩)
    have stage : ∀ γ z A, In M γ b → ValP (stepU M) ρ γ z → In M A z → InH M (ρ 1) g b A :=
      fun γ z _ hγ hz hA => .inr ⟨γ, z, hγ, (ag γ hγ z).2 hz, hA⟩
    have h1 : ∀ A, InH M (ρ 1) g b A → SubS M A (ρ 0) ∧ ∃ t, In M t A := fun A h =>
      (cases A h).elim (fun hA => ⟨hB.1 A hA, hB.2.2.2 A hA⟩)
        (fun ⟨γ, z, hγ, hz, hA⟩ => ⟨(IH γ z hγ hz).1 A hA, (IH γ z hγ hz).2.2.2.2 A hA⟩)
    have interz : ∀ γ z A B, In M γ b → ValP (stepU M) ρ γ z → In M A z → In M B z →
        ∃ C, InH M (ρ 1) g b C ∧ SubS M C A ∧ SubS M C B := fun γ z A B hγ hz hA hB' =>
      match inter_ex M A B with
      | ⟨C, hC⟩ => ⟨C, stage γ z C hγ hz ((IH γ z hγ hz).2.2.1 A B C hA hB' hC),
          fun t ht => ((hC t).1 ht).1, fun t ht => ((hC t).1 ht).2⟩
    have common : ∀ γ z γ' z' A B, In M γ b → ValP (stepU M) ρ γ z → In M A z →
        In M γ' b → ValP (stepU M) ρ γ' z' → In M B z' →
        ∃ C, InH M (ρ 1) g b C ∧ SubS M C A ∧ SubS M C B := fun γ z γ' z' A B hγ hz hA hγ' hz' hB' =>
      (ord_cmp M K (ord_mem M hb hγ) (ord_mem M hb hγ')).elim
        (fun hm => interz γ' z' A B hγ' hz' (chainU M ρ K hm hz hz' A hA ((IH γ z hγ hz).1 A hA)) hB')
        (fun h => h.elim
          (fun e => interz γ' z' A B hγ' hz'
            (mem_ceq_r M (valP_uniq (stepU M) ρ K (valP_resp (stepU M) ρ e (ceq_refl M.R z) hz) hz') hA) hB')
          (fun hm => interz γ z A B hγ hz hA (chainU M ρ K hm hz' hz B hB' ((IH γ' z' hγ' hz').1 B hB'))))
    have directed : ∀ A B, InH M (ρ 1) g b A → InH M (ρ 1) g b B →
        ∃ C, InH M (ρ 1) g b C ∧ SubS M C A ∧ SubS M C B := fun A B hA hB' =>
      match cases A hA, cases B hB' with
      | .inl a, .inl b' => match hB.2.2.1 A B a b' with
        | ⟨C, hC, s1, s2⟩ => ⟨C, .inl hC, s1, s2⟩
      | .inl a, .inr ⟨γ, z, hγ, hz, hBz⟩ => interz γ z A B hγ hz ((IH γ z hγ hz).2.1 A a) hBz
      | .inr ⟨γ, z, hγ, hz, hAz⟩, .inl b' => interz γ z A B hγ hz hAz ((IH γ z hγ hz).2.1 B b')
      | .inr ⟨γ, z, hγ, hz, hAz⟩, .inr ⟨γ', z', hγ', hz', hBz⟩ => common γ z γ' z' A B hγ hz hAz hγ' hz' hBz
    have decpt : ∀ A, InH M (ρ 1) g b A → ∃ t, In M t A ∧ Dec M (ρ 1) g b (ρ 2) t := fun A hA =>
      (K.lem (∃ S, InG M (ρ 2) b S)).elim
        (fun ⟨S0, hS0⟩ => (K.lem (Mt M (ρ 1) g b S0)).elim
          (fun hm => match hm A hA with
            | ⟨t, htA, htS⟩ => ⟨t, htA, fun S hS =>
              have eS := he b S0 S hS0 hS
              ⟨fun _ => (eS t).1 htS, fun nm => (nm (mt_resp M eS hm)).elim⟩⟩)
          (fun hnm =>
            have ex1 : ∃ A1, InH M (ρ 1) g b A1 ∧ ¬ ∃ t, In M t A1 ∧ In M t S0 :=
              CP.dne K _ (fun hn => hnm (fun A1 hA1 => CP.dne K _ (fun hn2 => hn ⟨A1, hA1, hn2⟩)))
            match ex1 with
            | ⟨A1, hA1, hd⟩ => match directed A A1 hA hA1 with
              | ⟨A3, hA3, s3a, s31⟩ => match (h1 A3 hA3).2 with
                | ⟨t, ht⟩ => ⟨t, s3a t ht, fun S hS =>
                  have eS := he b S0 S hS0 hS
                  ⟨fun m => (hnm (mt_resp M (ceq_symm M.R eS) m)).elim,
                   fun _ hS' => hd ⟨t, s31 t ht, (eS t).2 hS'⟩⟩⟩))
        (fun hn => match (h1 A hA).2 with
          | ⟨t, ht⟩ => ⟨t, ht, fun S hS => (hn ⟨S, hS⟩).elim⟩)
    ⟨fun B hB' => ((hg' B).1 hB').1,
     fun A hA => (hg' A).2 ⟨hB.1 A hA, A, .inl hA, fun _ h _ => h⟩,
     fun B1 B2 C h1' h2' hC => match (hg' B1).1 h1', (hg' B2).1 h2' with
      | ⟨s1, A1, hA1, f1⟩, ⟨_, A2, hA2, f2⟩ => match directed A1 A2 hA1 hA2 with
        | ⟨A3, hA3, sa, sb⟩ => (hg' C).2 ⟨fun t ht => s1 t ((hC t).1 ht).1, A3, hA3,
            fun t ht hd => (hC t).2 ⟨f1 t (sa t ht) hd, f2 t (sb t ht) hd⟩⟩,
     fun A B hA hs hsub => match (hg' A).1 hA with
      | ⟨_, A1, hA1, f⟩ => (hg' B).2 ⟨hs, A1, hA1, fun t ht hd => hsub t (f t ht hd)⟩,
     fun B hB' => match (hg' B).1 hB' with
      | ⟨_, A, hA, f⟩ => match decpt A hA with
        | ⟨t, ht, hd⟩ => ⟨t, f t ht hd⟩⟩

def BadU (u : Nat → M.D) : Prop :=
  ∃ y, ValP (stepU M) (fun n => u (n + 1)) (u 0) y ∧ ¬ PF M (u 1) (u 2) y

theorem stage_pf (K : CP.Classical') (hB : Base M (ρ 0) (ρ 1)) (he : ∀ β S S', InG M (ρ 2) β S → InG M (ρ 2) β S' → Ceq M.R S S')
    {β y : M.D} (hβ : Ord M β) (hy : ValP (stepU M) ρ β y) : PF M (ρ 0) (ρ 1) y :=
  have hBad : Def M (BadU M) := def_congr M (fun _ => Iff.rfl)
    (def_ex M (def_and M (def_ValP (stepU M) 1 0 2) (def_not M (def_PF M 2 3 0))))
  CP.dne K _ (fun hn => match ord_least M K hBad ρ ⟨β, hβ, y, hy, hn⟩ with
    | ⟨b, hb, ⟨_, hyb, hnb⟩, bmin⟩ => hnb (step_pf M ρ K hB he hb hyb (fun γ z hγ hz =>
        CP.dne K _ (fun hnz => (bmin γ (ord_mem M hb hγ) ⟨z, hz, hnz⟩).elim
          (fun hm => not_mem_self M b (hb.1 γ b hγ hm))
          (fun e => not_mem_self M γ (mem_ceq_r M e hγ))))))

end St

def vecIFe (I F0 e : M.D) : Nat → M.D
  | 0 => I
  | 1 => F0
  | _ + 2 => e

/-- the ultrafilter theorem in a model of ZFC -/
theorem ultra_ext (K : CP.Classical') (hac : ACsem M) {I F0 : M.D} (hB : Base M I F0) :
    ∃ U, PF M I F0 U ∧ ∀ S C, SubS M S I → (∀ t, In M t C ↔ In M t I ∧ ¬ In M t S) → In M S U ∨ In M C U :=
  match power_ex M I with
  | ⟨P, hP⟩ => match zermelo M K hac P with
    | ⟨_, e, hδ, _, _, efn, surj, _⟩ =>
      let ρ := vecIFe M I F0 e
      have he : ∀ β S S', InG M (ρ 2) β S → InG M (ρ 2) β S' → Ceq M.R S S' := fun β S S' => efn β S S'
      match valP_exists (stepU M) ρ K hδ with
      | ⟨U, hU⟩ => ⟨U, stage_pf M ρ K hB he hδ hU, fun S C hs hC =>
        match surj S ((hP S).2 hs) with
        | ⟨β, hβ, hβS⟩ => match valP_exists (stepU M) ρ K (ord_mem M hδ hβ) with
          | ⟨y, hy⟩ => match valP_step (stepU M) ρ K hy with
            | ⟨g, hg, _⟩ =>
              have hg' : ∀ B, In M B y ↔ RU M I F0 e g β B := hg
              match hB.2.1 with
              | ⟨A0, hA0⟩ => (K.lem (Mt M F0 g β S)).elim
                (fun m => .inl (chainU M ρ K hβ hy hU S
                  ((hg' S).2 ⟨hs, A0, .inl hA0, fun _ _ hd => (hd S hβS).1 m⟩) hs))
                (fun nm =>
                  have hCs : SubS M C I := fun t ht => ((hC t).1 ht).1
                  .inr (chainU M ρ K hβ hy hU C
                    ((hg' C).2 ⟨hCs, A0, .inl hA0, fun t ht hd => (hC t).2 ⟨hB.1 A0 hA0 t ht, (hd S hβS).2 nm⟩⟩) hCs))⟩

end IZ

end Found

#print axioms Found.IZ.def_RU
#print axioms Found.IZ.stepU
#print axioms Found.IZ.def_PF
#print axioms Found.IZ.chainU
#print axioms Found.IZ.step_pf
#print axioms Found.IZ.stage_pf
#print axioms Found.IZ.ultra_ext
#print axioms Found.IZ.def_SubS
#print axioms Found.IZ.def_InH
#print axioms Found.IZ.def_Mt
#print axioms Found.IZ.def_Dec
#print axioms Found.IZ.inh_loc
#print axioms Found.IZ.mt_loc
#print axioms Found.IZ.dec_loc
#print axioms Found.IZ.ru_loc
#print axioms Found.IZ.mt_resp
#print axioms Found.IZ.inter_ex
