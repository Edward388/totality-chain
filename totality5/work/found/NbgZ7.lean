/-
  T91, NBG over ZF, part 7. found/NbgZ7 — the easy direction and the
  equivalences:
  * the sets of any model of NBG(B) form a model of ZF(B) (B containing
    pairing): extensionality from class extensionality, the base axioms by
    relativisation, foundation from comprehension and class foundation,
    replacement from comprehension (the class of pairs ⟨w, z⟩ with w ∈ x and
    θ(w, z)), Kuratowski pairs and class replacement;
  * hence every ZF(B) theorem relativised to sets is an NBG(B) theorem
    (B containing pairing and infinity, φ a sentence);
  * NBG ↔ ZF and NBG ↔ ZFC: for every sentence φ of the language of set
    theory, NBG ⊢ φ^M iff ZF ⊢ φ (and with choice in the base).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NbgZ6

namespace Found

namespace NBGc

open FO FOCT

/-! ## the replacement and foundation schemes, read semantically -/

section E

variable {E : Type} (R : Nat → List E → Prop)

theorem replZ_intro (θ : Fm) (pF : Nat → E)
    (H : ∀ x, (∀ w, mem R w x → ∀ z z', Sat R θ (ext (ext pF z) w) → Sat R θ (ext (ext pF z') w) → Ceq R z z') →
      ∃ y, ∀ z, mem R z y ↔ ∃ w, mem R w x ∧ Sat R θ (ext (ext pF z) w)) :
    Sat R (replZ θ) pF := fun x hpre =>
  have eA : ∀ w z z', Sat R (ren (r3 2 1) θ) (ext (ext (ext (ext pF x) w) z) z') ↔ Sat R θ (ext (ext pF z) w) :=
    fun _ _ _ => (sat_ren R θ _ _).trans (sat_ext R θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))
  have eB : ∀ w z z', Sat R (ren (r3 2 0) θ) (ext (ext (ext (ext pF x) w) z) z') ↔ Sat R θ (ext (ext pF z') w) :=
    fun _ _ _ => (sat_ren R θ _ _).trans (sat_ext R θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))
  have eC : ∀ y z w, Sat R (ren (r3 0 1) θ) (ext (ext (ext (ext pF x) y) z) w) ↔ Sat R θ (ext (ext pF z) w) :=
    fun _ _ _ => (sat_ren R θ _ _).trans (sat_ext R θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))
  match H x (fun w hw z z' h1 h2 => c2 R (hpre w hw z z' ⟨(eA w z z').2 h1, (eB w z z').2 h2⟩)) with
  | ⟨y, hy⟩ => ⟨y, fun z =>
    ⟨fun hz => match (hy z).1 hz with
      | ⟨w, h1, h2⟩ => ⟨w, h1, (eC y z w).2 h2⟩,
     fun ⟨w, h1, h2⟩ => (hy z).2 ⟨w, h1, (eC y z w).1 h2⟩⟩⟩

theorem foundZ_intro (θ : Fm) (pF : Nat → E)
    (H : (∃ x, Sat R θ (ext pF x)) → ∃ x, Sat R θ (ext pF x) ∧ ∀ y, mem R y x → ¬ Sat R θ (ext pF y)) :
    Sat R (foundZ θ) pF := fun hx =>
  have e : ∀ x y, Sat R (ren (up Nat.succ) θ) (ext (ext pF x) y) ↔ Sat R θ (ext pF y) := fun _ _ =>
    (sat_ren R θ _ _).trans (sat_ext R θ (fun n => match n with
      | 0 => rfl
      | _ + 1 => rfl))
  match H hx with
  | ⟨x, h1, h2⟩ => ⟨x, h1, fun y hy ht => h2 y hy ((e x y).1 ht)⟩

end E

/-- the class of pairs: ψ(p) = ∃w (w ∈ x ∧ ∃z (p = ⟨w, z⟩ ∧ θ(w, z))), variable 1 = x -/
def psiZ (θ : Fm) : Fm := .ex (.conj (m 0 2) (.ex (.conj (ren (opσ 2 1 0) OPz) (ren (r3 1 0) θ))))

theorem l0_psiZ {θ : Fm} (h : L0 θ) : L0 (psiZ θ) :=
  ⟨l0_m 0 2, l0_ren _ OPz l0_OPz, l0_ren _ θ h⟩

section D

variable {D : Type} (R : Nat → List D → Prop) {B : Fm → Prop}

theorem psiZ_sat (θ : Fm) (v : Nat → St R) (x p : St R) :
    Sat (Rs R) (psiZ θ) (ext (ext v x) p) ↔
      ∃ a, mem (Rs R) a x ∧ ∃ z, OPs (Rs R) p a z ∧ Sat (Rs R) θ (ext (ext v z) a) :=
  have e1 : ∀ a z, Sat (Rs R) (ren (opσ 2 1 0) OPz) (ext (ext (ext (ext v x) p) a) z) ↔ OPs (Rs R) p a z :=
    fun _ _ => (sat_ren (Rs R) OPz _ _).trans (sat_ext (Rs R) OPz (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl))
  have e2 : ∀ a z, Sat (Rs R) (ren (r3 1 0) θ) (ext (ext (ext (ext v x) p) a) z) ↔
      Sat (Rs R) θ (ext (ext v z) a) :=
    fun _ _ => (sat_ren (Rs R) θ _ _).trans (sat_ext (Rs R) θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))
  ⟨fun ⟨a, ha, z, h1, h2⟩ => ⟨a, ha, z, (e1 a z).1 h1, (e2 a z).1 h2⟩,
   fun ⟨a, ha, z, h1, h2⟩ => ⟨a, ha, z, (e1 a z).2 h1, (e2 a z).2 h2⟩⟩

/-- comprehension in an arbitrary structure -/
theorem comp_gen (p : PF) (w : Nat → D) (h : Sat R (compAx p) w) :
    ∃ Y, ∀ X, R 1 [X] → (R 0 [X, Y] ↔ Sat R (emb p) (ext w X)) :=
  match h with
  | ⟨Y, hY⟩ => ⟨Y, fun X hX =>
    have e : Sat R (ren σc (emb p)) (ext (ext w Y) X) ↔ Sat R (emb p) (ext w X) :=
      (sat_ren R (emb p) σc _).trans (sat_ext R (emb p) (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl))
    ⟨fun h1 => e.1 ((hY X hX).1 h1), fun h2 => (hY X hX).2 (e.2 h2)⟩⟩

/-- comprehension for an L0 formula, read on the sets -/
theorem comp_set (hN : ModT (NBG B) R) (θ : Fm) (hl : L0 θ) (v : Nat → St R) :
    ∃ Y, ∀ s : St R, R 0 [s.1, Y] ↔ Sat (Rs R) θ (ext v s) :=
  match comp_gen R (pf θ) (fun n => (v n).1) (hN _ (.inr (.inr (.inr (.inl ⟨pf θ, rfl⟩)))) _) with
  | ⟨Y, hY⟩ => ⟨Y, fun s => (hY s.1 s.2).trans
      (rel_back R θ hl (ext (fun n => (v n).1) s.1) (ext v s) (ext_val R (fun _ => rfl) s))⟩

theorem setM (hN : ModT (NBG B) R) (w : Nat → D) {X Y : D} (h : R 0 [X, Y]) : R 1 [X] :=
  ((hN setAx (.inr (.inl rfl)) w) X).2 ⟨Y, h⟩

theorem extD_sets (hN : ModT (NBG B) R) (w : Nat → D) : ExtD (Rs R) := fun x y z hc hm =>
  (hN extAx (.inl rfl) w) x.1 y.1
    (fun U => ⟨fun h => (hc ⟨U, setM R hN w h⟩).1 h, fun h => (hc ⟨U, setM R hN w h⟩).2 h⟩) z.1 hm

/-- the sets of a model of NBG(B) form a model of ZF(B) -/
theorem sets_ZF (hB : Base B) (hpB : B pairAx) (hN : ModT (NBG B) R) : ModT (ZF B) (Rs R) := fun φ hφ v =>
  have w : Nat → D := fun n => (v n).1
  have hE : ExtD (Rs R) := extD_sets R hN w
  have hbase : ∀ β, B β → ∀ v' : Nat → St R, Sat (Rs R) β v' := fun β hb v' =>
    (rel_back R β (hB β hb).1 (fun n => (v' n).1) v' (fun _ => rfl)).1
      (hN _ (.inr (.inr (.inl ⟨β, hb, rfl⟩))) _)
  have hP : Pairing (Rs R) := pairing_of (Rs R) (hbase pairAx hpB v)
  match hφ with
  | .inl e => by
    rw [e]
    exact fun x y hc z hm => hE x y z (c2 (Rs R) hc) hm
  | .inr (.inl hb) => hbase φ hb v
  | .inr (.inr (.inl ⟨θ, hl, e⟩)) => by
    rw [e]
    exact replZ_intro (Rs R) θ v (fun x pre =>
      -- the class F of pairs ⟨a, z⟩ with a ∈ x and θ(a, z)
      match comp_set R hN (psiZ θ) (l0_psiZ hl) (ext v x) with
      | ⟨F, hF⟩ =>
        have inF : ∀ p : St R, R 0 [p.1, F] ↔
            ∃ a, mem (Rs R) a x ∧ ∃ z, OPs (Rs R) p a z ∧ Sat (Rs R) θ (ext (ext v z) a) :=
          fun p => (hF p).trans (psiZ_sat R θ v x p)
        have thC : ∀ a a' z z', Ceq (Rs R) a a' → Ceq (Rs R) z z' → Sat (Rs R) θ (ext (ext v z) a) →
            Sat (Rs R) θ (ext (ext v z') a') := fun a a' z z' ha hz ht =>
          sat_ceq (Rs R) hE θ hl (v := ext (ext v z) a) (w := ext (ext v z') a') (fun n => match n with
            | 0 => ha
            | 1 => hz
            | _ + 2 => ceq_refl (Rs R) _) ht
        have opD : ∀ (P W Z : St R), Sat R (relE OPz) (tri P.1 W.1 Z.1) ↔ OPs (Rs R) P W Z := fun P W Z =>
          rel_back R OPz l0_OPz (tri P.1 W.1 Z.1) (tri P W Z) (fun n => match n with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl
            | _ + 3 => rfl)
        have hRep := hN creplAx (.inr (.inr (.inr (.inr (.inl rfl))))) w F
          (fun W hW Z hZ Z' hZ' hc U hU =>
            match (PIN_gen R _ 2 1 3).1 hc.1, (PIN_gen R _ 2 0 3).1 hc.2 with
            | ⟨P, hP1, ho, hm⟩, ⟨P', hP1', ho', hm'⟩ =>
              match (inF ⟨P, hP1⟩).1 hm, (inF ⟨P', hP1'⟩).1 hm' with
              | ⟨a1, ha1, z1, hp1, ht1⟩, ⟨a2, _, z2, hp2, ht2⟩ =>
                have i1 := op_inj (Rs R) hP ((opD ⟨P, hP1⟩ ⟨W, hW⟩ ⟨Z, hZ⟩).1 ho) hp1
                have i2 := op_inj (Rs R) hP ((opD ⟨P', hP1'⟩ ⟨W, hW⟩ ⟨Z', hZ'⟩).1 ho') hp2
                have a21 : Ceq (Rs R) a2 a1 := ceq_trans (Rs R) (ceq_symm (Rs R) i2.1) i1.1
                have zz := pre a1 ha1 z1 z2 ht1 (thC a2 a1 z2 z2 a21 (ceq_refl (Rs R) z2) ht2)
                have c : Ceq (Rs R) ⟨Z, hZ⟩ ⟨Z', hZ'⟩ :=
                  ceq_trans (Rs R) i1.2 (ceq_trans (Rs R) zz (ceq_symm (Rs R) i2.2))
                ⟨(c ⟨U, hU⟩).1, (c ⟨U, hU⟩).2⟩)
          x.1 x.2
        match hRep with
        | ⟨Y, hY, hYi⟩ => ⟨⟨Y, hY⟩, fun z =>
          ⟨fun hz => match (hYi z.1 z.2).1 hz with
            | ⟨W, hW, hWx, hpi⟩ => match (PIN_gen R _ 0 1 4).1 hpi with
              | ⟨P, hP1, ho, hm⟩ => match (inF ⟨P, hP1⟩).1 hm with
                | ⟨a1, ha1, z1, hp1, ht1⟩ =>
                  have i1 := op_inj (Rs R) hP ((opD ⟨P, hP1⟩ ⟨W, hW⟩ z).1 ho) hp1
                  ⟨a1, ha1, thC a1 a1 z1 z (ceq_refl (Rs R) a1) (ceq_symm (Rs R) i1.2) ht1⟩,
           fun ⟨a, ha, ht⟩ => match op_ex (Rs R) hP a z with
            | ⟨p, hp⟩ => (hYi z.1 z.2).2 ⟨a.1, a.2, ha,
                (PIN_gen R _ 0 1 4).2 ⟨p.1, p.2, (opD p a z).2 hp, (inF p).2 ⟨a, ha, z, hp, ht⟩⟩⟩⟩⟩)
  | .inr (.inr (.inr ⟨θ, hl, e⟩)) => by
    rw [e]
    exact foundZ_intro (Rs R) θ v (fun ⟨x, hx⟩ =>
      match comp_set R hN θ hl v with
      | ⟨Y, hY⟩ =>
        match hN cfoundAx (.inr (.inr (.inr (.inr (.inr rfl))))) w Y ⟨x.1, x.2, (hY x).2 hx⟩ with
        | ⟨X0, h1, h2, h3⟩ => ⟨⟨X0, h1⟩, (hY ⟨X0, h1⟩).1 h2, fun y hy ht => h3 y.1 y.2 hy ((hY y).2 ht)⟩)

/-- there is a set (from infinity) -/
theorem set_ex (hiB : B infAx) (hN : ModT (NBG B) R) (w : Nat → D) : Nonempty (St R) :=
  match hN _ (.inr (.inr (.inl ⟨infAx, hiB, rfl⟩))) w with
  | ⟨X, hX, _⟩ => ⟨⟨X, hX⟩⟩

end D

/-- the easy direction: ZF(B) theorems, relativised, are NBG(B) theorems -/
theorem zf_to_nbg (K : CP.Classical') {B : Fm → Prop} (hB : Base B) (hpB : B pairAx) (hiB : B infAx)
    {φ : Fm} (hl : L0 φ) (hf : FV 0 φ) (h : PC (ZF B) [] φ) : PC (NBG B) [] (relE φ) :=
  completenessT (NBG B) K (fun _ R w hN _ =>
    match set_ex R hiB hN w with
    | ⟨s0⟩ =>
      have hs := soundnessT (ZF B) K h (St R) (Rs R) (fun _ => s0) (sets_ZF R hB hpB hN) (fun _ m => nomatch m)
      have hr := (rel_back R φ hl (fun _ => s0.1) (fun _ => s0) (fun _ => rfl)).2 hs
      (sat_agree R (relE φ) 0 (fv_rel φ 0 hf) (v := w) (w := fun _ => s0.1)
        (fun n hn => absurd hn (Nat.not_lt_zero n))).2 hr)

/-- NBG ↔ ZF on sentences of set theory -/
theorem nbg_iff_zf (K : CP.Classical') {φ : Fm} (hl : L0 φ) (hf : FV 0 φ) :
    PC (NBG B0) [] (relE φ) ↔ PC (ZF B0) [] φ :=
  ⟨nbg_zf K hl, zf_to_nbg K base_B0 (.inl rfl) (.inr (.inr (.inr rfl))) hl hf⟩

/-- NBG with choice ↔ ZFC on sentences of set theory -/
theorem nbg_iff_zfc (K : CP.Classical') {φ : Fm} (hl : L0 φ) (hf : FV 0 φ) :
    PC (NBG B1) [] (relE φ) ↔ PC (ZF B1) [] φ :=
  ⟨nbg_zfc K hl, zf_to_nbg K base_B1 (.inl (.inl rfl)) (.inl (.inr (.inr (.inr rfl)))) hl hf⟩

end NBGc

end Found

#print axioms Found.NBGc.replZ_intro
#print axioms Found.NBGc.foundZ_intro
#print axioms Found.NBGc.psiZ_sat
#print axioms Found.NBGc.comp_gen
#print axioms Found.NBGc.comp_set
#print axioms Found.NBGc.extD_sets
#print axioms Found.NBGc.sets_ZF
#print axioms Found.NBGc.set_ex
#print axioms Found.NBGc.zf_to_nbg
#print axioms Found.NBGc.nbg_iff_zf
#print axioms Found.NBGc.nbg_iff_zfc
#print axioms Found.NBGc.l0_psiZ
#print axioms Found.NBGc.setM
