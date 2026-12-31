/-
  T165 (general), part G4. found/IZ14 — Kuratowski-finite sets inside a
  model of ZF (the formula FinF of found/Ist1):
  * FinD, the meta reading of FinF, is definable; Kuratowski induction for
    definable properties;
  * the empty set is finite, adjoining one element and binary unions keep
    finiteness;
  * if a set Y contains an empty set and is closed under adjoining one
    element, every finite subset of Y belongs to Y;
  * the fine base on I = {i ∈ Y | i finite}: the sets {i ∈ I | F ⊆ i} for
    F ∈ I form a directed family of nonempty subsets of I, and every
    ultrafilter through it contains {i ∈ I | y ∈ i} for y ∈ Y.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ13
import found.Ist1

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

/-- the meta reading of FinF -/
def FinD (z : M.D) : Prop :=
  ∀ S, (∀ u, In M u S → ∀ t, In M t u → In M t z) → (∃ e, In M e S ∧ ∀ s, In M s e → False) →
    (∀ u, In M u S → ∀ t, In M t z → ∃ u', In M u' S ∧
      ∀ s, (In M s u' → In M s u ∨ CeqC M.R s t) ∧ (In M s u ∨ CeqC M.R s t → In M s u')) →
    ∃ w, In M w S ∧ CeqC M.R w z

theorem sat_FinF (v : Nat → M.D) : Sat M.R IST.FinF v ↔ FinD M (v 0) := Iff.rfl

def σ0 (i : Nat) : Nat → Nat
  | 0 => i
  | n + 1 => n + 1

theorem def_FinD (i : Nat) : Def M (fun v => FinD M (v i)) :=
  def_congr M (fun _ => Iff.rfl) (def_ren M (σ0 i) ⟨IST.FinF, IST.l0_FinF, sat_FinF M⟩)

theorem adj_exists (u t : M.D) : ∃ c, ∀ s, In M s c ↔ (In M s u ∨ Ceq M.R s t) :=
  match sing_exists M t with
  | ⟨st, hst⟩ => match union2_exists M u st with
    | ⟨c, hc⟩ => ⟨c, fun s => (hc s).trans ⟨fun h => h.elim .inl (fun h' => .inr ((hst s).1 h')),
        fun h => h.elim .inl (fun e => .inr ((hst s).2 e))⟩⟩

theorem empty_exists : ∃ e, ∀ s, ¬ In M s e :=
  match sep M (def_false M) (fun _ => M.d0) M.d0 with
  | ⟨e, he⟩ => ⟨e, fun s hs => ((he s).1 hs).2⟩

theorem empty_ceq {e e' : M.D} (h : ∀ s, ¬ In M s e) (h' : ∀ s, ¬ In M s e') : Ceq M.R e e' :=
  fun s => ⟨fun m => (h s m).elim, fun m => (h' s m).elim⟩

/-- Kuratowski induction -/
theorem kur_ind {P : (Nat → M.D) → Prop} (hP : Def M P) (v : Nat → M.D) {z : M.D} (hz : FinD M z)
    (h0 : ∀ e, (∀ s, ¬ In M s e) → P (ext v e))
    (hs : ∀ u t u', SubS M u z → In M t z → P (ext v u) → (∀ s, In M s u' ↔ In M s u ∨ Ceq M.R s t) →
      P (ext v u')) : P (ext v z) :=
  match power_ex M z with
  | ⟨Pz, hPz⟩ => match sep M hP v Pz with
    | ⟨S, hS⟩ =>
      match hz S (fun u hu => (hPz u).1 ((hS u).1 hu).1)
          (match sep M (def_false M) (fun _ => M.d0) z with
            | ⟨e, he⟩ => ⟨e, (hS e).2 ⟨(hPz e).2 (fun s hs => ((he s).1 hs).1),
                h0 e (fun s hs => ((he s).1 hs).2)⟩, fun s hs => ((he s).1 hs).2⟩)
          (fun u hu t ht => match adj_exists M u t with
            | ⟨u', hu'⟩ =>
              have hsub : SubS M u z := (hPz u).1 ((hS u).1 hu).1
              ⟨u', (hS u').2 ⟨(hPz u').2 (fun s hs => ((hu' s).1 hs).elim (hsub s)
                  (fun e => mem_ceq_l M (ceq_symm M.R e) ht)),
                hs u t u' hsub ht ((hS u).1 hu).2 hu'⟩,
               fun s => ⟨fun m => ((hu' s).1 m).elim .inl (fun e => .inr (c1 M.R e)),
                 fun m => (hu' s).2 (m.elim .inl (fun e => .inr (c2 M.R e)))⟩⟩) with
      | ⟨w, hw, e⟩ => def_resp M hP (v := ext v w) (w := ext v z) (ceq_ext0 M v (c2 M.R e)) ((hS w).1 hw).2

theorem fin_resp {z z' : M.D} (e : Ceq M.R z z') (h : FinD M z) : FinD M z' :=
  def_resp M (def_FinD M 0) (v := fun _ => z) (w := fun _ => z') (fun _ => e) h

theorem fin_empty {e : M.D} (he : ∀ s, ¬ In M s e) : FinD M e := fun _ _ ⟨e', h1, h2⟩ _ =>
  ⟨e', h1, c1 M.R (empty_ceq M h2 he)⟩

theorem fin_adj {u t u' : M.D} (hu : FinD M u) (hu' : ∀ s, In M s u' ↔ In M s u ∨ Ceq M.R s t) : FinD M u' :=
  fun S _ h2 h3 =>
  have step : ∀ w x, In M w S → In M x u' → ∃ w', In M w' S ∧ ∀ s, In M s w' ↔ In M s w ∨ Ceq M.R s x :=
    fun w x hw hx => match h3 w hw x hx with
    | ⟨w', hw', sp⟩ => ⟨w', hw', fun s => ⟨fun m => ((sp s).1 m).elim .inl (fun e => .inr (c2 M.R e)),
        fun m => (sp s).2 (m.elim .inl (fun e => .inr (c1 M.R e)))⟩⟩
  have IH : ∃ w, In M w S ∧ Ceq M.R w u :=
    kur_ind M (P := fun v => ∃ w, In M w (v 1) ∧ Ceq M.R w (v 0))
      (def_ex M (def_and M (def_mem M 0 2) (def_ceq M 0 1))) (fun _ => S) hu
      (fun _ he => match h2 with
        | ⟨e', h1', h2'⟩ => ⟨e', h1', empty_ceq M h2' he⟩)
      (fun _ x _ _ hx ⟨w, hw, ew⟩ hv' => match step w x hw ((hu' x).2 (.inl hx)) with
        | ⟨w', hw', sp⟩ => ⟨w', hw', fun s => (sp s).trans ((or_congr_left' (ew s)).trans (hv' s).symm)⟩)
  match IH with
  | ⟨w, hw, ew⟩ => match step w t hw ((hu' t).2 (.inr (ceq_refl M.R t))) with
    | ⟨w', hw', sp⟩ => ⟨w', hw', c1 M.R (fun s => (sp s).trans ((or_congr_left' (ew s)).trans (hu' s).symm))⟩
where
  or_congr_left' {a b c : Prop} (h : a ↔ b) : a ∨ c ↔ b ∨ c :=
    ⟨fun x => x.elim (fun y => .inl (h.1 y)) .inr, fun x => x.elim (fun y => .inl (h.2 y)) .inr⟩

theorem fin_union {a b c : M.D} (ha : FinD M a) (hb : FinD M b) (hc : ∀ s, In M s c ↔ In M s a ∨ In M s b) :
    FinD M c :=
  kur_ind M (P := fun u => ∀ c, (∀ s, In M s c ↔ In M s (u 1) ∨ In M s (u 0)) → FinD M c)
    (def_all M (def_imp M (def_all M (def_iff M (def_mem M 0 1) (def_or M (def_mem M 0 3) (def_mem M 0 2))))
      (def_FinD M 0))) (fun _ => a) hb
    (fun _ he _ hc => fin_resp M (fun s => ⟨fun m => (hc s).2 (.inl m),
        fun m => ((hc s).1 m).elim id (fun m' => (he s m').elim)⟩) ha)
    (fun u _ _ _ _ ih hu' _ hc => match union2_exists M a u with
      | ⟨c0, hc0⟩ => fin_adj M (ih c0 hc0) (fun s => (hc s).trans
          ⟨fun h => h.elim (fun m => .inl ((hc0 s).2 (.inl m)))
              (fun m => ((hu' s).1 m).elim (fun m' => .inl ((hc0 s).2 (.inr m'))) .inr),
           fun h => h.elim (fun m => ((hc0 s).1 m).elim .inl (fun m' => .inr ((hu' s).2 (.inl m'))))
              (fun e => .inr ((hu' s).2 (.inr e)))⟩))
    c hc

/-- finite subsets of a set closed under adjoining belong to it -/
theorem fin_in {Y : M.D} (hE : ∃ e, In M e Y ∧ ∀ s, ¬ In M s e)
    (hA : ∀ u t, In M u Y → In M t Y → ∃ c, In M c Y ∧ ∀ s, In M s c ↔ In M s u ∨ Ceq M.R s t)
    {z : M.D} (hz : FinD M z) (hs : SubS M z Y) : In M z Y :=
  kur_ind M (P := fun u => SubS M (u 0) (u 1) → In M (u 0) (u 1))
    (def_imp M (def_SubS M 0 1) (def_mem M 0 1)) (fun _ => Y) hz
    (fun _ he _ => match hE with
      | ⟨_, he', hne⟩ => mem_ceq_l M (empty_ceq M hne he) he')
    (fun u t _ _ ht ih hu' hsub' =>
      have hsu : SubS M u Y := fun s m => hsub' s ((hu' s).2 (.inl m))
      match hA u t (ih hsu) (hs t ht) with
      | ⟨_, hc, hcs⟩ => mem_ceq_l M (fun s => (hcs s).trans (hu' s).symm) hc) hs

/-! ## the fine base -/

section F

variable {Y I F0 : M.D}

theorem fine_base (hT : ∀ x y, In M y Y → In M x y → In M x Y) (hE : ∃ e, In M e Y ∧ ∀ s, ¬ In M s e)
    (hA : ∀ u t, In M u Y → In M t Y → ∃ c, In M c Y ∧ ∀ s, In M s c ↔ In M s u ∨ Ceq M.R s t)
    (hI : ∀ i, In M i I ↔ In M i Y ∧ FinD M i)
    (hF0 : ∀ A, In M A F0 ↔ SubS M A I ∧ ∃ F, In M F I ∧ ∀ i, In M i A ↔ In M i I ∧ SubS M F i) :
    Base M I F0 :=
  have xF : ∀ F, In M F I → ∃ A, In M A F0 ∧ ∀ i, In M i A ↔ In M i I ∧ SubS M F i := fun F hF =>
    match sep M (def_SubS M 1 0) (fun _ => F) I with
    | ⟨A, hA'⟩ => ⟨A, (hF0 A).2 ⟨fun i hi => ((hA' i).1 hi).1, F, hF, hA'⟩, hA'⟩
  ⟨fun A hA' => ((hF0 A).1 hA').1,
   match hE with
   | ⟨e, he, hne⟩ => match xF e ((hI e).2 ⟨he, fin_empty M hne⟩) with
     | ⟨A, hA', _⟩ => ⟨A, hA'⟩,
   fun A B hA' hB' => match (hF0 A).1 hA', (hF0 B).1 hB' with
    | ⟨_, F, hF, sA⟩, ⟨_, F', hF', sB⟩ => match union2_exists M F F' with
      | ⟨G, hG⟩ =>
        have hGI : In M G I := (hI G).2 ⟨fin_in M hE hA (fin_union M ((hI F).1 hF).2 ((hI F').1 hF').2 hG)
            (fun s m => ((hG s).1 m).elim (fun m' => hT s F ((hI F).1 hF).1 m')
              (fun m' => hT s F' ((hI F').1 hF').1 m')),
          fin_union M ((hI F).1 hF).2 ((hI F').1 hF').2 hG⟩
        match xF G hGI with
        | ⟨C, hC, sC⟩ => ⟨C, hC,
            fun i hi => (sA i).2 ⟨((sC i).1 hi).1, fun s m => ((sC i).1 hi).2 s ((hG s).2 (.inl m))⟩,
            fun i hi => (sB i).2 ⟨((sC i).1 hi).1, fun s m => ((sC i).1 hi).2 s ((hG s).2 (.inr m))⟩⟩,
   fun A hA' => match (hF0 A).1 hA' with
    | ⟨_, F, hF, sA⟩ => ⟨F, (sA F).2 ⟨hF, fun _ m => m⟩⟩⟩

/-- an ultrafilter through the fine base is fine -/
theorem fine_mem (hE : ∃ e, In M e Y ∧ ∀ s, ¬ In M s e)
    (hA : ∀ u t, In M u Y → In M t Y → ∃ c, In M c Y ∧ ∀ s, In M s c ↔ In M s u ∨ Ceq M.R s t)
    (hI : ∀ i, In M i I ↔ In M i Y ∧ FinD M i)
    (hF0 : ∀ A, In M A F0 ↔ SubS M A I ∧ ∃ F, In M F I ∧ ∀ i, In M i A ↔ In M i I ∧ SubS M F i)
    {U : M.D} (hU : PF M I F0 U) {y A : M.D} (hy : In M y Y) (hA' : ∀ i, In M i A ↔ In M i I ∧ In M y i) :
    In M A U :=
  match hE with
  | ⟨e, he, hne⟩ => match hA e y he hy with
    | ⟨sy, hsy, sp⟩ =>
      have hsyI : In M sy I := (hI sy).2 ⟨hsy, fin_adj M (fin_empty M hne) sp⟩
      match sep M (def_SubS M 1 0) (fun _ => sy) I with
      | ⟨X, hX⟩ =>
        have hXF : In M X F0 := (hF0 X).2 ⟨fun i hi => ((hX i).1 hi).1, sy, hsyI, hX⟩
        hU.2.2.2.1 X A (hU.2.1 X hXF) (fun i hi => ((hA' i).1 hi).1)
          (fun i hi => (hA' i).2 ⟨((hX i).1 hi).1, ((hX i).1 hi).2 y ((sp y).2 (.inr (ceq_refl M.R y)))⟩)

end F

end IZ

end Found

#print axioms Found.IZ.def_FinD
#print axioms Found.IZ.kur_ind
#print axioms Found.IZ.fin_adj
#print axioms Found.IZ.fin_union
#print axioms Found.IZ.fin_in
#print axioms Found.IZ.fine_base
#print axioms Found.IZ.fine_mem
#print axioms Found.IZ.sat_FinF
#print axioms Found.IZ.adj_exists
#print axioms Found.IZ.empty_exists
#print axioms Found.IZ.empty_ceq
#print axioms Found.IZ.fin_resp
#print axioms Found.IZ.fin_empty
