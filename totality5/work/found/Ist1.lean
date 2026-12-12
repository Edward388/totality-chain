/-
  T165, IST, part 1. found/Ist1 — Nelson's internal set theory as a
  first-order theory in ∈ (symbol 0) and st (symbol 1):
  * Kuratowski finiteness as an L0 formula FinF(z): z belongs (up to
    coextension) to every family of subsets of z that contains ∅ and is
    closed under adjoining one element of z;
  * in Aczel's universe V.{0}: FinF(z) holds iff z is list-finite (its
    members are, up to bisimilarity, the entries of a list);
  * IST: the axioms of ZFC (internal, found/NbgZ6 B1), transfer (for
    internal θ with standard parameters: ∀ˢᵗx θ → ∀x θ), idealization (for
    internal B with standard parameters:
    ∀ˢᵗ fin z ∃x ∀y∈z B(x,y) ↔ ∃x ∀ˢᵗy B(x,y)), standardization (for every
    formula Φ with standard parameters: ∀ˢᵗx ∃ˢᵗy ∀ˢᵗz (z∈y ↔ z∈x ∧ Φ)).

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (separation by list-finiteness).
-/
import found.ZFV
import found.Ack2

namespace Found

namespace IST

open WF FO FOCT NBGc RF AK

/-! ## Kuratowski finiteness -/

def finA1 : Fm := .all (.imp (m 0 1) (.all (.imp (m 0 1) (m 0 3))))
def finA2 : Fm := .ex (.conj (m 0 1) (.all (.imp (m 0 1) .bot)))
def finA3 : Fm := .all (.imp (m 0 1) (.all (.imp (m 0 3) (.ex (.conj (m 0 3)
  (.all (iffF (m 0 1) (.disj (m 0 3) (EqF 0 2)))))))))
def finA4 : Fm := .ex (.conj (m 0 1) (EqF 0 2))

/-- FinF(z), z = variable 0 -/
def FinF : Fm := .all (.imp finA1 (.imp finA2 (.imp finA3 finA4)))

/-- list-finite: the members are, up to bisimilarity, the entries of a list -/
def LFin (c : V.{0}) : Prop := ∃ l : List V.{0}, ∀ s, Mem s c ↔ ∃ t, t ∈ l ∧ Eq' s t

theorem lfin_resp : ∀ x y : V.{0}, Eq' x y → LFin x → LFin y := fun _ _ e ⟨l, h⟩ =>
  ⟨l, fun s => ⟨fun m => (h s).1 (mem_resp_right m (eq_symm _ _ e)), fun hs => mem_resp_right ((h s).2 hs) e⟩⟩

/-- adjoining one element -/
def adj (u t : V.{0}) : V.{0} := .sup (Option u.I) (fun o => match o with | none => t | some i => u.f i)

theorem mem_adj (u t s : V.{0}) : Mem s (adj u t) ↔ Mem s u ∨ Eq' s t :=
  ⟨fun ⟨o, e⟩ => match o, e with
    | none, e => .inr e
    | some i, e => .inl ⟨i, e⟩,
   fun h => h.elim (fun ⟨i, e⟩ => ⟨some i, e⟩) (fun e => ⟨none, e⟩)⟩

theorem lfin_V {c : V.{0}} (h : LFin c) (v : Nat → V.{0}) : Sat RV FinF (ext v c) := by
  intro S hA1 hA2 hA3
  match h with
  | ⟨l, hl⟩ =>
    -- every list of members of c is (up to bisimilarity) an element of S
    have build : ∀ l' : List V.{0}, (∀ t, t ∈ l' → Mem t c) →
        ∃ u, Mem u S ∧ ∀ s, Mem s u ↔ ∃ t, t ∈ l' ∧ Eq' s t := fun l' => by
      induction l' with
      | nil =>
        intro _
        match hA2 with
        | ⟨e, he, hne⟩ => exact ⟨e, he, fun s => ⟨fun m => (hne s m).elim, fun ⟨_, m, _⟩ => nomatch m⟩⟩
      | cons t l' ih =>
        intro ht
        match ih (fun t' m => ht t' (.tail _ m)) with
        | ⟨u, hu, hmem⟩ => match hA3 u hu t (ht t (.head _)) with
          | ⟨u', hu', hu'm⟩ => exact ⟨u', hu', fun s =>
            ⟨fun m => ((hu'm s).1 m).elim (fun ms => match (hmem s).1 ms with
                | ⟨t', ht', e⟩ => ⟨t', .tail _ ht', e⟩)
                (fun e => ⟨t, .head _, ceqC_iff.1 e⟩),
             fun ⟨t', m, e⟩ => (hu'm s).2 (by
                cases m with
                | head => exact .inr (ceqC_iff.2 e)
                | tail _ m' => exact .inl ((hmem s).2 ⟨t', m', e⟩))⟩⟩
    match build l (fun t m => (hl t).2 ⟨t, m, eq_refl _⟩) with
    | ⟨u, hu, hmem⟩ => exact ⟨u, hu, ceqC_iff.2 (extensionality u c (fun s =>
        ⟨fun m => (hl s).2 ((hmem s).1 m), fun m => (hmem s).2 ((hl s).1 m)⟩))⟩

theorem V_lfin {c : V.{0}} (v : Nat → V.{0}) (h : Sat RV FinF (ext v c)) : LFin c :=
  let S := IZF.sep (IZF.power c) LFin
  have hS : ∀ u, Mem u S ↔ (∀ s, Mem s u → Mem s c) ∧ LFin u := fun u =>
    (IZF.sep_spec (IZF.power c) LFin lfin_resp u).trans
      ⟨fun ⟨h1, h2⟩ => ⟨(IZF.power_spec c u).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(IZF.power_spec c u).2 h1, h2⟩⟩
  match h S (fun u hu s hs => ((hS u).1 hu).1 s hs)
      ⟨IZF.empty, (hS _).2 ⟨fun s hs => (IZF.empty_spec s hs).elim, [], fun s =>
        ⟨fun hs => (IZF.empty_spec s hs).elim, fun ⟨_, m, _⟩ => nomatch m⟩⟩, fun s hs => IZF.empty_spec s hs⟩
      (fun u hu t ht => match (hS u).1 hu with
        | ⟨hsub, l, hl⟩ => ⟨adj u t, (hS _).2 ⟨fun s hs => ((mem_adj u t s).1 hs).elim (hsub s)
              (fun e => mem_resp_left (eq_symm _ _ e) ht),
            t :: l, fun s => ⟨fun hs => ((mem_adj u t s).1 hs).elim
                (fun m => match (hl s).1 m with | ⟨t', ht', e⟩ => ⟨t', .tail _ ht', e⟩)
                (fun e => ⟨t, .head _, e⟩),
              fun ⟨t', m, e⟩ => (mem_adj u t s).2 (by
                cases m with
                | head => exact .inr e
                | tail _ m' => exact .inl ((hl s).2 ⟨t', m', e⟩))⟩⟩,
          fun s => ⟨fun hs => ((mem_adj u t s).1 hs).elim .inl (fun e => .inr (ceqC_iff.2 e)),
            fun hs => (mem_adj u t s).2 (hs.elim .inl (fun e => .inr (ceqC_iff.1 e)))⟩⟩) with
  | ⟨w, hw, e⟩ => lfin_resp w c (ceqC_iff.1 e) ((hS w).1 hw).2

/-! ## the axioms of IST -/

/-- transfer for θ(x, p₀ … p_{k−1}) -/
def transAx (θ : Fm) (k : Nat) : Fm := guardImp k (.imp (.all (.imp (Mv 0) θ)) (.all θ))

/-- idealization for B(y, x, p₀ … p_{k−1}) (variable 0 = y, 1 = x) -/
def idealAx (B : Fm) (k : Nat) : Fm :=
  guardImp k (iffF
    (.all (.imp (Mv 0) (.imp FinF (.ex (.all (.imp (m 0 2) (ren (up (up Nat.succ)) B)))))))
    (.ex (.all (.imp (Mv 0) B))))

def ρ2 : Nat → Nat
  | 0 => 0
  | n + 1 => n + 3

/-- standardization for Φ(z, p₀ … p_{k−1}) -/
def stdAx (Φ : Fm) (k : Nat) : Fm :=
  guardImp k (.all (.imp (Mv 0) (.ex (.conj (Mv 0) (.all (.imp (Mv 0) (iffF (m 0 1) (.conj (m 0 2) (ren ρ2 Φ)))))))))

inductive Ist : Fm → Prop where
  | zf {φ : Fm} : ZF B1 φ → Ist φ
  | tr (θ : Fm) (k : Nat) : L0 θ → FV (k + 1) θ → Ist (transAx θ k)
  | id (B : Fm) (k : Nat) : L0 B → FV (k + 2) B → Ist (idealAx B k)
  | std (Φ : Fm) (k : Nat) : FV (k + 1) Φ → Ist (stdAx Φ k)

theorem l0_FinF : L0 FinF := l0B_ok FinF rfl

end IST

end Found

#print axioms Found.IST.lfin_resp
#print axioms Found.IST.mem_adj
#print axioms Found.IST.lfin_V
#print axioms Found.IST.V_lfin
#print axioms Found.IST.l0_FinF
