/-
  T165 (general), part G5c. found/IZ17 — the internal ultrapower and Łoś's
  theorem inside a model of ZFC. For an ultrafilter U on I (a set of the
  model) and a nonempty set Y, the structure on the functions I → Y with
  f ∈ g iff f(i) ∈ g(i) for U-almost all i satisfies an L0 formula iff the
  pointwise structures do for U-almost all i (found/IZ16 turns these into
  Y at the values). The quantifier steps choose a witness function with
  found/IZ16's choice_fam.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ16

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

/-- for U-almost all i -/
def AEU (U : M.D) (P : M.D → Prop) : Prop := ∃ A, In M A U ∧ ∀ i, In M i A → P i

/-- satisfaction in the pointwise structure at i -/
def PSi (I Y i : M.D) (φ : Fm) (fs : Nat → M.D) : Prop :=
  SatG (RI (Ept M i) (fun _ => False)) (FnY M I Y) φ fs

/-- the ultrapower membership and standardness -/
def EU (U f g : M.D) : Prop := AEU M U (fun i => Ept M i f g)

def STU (U Y f : M.D) : Prop := ∃ y, In M y Y ∧ AEU M U (fun i => ∀ a, InG M f i a → Ceq M.R a y)

def ρ3 (ii Ii Yi : Nat) (σ : Nat → Nat) : Nat → Nat
  | 0 => ii
  | 1 => Ii
  | 2 => Yi
  | n + 3 => σ n

theorem def_PSG' (φ : Fm) (ii Ii Yi : Nat) (σ : Nat → Nat) :
    Def M (fun u => PSi M (u Ii) (u Yi) (u ii) φ (fun n => u (σ n))) :=
  def_congr M (fun _ => Iff.rfl) (def_ren M (ρ3 ii Ii Yi σ) (def_PSG M φ (fun n => n + 3) 0))

def σx (k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => m + 3 + k + 1

theorem def_PSx (φ : Fm) (ii Ii Yi k : Nat) :
    Def M (fun u => PSi M (u Ii) (u Yi) (u ii) φ (ext (fun n => u (n + 3 + k + 1)) (u 0))) :=
  def_congr M (fun u => satG_ext _ _ φ (v := fun n => u (σx k n)) (w := ext (fun n => u (n + 3 + k + 1)) (u 0))
      (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl))
    (def_PSG' M φ ii Ii Yi (σx k))

/-- pointwise satisfaction only depends on the values at i -/
theorem pt_local {I Y i : M.D} (hi : In M i I) : (φ : Fm) → L0 φ → (fs gs : Nat → M.D) →
    (∀ n, FnY M I Y (fs n)) → (∀ n, FnY M I Y (gs n)) →
    (∀ n x y, InG M (fs n) i x → InG M (gs n) i y → Ceq M.R x y) → (PSi M I Y i φ fs ↔ PSi M I Y i φ gs)
  | .atom r l, hl, fs, gs, hf, hg, ag => by
    match r, l, hl with
    | 0, [a, b], _ =>
      exact ⟨fun h a' b' ha hb => match (hf a).1 i hi, (hf b).1 i hi with
          | ⟨x, _, hx⟩, ⟨y, _, hy⟩ => mem_ceq_r M (ag b y b' hy hb) (mem_ceq_l M (ag a x a' hx ha) (h x y hx hy)),
        fun h a' b' ha hb => match (hg a).1 i hi, (hg b).1 i hi with
          | ⟨x, _, hx⟩, ⟨y, _, hy⟩ => mem_ceq_r M (ceq_symm M.R (ag b b' y hb hy))
              (mem_ceq_l M (ceq_symm M.R (ag a a' x ha hx)) (h x y hx hy))⟩
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .conj a b, hl, fs, gs, hf, hg, ag => ⟨fun ⟨x, y⟩ => ⟨(pt_local hi a hl.1 fs gs hf hg ag).1 x, (pt_local hi b hl.2 fs gs hf hg ag).1 y⟩,
      fun ⟨x, y⟩ => ⟨(pt_local hi a hl.1 fs gs hf hg ag).2 x, (pt_local hi b hl.2 fs gs hf hg ag).2 y⟩⟩
  | .disj a b, hl, fs, gs, hf, hg, ag => ⟨fun x => x.elim (fun x => .inl ((pt_local hi a hl.1 fs gs hf hg ag).1 x))
        (fun y => .inr ((pt_local hi b hl.2 fs gs hf hg ag).1 y)),
      fun x => x.elim (fun x => .inl ((pt_local hi a hl.1 fs gs hf hg ag).2 x))
        (fun y => .inr ((pt_local hi b hl.2 fs gs hf hg ag).2 y))⟩
  | .imp a b, hl, fs, gs, hf, hg, ag => ⟨fun f x => (pt_local hi b hl.2 fs gs hf hg ag).1 (f ((pt_local hi a hl.1 fs gs hf hg ag).2 x)),
      fun f x => (pt_local hi b hl.2 fs gs hf hg ag).2 (f ((pt_local hi a hl.1 fs gs hf hg ag).1 x))⟩
  | .all a, hl, fs, gs, hf, hg, ag =>
    have h' : ∀ g, FnY M I Y g → (PSi M I Y i a (ext fs g) ↔ PSi M I Y i a (ext gs g)) := fun g hgg =>
      pt_local hi a hl (ext fs g) (ext gs g) (fun n => match n with
          | 0 => hgg
          | n + 1 => hf n) (fun n => match n with
          | 0 => hgg
          | n + 1 => hg n) (fun n => match n with
          | 0 => fun x y h1 h2 => hgg.2 i x y hi h1 h2
          | n + 1 => ag n)
    ⟨fun f g hgg => (h' g hgg).1 (f g hgg), fun f g hgg => (h' g hgg).2 (f g hgg)⟩
  | .ex a, hl, fs, gs, hf, hg, ag =>
    have h' : ∀ g, FnY M I Y g → (PSi M I Y i a (ext fs g) ↔ PSi M I Y i a (ext gs g)) := fun g hgg =>
      pt_local hi a hl (ext fs g) (ext gs g) (fun n => match n with
          | 0 => hgg
          | n + 1 => hf n) (fun n => match n with
          | 0 => hgg
          | n + 1 => hg n) (fun n => match n with
          | 0 => fun x y h1 h2 => hgg.2 i x y hi h1 h2
          | n + 1 => ag n)
    ⟨fun ⟨g, hgg, s⟩ => ⟨g, hgg, (h' g hgg).1 s⟩, fun ⟨g, hgg, s⟩ => ⟨g, hgg, (h' g hgg).2 s⟩⟩

/-! ## the witness relations -/

def Pex (φ : Fm) (τ : Nat → M.D) (i x : M.D) : Prop :=
  In M i (τ 0) → ∃ g, FnY M (τ 1) (τ 2) g ∧ InG M g i x ∧ PSi M (τ 1) (τ 2) i φ (ext (fun n => τ (n + 3)) g)

def Pall (φ : Fm) (τ : Nat → M.D) (i x : M.D) : Prop :=
  In M i (τ 0) → ∃ g, FnY M (τ 1) (τ 2) g ∧ InG M g i x ∧ ¬ PSi M (τ 1) (τ 2) i φ (ext (fun n => τ (n + 3)) g)

theorem def_Pex (φ : Fm) (a b k : Nat) : Def M (fun u => Pex M φ (fun n => u (n + k)) (u a) (u b)) :=
  def_congr M (fun _ => Iff.rfl) (def_imp M (def_mem M a (0 + k)) (def_ex M (def_and M
    (def_FnY M (1 + k + 1) (2 + k + 1) 0) (def_and M (def_InG M 0 (a + 1) (b + 1))
      (def_PSx M φ (a + 1) (1 + k + 1) (2 + k + 1) k)))))

theorem def_Pall (φ : Fm) (a b k : Nat) : Def M (fun u => Pall M φ (fun n => u (n + k)) (u a) (u b)) :=
  def_congr M (fun _ => Iff.rfl) (def_imp M (def_mem M a (0 + k)) (def_ex M (def_and M
    (def_FnY M (1 + k + 1) (2 + k + 1) 0) (def_and M (def_InG M 0 (a + 1) (b + 1))
      (def_not M (def_PSx M φ (a + 1) (1 + k + 1) (2 + k + 1) k))))))

def vecW (A I Y : M.D) (fs : Nat → M.D) : Nat → M.D
  | 0 => A
  | 1 => I
  | 2 => Y
  | n + 3 => fs n

def vecIY (I Y : M.D) (fs : Nat → M.D) : Nat → M.D
  | 0 => I
  | 1 => Y
  | n + 2 => fs n

/-! ## Łoś -/

section L

variable {I Y U F0 : M.D} (K : CP.Classical') (hac : ACsem M) (hU : PF M I F0 U)
  (hult : ∀ S C, SubS M S I → (∀ t, In M t C ↔ In M t I ∧ ¬ In M t S) → In M S U ∨ In M C U)
  (hY : ∃ y, In M y Y)

theorem xset (φ : Fm) (fs : Nat → M.D) : ∃ X, ∀ i, In M i X ↔ In M i I ∧ PSi M I Y i φ fs :=
  match sep M (def_PSG' M φ 0 1 2 (fun n => n + 3)) (vecIY M I Y fs) I with
  | ⟨X, hX⟩ => ⟨X, hX⟩

include hU in
theorem aeu_mono {P Q : M.D → Prop} (h : AEU M U P) (hq : ∀ i, In M i I → P i → Q i) : AEU M U Q :=
  match h with
  | ⟨A, hA, hP⟩ => ⟨A, hA, fun i hi => hq i (hU.1 A hA i hi) (hP i hi)⟩

include hU in
theorem aeu_and {P Q : M.D → Prop} (h1 : AEU M U P) (h2 : AEU M U Q) : AEU M U (fun i => P i ∧ Q i) :=
  match h1, h2 with
  | ⟨A, hA, hP⟩, ⟨B, hB, hQ⟩ => match inter_ex M A B with
    | ⟨C, hC⟩ => ⟨C, hU.2.2.1 A B C hA hB hC, fun i hi => ⟨hP i ((hC i).1 hi).1, hQ i ((hC i).1 hi).2⟩⟩

include hU in
theorem aeu_false {P : M.D → Prop} (h : AEU M U P) (hn : ∀ i, In M i I → P i → False) : False :=
  match h with
  | ⟨A, hA, hP⟩ => match hU.2.2.2.2 A hA with
    | ⟨i, hi⟩ => hn i (hU.1 A hA i hi) (hP i hi)

include hult in
theorem aeu_not (φ : Fm) (fs : Nat → M.D) (h : ¬ AEU M U (fun i => PSi M I Y i φ fs)) :
    AEU M U (fun i => ¬ PSi M I Y i φ fs) :=
  match xset M (I := I) (Y := Y) φ fs with
  | ⟨X, hX⟩ => match sep M (def_not M (def_mem M 0 1)) (fun _ => X) I with
    | ⟨C, hC⟩ => (hult X C (fun t ht => ((hX t).1 ht).1) (fun t => hC t)).elim
      (fun hXU => (h ⟨X, hXU, fun i hi => ((hX i).1 hi).2⟩).elim)
      (fun hCU => ⟨C, hCU, fun i hi hp => ((hC i).1 hi).2 ((hX i).2 ⟨((hC i).1 hi).1, hp⟩)⟩)

include K hac hU hult hY in
theorem los : (φ : Fm) → L0 φ → (fs : Nat → M.D) → (∀ n, FnY M I Y (fs n)) →
    (SatG (RI (EU M U) (STU M U Y)) (FnY M I Y) φ fs ↔ AEU M U (fun i => PSi M I Y i φ fs))
  | .atom r l, hl, fs, _ => by
    match r, l, hl with
    | 0, [_, _], _ => exact Iff.rfl
  | .bot, _, _, _ => ⟨fun h => h.elim, fun h => aeu_false M hU h (fun _ _ x => x)⟩
  | .conj a b, hl, fs, hf => ⟨fun ⟨x, y⟩ => aeu_and M hU ((los a hl.1 fs hf).1 x) ((los b hl.2 fs hf).1 y),
      fun h => ⟨(los a hl.1 fs hf).2 (aeu_mono M hU h (fun _ _ p => p.1)), (los b hl.2 fs hf).2 (aeu_mono M hU h (fun _ _ p => p.2))⟩⟩
  | .disj a b, hl, fs, hf => ⟨fun h => h.elim (fun x => aeu_mono M hU ((los a hl.1 fs hf).1 x) (fun _ _ p => .inl p))
        (fun y => aeu_mono M hU ((los b hl.2 fs hf).1 y) (fun _ _ p => .inr p)),
      fun h => (K.lem (AEU M U (fun i => PSi M I Y i a fs))).elim (fun x => .inl ((los a hl.1 fs hf).2 x))
        (fun hn => .inr ((los b hl.2 fs hf).2 (aeu_mono M hU (aeu_and M hU h (aeu_not M hult a fs hn))
          (fun _ _ p => p.1.elim (fun q => (p.2 q).elim) id))))⟩
  | .imp a b, hl, fs, hf => ⟨fun h => (K.lem (AEU M U (fun i => PSi M I Y i a fs))).elim
        (fun x => aeu_mono M hU ((los b hl.2 fs hf).1 (h ((los a hl.1 fs hf).2 x))) (fun _ _ p _ => p))
        (fun hn => aeu_mono M hU (aeu_not M hult a fs hn) (fun _ _ p q => (p q).elim)),
      fun h x => (los b hl.2 fs hf).2 (aeu_mono M hU (aeu_and M hU h ((los a hl.1 fs hf).1 x)) (fun _ _ p => p.1 p.2))⟩
  | .all a, hl, fs, hf =>
    ⟨fun H => CP.dne K _ (fun hn =>
      match aeu_not M hult (.all a) fs hn with
      | ⟨B, hB, hnB⟩ =>
        match choice_fam M (Pall M a) (def_Pall M a) K hac (vecW M B I Y fs) I Y (fun i hi =>
            (K.lem (In M i B)).elim
              (fun hiB => CP.dne K _ (fun hno => hnB i hiB (fun g hg => CP.dne K _ (fun hng =>
                match hg.1 i hi with
                | ⟨x, hx, hgx⟩ => hno ⟨x, hx, fun _ => ⟨g, hg, hgx, hng⟩⟩))))
              (fun hniB => match hY with
                | ⟨y, hy⟩ => ⟨y, hy, fun h' => (hniB h').elim⟩)) with
        | ⟨f, hfF, hfP⟩ =>
          have hext : ∀ n, FnY M I Y (ext fs f n) := fun n => match n with
            | 0 => hfF
            | n + 1 => hf n
          aeu_false M hU (aeu_and M hU ((los a hl (ext fs f) hext).1 (H f hfF)) ⟨B, hB, fun i hi => hi⟩)
            (fun i hiI ⟨hp, hiB⟩ => match hfF.1 i hiI with
              | ⟨x, _, hfx⟩ => match hfP i x hiI hfx hiB with
                | ⟨g, hg, hgx, hng⟩ => hng ((pt_local M hiI a hl (ext fs f) (ext fs g) hext (fun n => match n with
                    | 0 => hg
                    | n + 1 => hf n) (fun n => match n with
                    | 0 => fun x' y' h1 h2 => ceq_trans M.R (hfF.2 i x' x hiI h1 hfx) (hg.2 i x y' hiI hgx h2)
                    | n + 1 => fun x' y' h1 h2 => (hf n).2 i x' y' hiI h1 h2)).1 hp))),
     fun h g hg => (los a hl (ext fs g) (fun n => match n with
        | 0 => hg
        | n + 1 => hf n)).2 (aeu_mono M hU h (fun _ _ p => p g hg))⟩
  | .ex a, hl, fs, hf =>
    ⟨fun ⟨g, hg, s⟩ => aeu_mono M hU ((los a hl (ext fs g) (fun n => match n with
        | 0 => hg
        | n + 1 => hf n)).1 s) (fun _ _ p => ⟨g, hg, p⟩),
     fun ⟨A, hA, hAP⟩ =>
      match choice_fam M (Pex M a) (def_Pex M a) K hac (vecW M A I Y fs) I Y (fun i hi =>
          (K.lem (In M i A)).elim
            (fun hiA => match hAP i hiA with
              | ⟨g, hg, s⟩ => match hg.1 i hi with
                | ⟨x, hx, hgx⟩ => ⟨x, hx, fun _ => ⟨g, hg, hgx, s⟩⟩)
            (fun hniA => match hY with
              | ⟨y, hy⟩ => ⟨y, hy, fun h' => (hniA h').elim⟩)) with
      | ⟨f, hfF, hfP⟩ =>
        have hext : ∀ n, FnY M I Y (ext fs f n) := fun n => match n with
          | 0 => hfF
          | n + 1 => hf n
        ⟨f, hfF, (los a hl (ext fs f) hext).2 ⟨A, hA, fun i hiA =>
          have hiI : In M i I := hU.1 A hA i hiA
          match hfF.1 i hiI with
          | ⟨x, _, hfx⟩ => match hfP i x hiI hfx hiA with
            | ⟨g, hg, hgx, s⟩ => (pt_local M hiI a hl (ext fs f) (ext fs g) hext (fun n => match n with
                | 0 => hg
                | n + 1 => hf n) (fun n => match n with
                | 0 => fun x' y' h1 h2 => ceq_trans M.R (hfF.2 i x' x hiI h1 hfx) (hg.2 i x y' hiI hgx h2)
                | n + 1 => fun x' y' h1 h2 => (hf n).2 i x' y' hiI h1 h2)).2 s⟩⟩⟩

end L

end IZ

end Found

#print axioms Found.IZ.def_PSG'
#print axioms Found.IZ.pt_local
#print axioms Found.IZ.def_Pex
#print axioms Found.IZ.def_Pall
#print axioms Found.IZ.aeu_not
#print axioms Found.IZ.los
#print axioms Found.IZ.def_PSx
#print axioms Found.IZ.xset
#print axioms Found.IZ.aeu_mono
#print axioms Found.IZ.aeu_and
#print axioms Found.IZ.aeu_false
