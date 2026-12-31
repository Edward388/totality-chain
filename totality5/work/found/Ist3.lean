/-
  T165, IST, part 3. found/Ist3 — the ultrapower model over a level:
  * a level V_α as a small structure: its index type with membership read
    through the level's tree; for L0 formulas, truth in the index structure
    is truth relativised to V_α;
  * the ultrapower of the index structure by a fine ultrafilter on finite
    lists of indices, with st = "almost everywhere equal to a constant";
  * on L0 formulas the ultrapower's truth is the ultraproduct truth of
    found/Los, hence (Łoś) almost-everywhere truth in V_α; constants give
    back truth in V_α; truth is invariant under almost-everywhere equality.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Ist1
import found.Ist2

namespace Found

namespace IST

open WF FO FOCT NBGc RF AK

section A

variable (α : V.{0})

abbrev Ix : Type := (Vlev α).I

def hh : Ix α → V.{0} := (Vlev α).f

def RI : Nat → List (Ix α) → Prop
  | 0, [] => False
  | 0, [_] => False
  | 0, [a, b] => Mem (hh α a) (hh α b)
  | 0, _ :: _ :: _ :: _ => False
  | _ + 1, _ => False

theorem satC_eq : (φ : Fm) → L0 φ → {v w : Nat → V.{0}} → (∀ n, Eq' (v n) (w n)) →
    SatC (SL α) φ v → SatC (SL α) φ w
  | .atom _ _, hl, v, w, h, s => match hl with
    | ⟨e0, a, b, e⟩ => by
      subst e0; subst e
      exact mem_resp_right (mem_resp_left (h a) s) (h b)
  | .bot, _, _, _, _, s => s
  | .conj a b, hl, _, _, h, s => ⟨satC_eq a hl.1 h s.1, satC_eq b hl.2 h s.2⟩
  | .disj a b, hl, _, _, h, s => s.elim (fun x => Or.inl (satC_eq a hl.1 h x)) (fun y => Or.inr (satC_eq b hl.2 h y))
  | .imp a b, hl, _, _, h, s => fun x => satC_eq b hl.2 h (s (satC_eq a hl.1 (fun n => eq_symm _ _ (h n)) x))
  | .all a, hl, _, _, h, s => fun d hd => satC_eq a hl (ext_eq h d) (s d hd)
  | .ex a, hl, _, _, h, s => match s with
    | ⟨d, hd, x⟩ => ⟨d, hd, satC_eq a hl (ext_eq h d) x⟩

theorem hh_ext (w : Nat → Ix α) (d : Ix α) :
    ∀ n, Eq' (hh α (ext w d n)) (ext (fun n => hh α (w n)) (hh α d) n)
  | 0 => eq_refl _
  | _ + 1 => eq_refl _

/-- the index structure is V_α -/
theorem satI_iff : (φ : Fm) → L0 φ → ∀ w : Nat → Ix α, Sat (RI α) φ w ↔ SatC (SL α) φ (fun n => hh α (w n))
  | .atom _ _, hl, w => match hl with
    | ⟨e0, a, b, e⟩ => by subst e0; subst e; exact Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .conj a b, hl, w => ⟨fun s => ⟨(satI_iff a hl.1 w).1 s.1, (satI_iff b hl.2 w).1 s.2⟩,
      fun s => ⟨(satI_iff a hl.1 w).2 s.1, (satI_iff b hl.2 w).2 s.2⟩⟩
  | .disj a b, hl, w => ⟨fun s => s.elim (fun x => Or.inl ((satI_iff a hl.1 w).1 x)) (fun y => Or.inr ((satI_iff b hl.2 w).1 y)),
      fun s => s.elim (fun x => Or.inl ((satI_iff a hl.1 w).2 x)) (fun y => Or.inr ((satI_iff b hl.2 w).2 y))⟩
  | .imp a b, hl, w => ⟨fun s x => (satI_iff b hl.2 w).1 (s ((satI_iff a hl.1 w).2 x)),
      fun s x => (satI_iff b hl.2 w).2 (s ((satI_iff a hl.1 w).1 x))⟩
  | .all a, hl, w =>
    ⟨fun s x hx => match hx with
      | ⟨j, e⟩ => satC_eq α a hl (fun n => eq_trans _ _ _ (hh_ext α w j n) (ext_eq0 _ (eq_symm _ _ e) n))
          ((satI_iff a hl (ext w j)).1 (s j)),
     fun s d => (satI_iff a hl (ext w d)).2
        (satC_eq α a hl (fun n => eq_symm _ _ (hh_ext α w d n)) (s (hh α d) ⟨d, eq_refl _⟩))⟩
  | .ex a, hl, w =>
    ⟨fun ⟨d, s⟩ => ⟨hh α d, ⟨d, eq_refl _⟩,
        satC_eq α a hl (hh_ext α w d) ((satI_iff a hl (ext w d)).1 s)⟩,
     fun ⟨x, hx, s⟩ => match hx with
      | ⟨j, e⟩ => ⟨j, (satI_iff a hl (ext w j)).2
          (satC_eq α a hl (fun n => eq_trans _ _ _ (ext_eq0 _ e n) (eq_symm _ _ (hh_ext α w j n))) s)⟩⟩

/-! ## the ultrapower -/

variable (K : CP.Classical')

def UF : Los.Ultra (List (Ix α)) := fineU K (Ix α)

abbrev Xe : Type := List (Ix α) → Ix α

def Sim (f g : Xe α) : Prop := (UF α K).mem (fun i => Eq' (hh α (f i)) (hh α (g i)))

/-- standard: almost everywhere equal to a constant -/
def Std (f : Xe α) : Prop := ∃ a, Sim α K f (fun _ => a)

def RIST : Nat → List (Xe α) → Prop
  | 0, [] => False
  | 0, [_] => False
  | 0, [f, g] => (UF α K).mem (fun i => Mem (hh α (f i)) (hh α (g i)))
  | 0, _ :: _ :: _ :: _ => False
  | 1, [] => False
  | 1, [f] => Std α K f
  | 1, _ :: _ :: _ => False
  | _ + 2, _ => False

theorem sim_refl (f : Xe α) : Sim α K f f := (UF α K).up (fun _ _ => eq_refl _) (UF α K).univ
theorem sim_symm {f g : Xe α} (h : Sim α K f g) : Sim α K g f := (UF α K).up (fun _ e => eq_symm _ _ e) h
theorem sim_trans {f g k : Xe α} (h1 : Sim α K f g) (h2 : Sim α K g k) : Sim α K f k :=
  (UF α K).up (fun _ e => eq_trans _ _ _ e.1 e.2) ((UF α K).inter h1 h2)

def SimL : List (Xe α) → List (Xe α) → Prop
  | [], [] => True
  | a :: l, b :: k => Sim α K a b ∧ SimL l k
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem RIST_resp : (r : Nat) → (l k : List (Xe α)) → SimL α K l k → RIST α K r l → RIST α K r k
  | 0, [], [], _, h => h
  | 0, [_], [_], _, h => h
  | 0, [_, _], [_, _], e, h => (UF α K).up (fun _ hh' => mem_resp_right (mem_resp_left hh'.1.1 hh'.2) hh'.1.2)
      ((UF α K).inter ((UF α K).inter e.1 e.2.1) h)
  | 0, _ :: _ :: _ :: _, _ :: _ :: _ :: _, _, h => h
  | 1, [], [], _, h => h
  | 1, [_], [_], e, h => match h with
    | ⟨a, ha⟩ => ⟨a, sim_trans α K (sim_symm α K e.1) ha⟩
  | 1, _ :: _ :: _, _ :: _ :: _, _, h => h
  | _ + 2, _, _, _, h => h
  | 0, [], _ :: _, e, _ => e.elim
  | 0, _ :: _, [], e, _ => e.elim
  | 0, [_], _ :: _ :: _, e, _ => e.2.elim
  | 0, _ :: _ :: _, [_], e, _ => e.2.elim
  | 0, [_, _], _ :: _ :: _ :: _, e, _ => e.2.2.elim
  | 0, _ :: _ :: _ :: _, [_, _], e, _ => e.2.2.elim
  | 1, [], _ :: _, e, _ => e.elim
  | 1, _ :: _, [], e, _ => e.elim
  | 1, [_], _ :: _ :: _, e, _ => e.2.elim
  | 1, _ :: _ :: _, [_], e, _ => e.2.elim

theorem simL_mapD {v w : Nat → Xe α} (h : ∀ n, Sim α K (v n) (w n)) : (l : List Nat) → SimL α K (mapD v l) (mapD w l)
  | [] => trivial
  | a :: l => ⟨h a, simL_mapD h l⟩

theorem ext_sim {v w : Nat → Xe α} (h : ∀ n, Sim α K (v n) (w n)) (d : Xe α) : ∀ n, Sim α K (ext v d n) (ext w d n)
  | 0 => sim_refl α K d
  | n + 1 => h n

/-- truth in the ultrapower is invariant under almost-everywhere equality -/
theorem satU_resp : (φ : Fm) → {v w : Nat → Xe α} → (∀ n, Sim α K (v n) (w n)) →
    Sat (RIST α K) φ v → Sat (RIST α K) φ w
  | .atom r l, _, _, h, s => RIST_resp α K r _ _ (simL_mapD α K h l) s
  | .bot, _, _, _, s => s
  | .conj a b, _, _, h, s => ⟨satU_resp a h s.1, satU_resp b h s.2⟩
  | .disj a b, _, _, h, s => s.elim (fun x => Or.inl (satU_resp a h x)) (fun y => Or.inr (satU_resp b h y))
  | .imp a b, _, _, h, s => fun x => satU_resp b h (s (satU_resp a (fun n => sim_symm α K (h n)) x))
  | .all a, _, _, h, s => fun d => satU_resp a (ext_sim α K h d) (s d)
  | .ex a, _, _, h, s => match s with
    | ⟨d, x⟩ => ⟨d, satU_resp a (ext_sim α K h d) x⟩

/-- on L0 formulas, the ultrapower is the ultraproduct of found/Los -/
theorem satU_psat : (φ : Fm) → L0 φ → ∀ w : Nat → Xe α,
    (Sat (RIST α K) φ w ↔ Los.psat (UF α K) (fun _ => Ix α) (fun _ => RI α) φ w)
  | .atom _ _, hl, w => match hl with
    | ⟨e0, a, b, e⟩ => by subst e0; subst e; exact Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .conj a b, hl, w => ⟨fun s => ⟨(satU_psat a hl.1 w).1 s.1, (satU_psat b hl.2 w).1 s.2⟩,
      fun s => ⟨(satU_psat a hl.1 w).2 s.1, (satU_psat b hl.2 w).2 s.2⟩⟩
  | .disj a b, hl, w => ⟨fun s => s.elim (fun x => Or.inl ((satU_psat a hl.1 w).1 x)) (fun y => Or.inr ((satU_psat b hl.2 w).1 y)),
      fun s => s.elim (fun x => Or.inl ((satU_psat a hl.1 w).2 x)) (fun y => Or.inr ((satU_psat b hl.2 w).2 y))⟩
  | .imp a b, hl, w => ⟨fun s x => (satU_psat b hl.2 w).1 (s ((satU_psat a hl.1 w).2 x)),
      fun s x => (satU_psat b hl.2 w).2 (s ((satU_psat a hl.1 w).1 x))⟩
  | .all a, hl, w => ⟨fun s d => (satU_psat a hl (ext w d)).1 (s d), fun s d => (satU_psat a hl (ext w d)).2 (s d)⟩
  | .ex a, hl, w => ⟨fun ⟨d, s⟩ => ⟨d, (satU_psat a hl (ext w d)).1 s⟩, fun ⟨d, s⟩ => ⟨d, (satU_psat a hl (ext w d)).2 s⟩⟩

theorem lsat_sat (i : List (Ix α)) : (φ : Fm) → ∀ v : Nat → Ix α,
    (Los.sat (fun _ => Ix α) (fun _ => RI α) i φ v ↔ Sat (RI α) φ v)
  | .atom _ _, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .conj a b, v => ⟨fun s => ⟨(lsat_sat i a v).1 s.1, (lsat_sat i b v).1 s.2⟩,
      fun s => ⟨(lsat_sat i a v).2 s.1, (lsat_sat i b v).2 s.2⟩⟩
  | .disj a b, v => ⟨fun s => s.elim (fun x => Or.inl ((lsat_sat i a v).1 x)) (fun y => Or.inr ((lsat_sat i b v).1 y)),
      fun s => s.elim (fun x => Or.inl ((lsat_sat i a v).2 x)) (fun y => Or.inr ((lsat_sat i b v).2 y))⟩
  | .imp a b, v => ⟨fun s x => (lsat_sat i b v).1 (s ((lsat_sat i a v).2 x)),
      fun s x => (lsat_sat i b v).2 (s ((lsat_sat i a v).1 x))⟩
  | .all a, v => ⟨fun s d => (lsat_sat i a (ext v d)).1 (s d), fun s d => (lsat_sat i a (ext v d)).2 (s d)⟩
  | .ex a, v => ⟨fun ⟨d, s⟩ => ⟨d, (lsat_sat i a (ext v d)).1 s⟩, fun ⟨d, s⟩ => ⟨d, (lsat_sat i a (ext v d)).2 s⟩⟩

/-- Łoś for the ultrapower, on L0 formulas -/
theorem los_U (e0 : Ix α) (φ : Fm) (hl : L0 φ) (w : Nat → Xe α) :
    Sat (RIST α K) φ w ↔ (UF α K).mem (fun i => Sat (RI α) φ (fun n => w n i)) :=
  (satU_psat α K φ hl w).trans ((Los.los (UF α K) (fun _ => Ix α) (fun _ => RI α) K (fun _ => e0) φ w).trans
    ⟨fun h => (UF α K).up (fun i s => (lsat_sat α i φ _).1 s) h, fun h => (UF α K).up (fun i s => (lsat_sat α i φ _).2 s) h⟩)

theorem mem_const (P : Prop) : (UF α K).mem (fun _ => P) ↔ P :=
  ⟨fun h => CP.dne K _ (fun hn => (UF α K).proper ((UF α K).up (fun _ hp => hn hp) h)),
   fun hp => (UF α K).up (fun _ _ => hp) (UF α K).univ⟩

/-- on constants, the ultrapower is V_α -/
theorem los_const (e0 : Ix α) (φ : Fm) (hl : L0 φ) (c : Nat → Ix α) :
    Sat (RIST α K) φ (fun n _ => c n) ↔ Sat (RI α) φ c :=
  (los_U α K e0 φ hl _).trans (mem_const α K _)

theorem std_const (a : Ix α) : Std α K (fun _ => a) := ⟨a, sim_refl α K _⟩

end A

end IST

end Found

#print axioms Found.IST.satC_eq
#print axioms Found.IST.satI_iff
#print axioms Found.IST.RIST_resp
#print axioms Found.IST.satU_resp
#print axioms Found.IST.satU_psat
#print axioms Found.IST.los_U
#print axioms Found.IST.los_const
#print axioms Found.IST.hh_ext
#print axioms Found.IST.sim_refl
#print axioms Found.IST.sim_symm
#print axioms Found.IST.sim_trans
#print axioms Found.IST.simL_mapD
#print axioms Found.IST.ext_sim
#print axioms Found.IST.lsat_sat
#print axioms Found.IST.mem_const
#print axioms Found.IST.std_const
