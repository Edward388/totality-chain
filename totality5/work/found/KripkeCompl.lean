/-
  T93 line, part 2. found/KripkeCompl — Kripke completeness of
  intuitionistic propositional logic, in the classical point: a formula
  forced at every world of every Kripke model is derivable.  The canonical
  model: worlds = prime filters of the Lindenbaum algebra (found/AlgebraicLogic),
  ordered by inclusion; the truth lemma uses the prime filter theorem
  (found/PrimeFilter) for implications.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.PrimeFilter
import found.AlgebraicLogic

namespace Found

namespace KC

open CP PF Prp

structure KM where
  W : Type
  R : W → W → Prop
  V : Nat → W → Prop

def force (M : KM) : M.W → Form → Prop
  | w, .var n => M.V n w
  | _, .bot => False
  | w, .and a b => force M w a ∧ force M w b
  | w, .or a b => force M w a ∨ force M w b
  | w, .imp a b => ∀ w', M.R w w' → force M w' a → force M w' b

abbrev LH : HA.{0} := LT (fun _ => False)

structure PFilt (P : Form → Prop) : Prop where
  up : ∀ a b, LH.le a b → P a → P b
  meet : ∀ a b, P a → P b → P (Form.and a b)
  top : P LH.top
  nobot : ¬ P Form.bot
  prime : ∀ a b, P (Form.or a b) → P a ∨ P b

def canon : KM where
  W := {P : Form → Prop // PFilt P}
  R w w' := ∀ φ, w.val φ → w'.val φ
  V n w := w.val (.var n)

theorem filt_gen {P : Form → Prop} (hP : PFilt P) : (l : List Form) → (∀ x, x ∈ l → P x) → P (mL LH l)
  | [], _ => hP.top
  | x :: l, h => hP.meet _ _ (h x (.head _)) (filt_gen hP l (fun y m => h y (.tail _ m)))

theorem filt_of_gen {P : Form → Prop} (hP : PFilt P) {c : Form} (h : Gen LH P c) : P c :=
  match h with | ⟨l, hl, hle⟩ => hP.up _ _ hle (filt_gen hP l hl)

variable (K : Classical')

include K in
/-- the prime filter extending B and avoiding b, as a world -/
theorem extend (B : Form → Prop) (b : Form) (hB : ¬ Gen LH B b) :
    ∃ w : canon.W, (∀ x, B x → w.val x) ∧ ¬ w.val b :=
  ⟨⟨F K LH B b, ⟨fun _ _ hle h => gen_up LH h hle, fun _ _ h1 h2 => gen_meet LH h1 h2, gen_top LH _,
     fun hb => F_avoids K LH B b hB (gen_up LH hb (LH.bot_le b)), fun a c h => F_prime K LH B b hB a c h⟩⟩,
   fun _ hx => gen_of LH (Or.inl hx), F_avoids K LH B b hB⟩

include K in
/-- the truth lemma -/
theorem truth : (φ : Form) → (w : canon.W) → (force canon w φ ↔ w.val φ)
  | .var _, _ => Iff.rfl
  | .bot, w => ⟨fun h => h.elim, fun h => w.property.nobot h⟩
  | .and a b, w => ⟨fun ⟨x, y⟩ => w.property.meet _ _ ((truth a w).mp x) ((truth b w).mp y),
      fun h => ⟨(truth a w).mpr (w.property.up _ _ (LH.meet_l a b) h), (truth b w).mpr (w.property.up _ _ (LH.meet_r a b) h)⟩⟩
  | .or a b, w => ⟨fun h => h.elim (fun x => w.property.up _ _ (LH.join_l a b) ((truth a w).mp x))
        (fun y => w.property.up _ _ (LH.join_r a b) ((truth b w).mp y)),
      fun h => (w.property.prime a b h).elim (fun x => Or.inl ((truth a w).mpr x)) (fun y => Or.inr ((truth b w).mpr y))⟩
  | .imp a b, w => ⟨fun h => dne K _ (fun hn => by
        have hB : ¬ Gen LH (fun x => w.val x ∨ x = a) b := fun g =>
          hn (filt_of_gen w.property (gen_ded LH g))
        match extend K (fun x => w.val x ∨ x = a) b hB with
        | ⟨w', hw', hb'⟩ =>
          exact hb' ((truth b w').mp (h w' (fun φ hφ => hw' φ (Or.inl hφ)) ((truth a w').mpr (hw' a (Or.inr rfl)))))),
      fun h w' hr ha => (truth b w').mpr (w'.property.up _ _ (HA.mp LH a b)
        (w'.property.meet _ _ (hr _ h) ((truth a w').mp ha)))⟩

theorem tops : (l : List Form) → (∀ x, x ∈ l → x = LH.top) → LH.le LH.top (mL LH l)
  | [], _ => LH.le_refl _
  | x :: l, h => LH.meet_univ (by rw [h x (.head _)]; exact LH.le_refl _) (tops l (fun y m => h y (.tail _ m)))

include K in
/-- Kripke completeness: forced everywhere in every Kripke model ⇒ derivable -/
theorem kripke_completeness (φ : Form) (h : ∀ (M : KM) (w : M.W), force M w φ) :
    PD true (fun _ => False) φ := by
  refine dne K _ (fun hn => ?_)
  have hB : ¬ Gen LH (fun x => x = LH.top) φ := fun ⟨l, hl, hle⟩ => by
    have htop : LH.le LH.top (mL LH l) := tops l hl
    exact hn (.impE (LH.le_trans htop hle) (.impI h0))
  match extend K _ φ hB with
  | ⟨w, _, hφ⟩ => exact hφ ((truth K φ w).mp (h canon w))

end KC

end Found

#print axioms Found.KC.truth
#print axioms Found.KC.kripke_completeness
#print axioms Found.KC.filt_gen
#print axioms Found.KC.filt_of_gen
#print axioms Found.KC.extend
#print axioms Found.KC.tops
