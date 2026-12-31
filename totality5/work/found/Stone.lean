/-
  T191 line. found/Stone — Stone's representation theorem, in the classical
  point: every Heyting algebra H maps into the subsets of its prime filters,
  a ↦ {P | a ∈ P}, preserving ⊤, ⊥, ∧, ∨, reflecting ≤ (hence injective);
  for a Boolean algebra the map also sends ¬a to the complement.  The prime
  filters come from found/PrimeFilter.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.PrimeFilter

namespace Found

namespace Stone

open CP PF

variable (K : Classical') (H : HA.{0})

structure PFilt (P : H.car → Prop) : Prop where
  up : ∀ a b, H.le a b → P a → P b
  meet : ∀ a b, P a → P b → P (H.meet a b)
  top : P H.top
  nobot : ¬ P H.bot
  prime : ∀ a b, P (H.join a b) → P a ∨ P b

/-- the representation: the set of prime filters containing a -/
def rep (a : H.car) : {P : H.car → Prop // PFilt H P} → Prop := fun P => P.val a

theorem rep_top (P : {P : H.car → Prop // PFilt H P}) : rep H H.top P := P.property.top
theorem rep_bot (P : {P : H.car → Prop // PFilt H P}) : ¬ rep H H.bot P := P.property.nobot
theorem rep_meet (a b : H.car) (P : {P : H.car → Prop // PFilt H P}) :
    rep H (H.meet a b) P ↔ rep H a P ∧ rep H b P :=
  ⟨fun h => ⟨P.property.up _ _ (H.meet_l a b) h, P.property.up _ _ (H.meet_r a b) h⟩,
   fun ⟨x, y⟩ => P.property.meet _ _ x y⟩
theorem rep_join (a b : H.car) (P : {P : H.car → Prop // PFilt H P}) :
    rep H (H.join a b) P ↔ rep H a P ∨ rep H b P :=
  ⟨P.property.prime a b, fun h => h.elim (fun x => P.property.up _ _ (H.join_l a b) x)
    (fun y => P.property.up _ _ (H.join_r a b) y)⟩

include K in
/-- the representation reflects the order: a ≰ b is witnessed by a prime filter -/
theorem rep_reflects (a b : H.car) (h : ∀ P, rep H a P → rep H b P) : H.le a b := by
  refine dne K _ (fun hn => ?_)
  have hB : ¬ Gen H (fun x => x = a) b := fun ⟨l, hl, hle⟩ => hn (H.le_trans (ones l hl) hle)
  let P : H.car → Prop := F K H (fun x => x = a) b
  have hP : PFilt H P := ⟨fun _ _ hle h => gen_up H h hle, fun _ _ h1 h2 => gen_meet H h1 h2, gen_top H _,
    fun hb => F_avoids K H _ b hB (gen_up H hb (H.bot_le b)), fun x y hj => F_prime K H _ b hB x y hj⟩
  exact F_avoids K H _ b hB (h ⟨P, hP⟩ (gen_of H (Or.inl rfl)))
where
  ones : (l : List H.car) → (∀ x, x ∈ l → x = a) → H.le a (mL H l)
    | [], _ => H.le_top a
    | x :: l, h => H.meet_univ (by rw [h x (.head _)]; exact H.le_refl _) (ones l (fun y m => h y (.tail _ m)))

include K in
/-- injectivity up to the order: equal representations give equal-up-to-≤ elements -/
theorem rep_inj (a b : H.car) (h : ∀ P, rep H a P ↔ rep H b P) : H.le a b ∧ H.le b a :=
  ⟨rep_reflects K H a b (fun P => (h P).mp), rep_reflects K H b a (fun P => (h P).mpr)⟩

/-- for a Boolean algebra, ¬a is represented by the complement -/
theorem rep_neg (hbool : ∀ a, H.le H.top (H.join a (HA.neg H a))) (a : H.car)
    (P : {P : H.car → Prop // PFilt H P}) : rep H (HA.neg H a) P ↔ ¬ rep H a P :=
  ⟨fun hn ha => P.property.nobot (P.property.up _ _ (HA.meet_neg H a) (P.property.meet _ _ ha hn)),
   fun hna => (P.property.prime a (HA.neg H a) (P.property.up _ _ (hbool a) P.property.top)).elim
     (fun ha => (hna ha).elim) id⟩

end Stone

end Found

#print axioms Found.Stone.rep_reflects
#print axioms Found.Stone.rep_inj
#print axioms Found.Stone.rep_neg
#print axioms Found.Stone.rep_top
#print axioms Found.Stone.rep_bot
#print axioms Found.Stone.rep_meet
#print axioms Found.Stone.rep_join
