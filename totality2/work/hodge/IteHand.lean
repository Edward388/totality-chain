/-
  hodge/IteHand.lean — tools: the two evaluations of if-then-else at a decided condition, by hand (the core lemmas
  if_pos and if_neg are deprecated in this toolchain, and a deprecation warning fails the check).
    ite_t   (if c then t else e) = t when c holds
    ite_f   (if c then t else e) = e when c fails
  Lean 4 core. Proofs by hand.
-/

universe u

namespace IteHand

theorem ite_t {c : Prop} [inst : Decidable c] (hc : c) {α : Sort u} {t e : α} : (if c then t else e) = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hc hn

theorem ite_f {c : Prop} [inst : Decidable c] (hc : ¬ c) {α : Sort u} {t e : α} : (if c then t else e) = e := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

end IteHand

#print axioms IteHand.ite_t
#print axioms IteHand.ite_f
