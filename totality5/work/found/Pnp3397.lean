/-
  T330 piece 3397. found/Pnp3397 -- chain 3, step 18t-11h-20u: a value property of all the parts of a formula.
  Let QA, QL be properties of formulas and argument lists that pass to the parts (a negation to its argument, a gate to
  its argument list, a cons to its head and tail), and let B be a property of values that holds for the value of every
  formula with QA and every list with QL. Then B holds for every part value of a formula with QA (sub_B, sub_BL). With
  acc_sub of Pnp3394 this bounds every entry of every stack met by the token run.
    * Down, sub_B, sub_BL, all_B.
  CIC dependence: none.
-/
import found.Pnp3393
namespace Found.Pnp3397
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open Found.Pnp3023 (Alg semA semL)
open Found.Pnp3393 (AllP SubA SubL allP_mono)

/-- the properties pass from a formula or list to its parts. -/
structure Down (QA : AF -> Prop) (QL : AFL -> Prop) : Prop where
  neg : forall g, QA (.neg g) -> QA g
  andG : forall l, QA (.andG l) -> QL l
  orG : forall l, QA (.orG l) -> QL l
  modG : forall m l, QA (.modG m l) -> QL l
  consA : forall f l, QL (.cons f l) -> QA f
  consL : forall f l, QL (.cons f l) -> QL l

section
variable {V : Type} (al : Alg V) (QA : AF -> Prop) (QL : AFL -> Prop) (B : V -> Prop)

mutual
/-- **every part value of a formula with QA has B.** -/
theorem sub_B (hD : Down QA QL) (hA : forall g, QA g -> B (semA al g)) (hL : forall l, QL l -> B (semL al l)) :
    forall (f : AF) (v : V), QA f -> SubA al f v -> B v
  | .var i, v, hf, hs => by
    have e : v = semA al (.var i) := hs
    rw [e]; exact hA _ hf
  | .neg g, v, hf, hs => by
    cases hs with
    | inl e => rw [e]; exact hA (.neg g) hf
    | inr h => exact sub_B hD hA hL g v (hD.neg g hf) h
  | .andG l, v, hf, hs => by
    cases hs with
    | inl e => rw [e]; exact hA (.andG l) hf
    | inr h => exact sub_BL hD hA hL l v (hD.andG l hf) h
  | .orG l, v, hf, hs => by
    cases hs with
    | inl e => rw [e]; exact hA (.orG l) hf
    | inr h => exact sub_BL hD hA hL l v (hD.orG l hf) h
  | .modG m l, v, hf, hs => by
    cases hs with
    | inl e => rw [e]; exact hA (.modG m l) hf
    | inr h => exact sub_BL hD hA hL l v (hD.modG m l hf) h
theorem sub_BL (hD : Down QA QL) (hA : forall g, QA g -> B (semA al g)) (hL : forall l, QL l -> B (semL al l)) :
    forall (l : AFL) (v : V), QL l -> SubL al l v -> B v
  | .nil, v, hl, hs => by
    have e : v = semL al .nil := hs
    rw [e]; exact hL _ hl
  | .cons f l, v, hl, hs => by
    cases hs with
    | inl e => rw [e]; exact hL (.cons f l) hl
    | inr h =>
      cases h with
      | inl h1 => exact sub_B hD hA hL f v (hD.consA f l hl) h1
      | inr h2 => exact sub_BL hD hA hL l v (hD.consL f l hl) h2
end

/-- the list form: every entry of a list of part values has B. -/
theorem all_B (hD : Down QA QL) (hA : forall g, QA g -> B (semA al g)) (hL : forall l, QL l -> B (semL al l))
    (f : AF) (hf : QA f) (Y : List V) (hY : AllP (SubA al f) Y) : AllP B Y :=
  allP_mono _ _ (fun v hv => sub_B al QA QL B hD hA hL f v hf hv) Y hY
end

end Found.Pnp3397

#print axioms Found.Pnp3397.sub_B
#print axioms Found.Pnp3397.sub_BL
#print axioms Found.Pnp3397.all_B
