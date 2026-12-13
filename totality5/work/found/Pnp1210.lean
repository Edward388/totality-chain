/-
  T330 piece 1210. found/Pnp1210 -- the Pi_2 language of a verifier (route (a)-2, PNP_MAP note 91
  progress 18, step (v-2): for a verifier V on string lists and linear bounds, LD V reads
  "for every y there are z1 and z2 with V on [xs, y, z1, z2]" with the three quantifiers bounded by
  searches over all strings up to the bound (upTo of Pnp76); if V is in a class D then LD V is a linear
  Pi_2 language over D (ld_pi2), and LD V is true exactly when the bounded statement holds (ld_iff)).

  LD, QZ; qz_iff, ld_iff, ld_pi2.
    * LD, QZ; qz_iff, ld_iff, ld_pi2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1109

namespace Found.Pnp1210

open Found.Pnp76 (upTo)
open Found.Pnp768 (srch_iff)
open Found.Pnp1109 (tot Pi2L)

section
variable (V : List (List Bool) -> Bool) (a c a' c' : Nat)

/-- There are z1 and z2 for this y. -/
def QZ (xs : List (List Bool)) (y : List Bool) : Bool :=
  upTo (fun z1 => upTo (fun z2 => V (((xs ++ [y]) ++ [z1]) ++ [z2])) (a' * tot ((xs ++ [y]) ++ [z1]) + c'))
    (a' * tot (xs ++ [y]) + c')

/-- For every y there are z1 and z2. -/
def LD (xs : List (List Bool)) : Bool := !(upTo (fun y => !(QZ V a' c' xs y)) (a * tot xs + c))

theorem qz_iff (xs : List (List Bool)) (y : List Bool) : QZ V a' c' xs y = true <->
    Exists fun z1 : List Bool => z1.length <= a' * tot (xs ++ [y]) + c' /\
      Exists fun z2 : List Bool => z2.length <= a' * tot ((xs ++ [y]) ++ [z1]) + c' /\
        V (((xs ++ [y]) ++ [z1]) ++ [z2]) = true :=
  Iff.intro
    (fun e => match (srch_iff _ _).1 e with
      | ⟨z1, b1, e2⟩ => match (srch_iff _ _).1 e2 with
        | ⟨z2, b2, v⟩ => ⟨z1, b1, z2, b2, v⟩)
    (fun e => match e with
      | ⟨z1, b1, z2, b2, v⟩ => (srch_iff _ _).2 ⟨z1, b1, (srch_iff _ _).2 ⟨z2, b2, v⟩⟩)

theorem ld_iff (xs : List (List Bool)) : LD V a c a' c' xs = true <->
    forall y : List Bool, y.length <= a * tot xs + c ->
      Exists fun z1 : List Bool => z1.length <= a' * tot (xs ++ [y]) + c' /\
        Exists fun z2 : List Bool => z2.length <= a' * tot ((xs ++ [y]) ++ [z1]) + c' /\
          V (((xs ++ [y]) ++ [z1]) ++ [z2]) = true := by
  refine Iff.intro (fun h y hy => (qz_iff V a' c' xs y).1 ?_) (fun h => ?_)
  · cases e : QZ V a' c' xs y with
    | true => rfl
    | false =>
      have hu : upTo (fun y => !(QZ V a' c' xs y)) (a * tot xs + c) = true :=
        (srch_iff _ _).2 ⟨y, hy, by show (!(QZ V a' c' xs y)) = true; rw [e]; rfl⟩
      have h' : (!(upTo (fun y => !(QZ V a' c' xs y)) (a * tot xs + c))) = true := h
      rw [hu] at h'
      exact Bool.noConfusion h'
  · show (!(upTo (fun y => !(QZ V a' c' xs y)) (a * tot xs + c))) = true
    cases e : upTo (fun y => !(QZ V a' c' xs y)) (a * tot xs + c) with
    | false => rfl
    | true =>
      obtain ⟨y, hy, hq⟩ := (srch_iff _ _).1 e
      have hq' : QZ V a' c' xs y = true := (qz_iff V a' c' xs y).2 (h y hy)
      have hq'' : (!(QZ V a' c' xs y)) = true := hq
      rw [hq'] at hq''
      exact Bool.noConfusion hq''

theorem ld_pi2 (D : (List (List Bool) -> Bool) -> Prop) (hV : D V) : Pi2L D (LD V a c a' c') :=
  ⟨V, a, c, a', c', hV, fun xs => ld_iff V a c a' c' xs⟩

end

end Found.Pnp1210

#print axioms Found.Pnp1210.qz_iff
#print axioms Found.Pnp1210.ld_iff
#print axioms Found.Pnp1210.ld_pi2
