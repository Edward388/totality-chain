/-
  T106 (b), slice N4c(ii). found/NFCode — in the classical point, over a
  parameter value P with a copy of ℕ in μ: codes in μ for the data of the
  tangled-type construction:
  * small subsets of any type that injects into μ are coded into μ
    (injective up to pointwise equivalence);
  * finite lists over μ inject into μ (length and nested pairs);
  * paths α → ⊥ inject into lists over Λ, hence into μ;
  * addresses (path, atom) inject into μ, so supports (small sets of
    addresses) are coded into μ: there are at most μ supports.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFCount

namespace Found

namespace NFD

open CP WO Card NFP NFPO NFB NFS NFC

variable (K : Classical') (P : ParamsO) {e : Nat → P.μ} (he : Inj e)

/-! ## small subsets of a type injecting into μ -/

def imgG {A : Type} (i : A → P.μ) (B : SSet P A) : SSet P P.μ where
  S y := ∃ a, i a = y ∧ B.S a
  small := small_of_inj P (fun y => (⟨K.ch (fun a => i a = y.val ∧ B.S a) y.property,
      (K.ch_spec (fun a => i a = y.val ∧ B.S a) y.property).2⟩ : {a // B.S a}))
    (fun y z eq => Subtype.ext (by
      have hy := (K.ch_spec (fun a => i a = y.val ∧ B.S a) y.property).1
      have hz := (K.ch_spec (fun a => i a = z.val ∧ B.S a) z.property).1
      have e' := congrArg Subtype.val eq
      have e'' : K.ch (fun a => i a = y.val ∧ B.S a) y.property =
          K.ch (fun a => i a = z.val ∧ B.S a) z.property := e'
      rw [e''] at hy
      exact hy.symm.trans hz)) B.small

def codeG {A : Type} (i : A → P.μ) (B : SSet P A) : P.μ := code K P he (imgG K P i B)

theorem codeG_inj {A : Type} (i : A → P.μ) (hi : Inj i) (B C : SSet P A) (h : codeG K P he i B = codeG K P he i C) :
    ∀ a, B.S a ↔ C.S a := by
  have c := code_inj K P he _ _ h
  intro a
  constructor
  · intro ha
    match (c (i a)).1 ⟨a, rfl, ha⟩ with
    | ⟨b, hb, hb'⟩ => exact (hi _ _ hb) ▸ hb'
  · intro ha
    match (c (i a)).2 ⟨a, rfl, ha⟩ with
    | ⟨b, hb, hb'⟩ => exact (hi _ _ hb) ▸ hb'

/-! ## lists over μ -/

def fold : List P.μ → P.μ
  | [] => e 0
  | x :: l => pair K P he (x, fold l)

def lenL {A : Type} : List A → Nat
  | [] => 0
  | _ :: l => lenL l + 1

def codeL (l : List P.μ) : P.μ := pair K P he (e (lenL l), fold K P he l)

theorem fold_inj : (n : Nat) → (l m : List P.μ) → lenL l = n → lenL m = n →
    fold K P he l = fold K P he m → l = m
  | 0, [], [], _, _, _ => rfl
  | 0, _ :: _, _, h, _, _ => Nat.noConfusion h
  | 0, [], _ :: _, _, h, _ => Nat.noConfusion h
  | _ + 1, [], _, h, _, _ => Nat.noConfusion h
  | _ + 1, _ :: _, [], _, h, _ => Nat.noConfusion h
  | n + 1, x :: l, y :: m, hl, hm, h => by
    have hp : (x, fold K P he l) = (y, fold K P he m) := pair_inj K P he _ _ h
    have h1' := congrArg Prod.fst hp
    have h2' := congrArg Prod.snd hp
    have hx : x = y := h1'
    have hr : fold K P he l = fold K P he m := h2'
    rw [hx, fold_inj n l m (Nat.succ.inj hl) (Nat.succ.inj hm) hr]

theorem codeL_inj : Inj (codeL K P he) := fun l m h => by
  have hp : (e (lenL l), fold K P he l) = (e (lenL m), fold K P he m) := pair_inj K P he _ _ h
  have h1' := congrArg Prod.fst hp
  have h2' := congrArg Prod.snd hp
  have hn : lenL l = lenL m := he _ _ h1'
  exact fold_inj K P he (lenL m) l m hn rfl h2'

/-! ## paths and addresses -/

def isNil {A : Type} : List A → Bool
  | [] => true
  | _ :: _ => false


def toList {α : P.Λ} : Path P α → List P.Λ
  | .bot _ => []
  | .cons β _ p => β :: toList p

theorem toList_inj : {α : P.Λ} → (p q : Path P α) → toList P p = toList P q → p = q
  | _, .bot _, .bot _, _ => rfl
  | _, .bot _, .cons _ _ _, h => Bool.noConfusion (congrArg isNil h)
  | _, .cons _ _ _, .bot _, h => Bool.noConfusion (congrArg isNil h)
  | _, .cons β h1 p, .cons β' h2 q, h => by
    have hb : β = β' := List.head_eq_of_cons_eq h
    subst hb
    rw [toList_inj p q (List.tail_eq_of_cons_eq h)]

/-- Λ injects into μ (Λ < κ < μ) -/
def lamCode (a : P.Λ) : P.μ :=
  K.ch (fun f : P.κ → P.μ => Inj f) P.κ_lt_μ.1 (K.ch (fun f : P.Λ → P.κ => Inj f) P.Λ_small.1 a)

theorem lamCode_inj : Inj (lamCode K P) := fun _ _ h =>
  K.ch_spec (fun f : P.Λ → P.κ => Inj f) P.Λ_small.1 _ _ (K.ch_spec (fun f : P.κ → P.μ => Inj f) P.κ_lt_μ.1 _ _ h)

def mapL {A B : Type} (f : A → B) : List A → List B
  | [] => []
  | x :: l => f x :: mapL f l

theorem mapL_inj {A B : Type} (f : A → B) (hf : Inj f) : Inj (mapL f) := fun l m h => by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons _ _ => exact Bool.noConfusion (congrArg isNil h)
  | cons x l ih => cases m with
    | nil => exact Bool.noConfusion (congrArg isNil h)
    | cons y m =>
      have h1 : f x = f y := List.head_eq_of_cons_eq h
      rw [hf _ _ h1, ih m (List.tail_eq_of_cons_eq h)]

def pathCode {α : P.Λ} (p : Path P α) : P.μ := codeL K P he (mapL (lamCode K P) (toList P p))

theorem pathCode_inj (α : P.Λ) : Inj (pathCode K P he (α := α)) := fun p q h =>
  toList_inj P p q (mapL_inj _ (lamCode_inj K P) _ _ (codeL_inj K P he _ _ h))

def addrCode {α : P.Λ} (s : Addr (P := P) α) : P.μ := pair K P he (pathCode K P he s.1, atomCode K P he s.2)

theorem addrCode_inj (α : P.Λ) : Inj (addrCode K P he (α := α)) := fun s t h => by
  have hp := pair_inj K P he _ _ h
  have h1' := congrArg Prod.fst hp
  have h2' := congrArg Prod.snd hp
  have e1 : s.1 = t.1 := pathCode_inj K P he α _ _ h1'
  have e2 : s.2 = t.2 := atomCode_inj K P he _ _ h2'
  match s, t, e1, e2 with
  | (_, _), (_, _), e1, e2 => exact Prod.ext e1 e2

/-- supports at level α are coded into μ: at most μ supports -/
def suppCode {α : P.Λ} (B : SSet P (Addr (P := P) α)) : P.μ := codeG K P he (addrCode K P he) B

theorem suppCode_inj (α : P.Λ) (B C : SSet P (Addr (P := P) α)) (h : suppCode K P he B = suppCode K P he C) :
    ∀ s, B.S s ↔ C.S s :=
  codeG_inj K P he _ (addrCode_inj K P he α) B C h

end NFD

end Found

#print axioms Found.NFD.codeG_inj
#print axioms Found.NFD.codeL_inj
#print axioms Found.NFD.toList_inj
#print axioms Found.NFD.lamCode_inj
#print axioms Found.NFD.pathCode_inj
#print axioms Found.NFD.addrCode_inj
#print axioms Found.NFD.suppCode_inj
#print axioms Found.NFD.fold_inj
#print axioms Found.NFD.mapL_inj
