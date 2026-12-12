/-
  T330 piece 368. found/Pnp368 -- counting through an injective map, for any type with a Boolean
  equality test (route W, algorithmic side: thirty-first piece toward satisfiability of
  bounded-depth circuits; the switching-lemma count |bad| <= |codes| * |side information|).

  A Boolean test eq on a type is lawful when eq a b = true gives a = b and eq a a = true. A list
  without repetitions (NodupB) mapped injectively into a list M has at most |M| elements (inj_le):
  erasing the image of the head from M leaves room for the rest. Lists and pairs of lawful types
  have lawful tests (eqL, eqP), and the list of all pairs of M1 and M2 has |M1| * |M2| elements
  and contains every pair (prodL).
    * erase1, erase_len, mem_erase, NodupB, inj_le;
    * eqL, eqL_eq, eqL_refl, eqP, eqP_eq, eqP_refl;
    * len_app, len_map, prodL, len_prodL, mem_prodL, inj_le2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp367

namespace Found.Pnp368

open Found.Pnp115 (mem_cons_cases)

section
variable {α : Type} (eq : α -> α -> Bool)

/-- Erase the first element equal to m. -/
def erase1 (m : α) : List α -> List α
  | [] => []
  | x :: l => match eq x m with
    | true => l
    | false => x :: erase1 m l

/-- No two entries are equal. -/
def NodupB : List α -> Prop
  | [] => True
  | a :: L => (forall b, b ∈ L -> eq b a = false) /\ NodupB L

variable (hrefl : forall a, eq a a = true)

include hrefl in
theorem erase_len (m : α) : forall M : List α, m ∈ M -> (erase1 eq m M).length + 1 = M.length
  | [], h => nomatch h
  | x :: M, h => by
    show (match eq x m with
      | true => M
      | false => x :: erase1 eq m M).length + 1 = M.length + 1
    cases e : eq x m with
    | true => rfl
    | false =>
      cases mem_cons_cases h with
      | inl ex => rw [ex, hrefl x] at e; cases e
      | inr h' =>
        show (erase1 eq m M).length + 1 + 1 = M.length + 1
        rw [erase_len m M h']

theorem mem_erase (m : α) : forall (M : List α) (x : α), x ∈ M -> eq x m = false -> x ∈ erase1 eq m M
  | [], _, h, _ => nomatch h
  | y :: M, x, h, hx => by
    show x ∈ (match eq y m with
      | true => M
      | false => y :: erase1 eq m M)
    cases e : eq y m with
    | true =>
      cases mem_cons_cases h with
      | inl ex => rw [ex] at hx; rw [hx] at e; cases e
      | inr h' => exact h'
    | false =>
      cases mem_cons_cases h with
      | inl ex => rw [ex]; exact List.Mem.head _
      | inr h' => exact List.Mem.tail y (mem_erase m M x h' hx)
end

/-- A repetition-free list mapped injectively into M has at most |M| elements. -/
theorem inj_le {α β : Type} (ea : α -> α -> Bool) (eb : β -> β -> Bool)
    (hreA : forall a, ea a a = true) (heqB : forall a b, eb a b = true -> a = b)
    (hreB : forall a, eb a a = true) (f : α -> β) :
    forall (L : List α) (M : List β), NodupB ea L -> (forall a, a ∈ L -> f a ∈ M) ->
      (forall a b, a ∈ L -> b ∈ L -> f a = f b -> a = b) -> L.length <= M.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: L, M, hn, hm, hi => by
    have hn' : (forall b, b ∈ L -> ea b a = false) /\ NodupB ea L := hn
    have hM : forall b, b ∈ L -> f b ∈ erase1 eb (f a) M := fun b hb => by
      refine mem_erase eb (f a) M (f b) (hm b (List.Mem.tail a hb)) ?_
      cases e : eb (f b) (f a) with
      | false => rfl
      | true =>
        have hab : b = a := hi b a (List.Mem.tail a hb) (List.Mem.head L) (heqB _ _ e)
        have h1 := hn'.1 b hb
        rw [hab, hreA a] at h1; cases h1
    have ih := inj_le ea eb hreA heqB hreB f L (erase1 eb (f a) M) hn'.2 hM
      (fun x y hx hy => hi x y (List.Mem.tail a hx) (List.Mem.tail a hy))
    have hl := erase_len eb hreB (f a) M (hm a (List.Mem.head L))
    show L.length + 1 <= M.length
    rw [← hl]
    exact Nat.succ_le_succ ih

/-- Equality test on lists. -/
def eqL {α : Type} (e : α -> α -> Bool) : List α -> List α -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: l, y :: m => e x y && eqL e l m

theorem eqL_eq {α : Type} (e : α -> α -> Bool) (he : forall a b, e a b = true -> a = b) :
    forall l m : List α, eqL e l m = true -> l = m
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: l, y :: m, h => by
    have h' : (e x y && eqL e l m) = true := h
    cases e1 : e x y with
    | false => rw [e1] at h'; cases h'
    | true =>
      rw [e1] at h'
      rw [he x y e1, eqL_eq e he l m h']

theorem eqL_refl {α : Type} (e : α -> α -> Bool) (hr : forall a, e a a = true) :
    forall l : List α, eqL e l l = true
  | [] => rfl
  | x :: l => by
    show (e x x && eqL e l l) = true
    rw [hr x, eqL_refl e hr l]; rfl

/-- Equality test on pairs. -/
def eqP {α β : Type} (ea : α -> α -> Bool) (eb : β -> β -> Bool) (x y : α × β) : Bool :=
  ea x.1 y.1 && eb x.2 y.2

theorem eqP_eq {α β : Type} (ea : α -> α -> Bool) (eb : β -> β -> Bool)
    (ha : forall a b, ea a b = true -> a = b) (hb : forall a b, eb a b = true -> a = b) :
    forall x y : α × β, eqP ea eb x y = true -> x = y
  | (a, b), (a', b'), h => by
    have h' : (ea a a' && eb b b') = true := h
    cases e1 : ea a a' with
    | false => rw [e1] at h'; cases h'
    | true =>
      rw [e1] at h'
      rw [ha a a' e1, hb b b' h']

theorem eqP_refl {α β : Type} (ea : α -> α -> Bool) (eb : β -> β -> Bool)
    (ha : forall a, ea a a = true) (hb : forall a, eb a a = true) : forall x : α × β, eqP ea eb x x = true
  | (a, b) => by
    show (ea a a && eb b b) = true
    rw [ha a, hb b]; rfl

theorem len_app {α : Type} : forall l m : List α, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add m.length).symm
  | x :: l, m => by
    show (l ++ m).length + 1 = (l.length + 1) + m.length
    rw [len_app l m, Nat.succ_add]

theorem len_map {α β : Type} (f : α -> β) : forall l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

theorem mem_map' {α β : Type} (f : α -> β) : forall (l : List α) (x : α), x ∈ l -> f x ∈ l.map f
  | [], _, h => nomatch h
  | y :: l, x, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h' => exact List.Mem.tail _ (mem_map' f l x h')

/-- All pairs. -/
def prodL {α β : Type} (M2 : List β) : List α -> List (α × β)
  | [] => []
  | x :: M1 => M2.map (fun y => (x, y)) ++ prodL M2 M1

theorem len_prodL {α β : Type} (M2 : List β) : forall M1 : List α,
    (prodL M2 M1).length = M1.length * M2.length
  | [] => (Nat.zero_mul _).symm
  | x :: M1 => by
    show (M2.map (fun y => (x, y)) ++ prodL M2 M1).length = (M1.length + 1) * M2.length
    rw [len_app, len_map, len_prodL M2 M1, Nat.succ_mul, Nat.add_comm]

theorem mem_prodL {α β : Type} (M2 : List β) (b : β) (hb : b ∈ M2) :
    forall (M1 : List α) (a : α), a ∈ M1 -> (a, b) ∈ prodL M2 M1
  | [], _, h => nomatch h
  | x :: M1, a, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact Found.Pnp362.mem_app_l _ _ (mem_map' (fun y => (x, y)) M2 b hb)
    | inr h' => exact Found.Pnp362.mem_app_r _ _ (mem_prodL M2 b hb M1 a h')

/-- Counting through an injective map into a product. -/
theorem inj_le2 {α β γ : Type} (ea : α -> α -> Bool) (eb : β -> β -> Bool) (ec : γ -> γ -> Bool)
    (hreA : forall a, ea a a = true) (heqB : forall a b, eb a b = true -> a = b)
    (hreB : forall a, eb a a = true) (heqC : forall a b, ec a b = true -> a = b)
    (hreC : forall a, ec a a = true) (f : α -> β) (g : α -> γ)
    (L : List α) (M1 : List β) (M2 : List γ) (hn : NodupB ea L)
    (h1 : forall a, a ∈ L -> f a ∈ M1) (h2 : forall a, a ∈ L -> g a ∈ M2)
    (hi : forall a b, a ∈ L -> b ∈ L -> f a = f b -> g a = g b -> a = b) :
    L.length <= M1.length * M2.length := by
  rw [← len_prodL M2 M1]
  refine inj_le ea (eqP eb ec) hreA (eqP_eq eb ec heqB heqC) (eqP_refl eb ec hreB hreC)
    (fun a => (f a, g a)) L (prodL M2 M1) hn
    (fun a ha => mem_prodL M2 (g a) (h2 a ha) M1 (f a) (h1 a ha)) (fun a b ha hb e => ?_)
  exact hi a b ha hb (congrArg Prod.fst e) (congrArg Prod.snd e)

end Found.Pnp368

#print axioms Found.Pnp368.erase_len
#print axioms Found.Pnp368.mem_erase
#print axioms Found.Pnp368.inj_le
#print axioms Found.Pnp368.eqL_eq
#print axioms Found.Pnp368.eqL_refl
#print axioms Found.Pnp368.eqP_eq
#print axioms Found.Pnp368.eqP_refl
#print axioms Found.Pnp368.len_app
#print axioms Found.Pnp368.len_map
#print axioms Found.Pnp368.mem_map'
#print axioms Found.Pnp368.len_prodL
#print axioms Found.Pnp368.mem_prodL
#print axioms Found.Pnp368.inj_le2
