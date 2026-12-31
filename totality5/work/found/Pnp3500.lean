/-
  T330 piece 3500. found/Pnp3500 -- chain 3, step c5d-12c: an explicit bound on the codes of all suffix products.
  The product prodL' l of vectors (Pnp3311) has |V| times as many rows for each vector V in front (len_prod), every
  row has one entry per vector and each entry comes from its vector (row_ok). So if Vs has at most k vectors, each with
  at most a >= 1 entries coding at most c, the product of every suffix of Vs codes at most
  pB a c k = a^k (2R + 2) + 2 with R = k (2c + 2) + 2 (prod_code), which is the hypothesis of vb_prodT (Pnp3498).
    * len_mapL, len_bindL, mem_app_inv, mem_bind_inv, mem_map_inv, le_of_eq_le', len_prod, row_ok, pR, pB, suf_len, suf_mem,
      allLe_mem, prod_code.
  CIC dependence: none.
-/
import found.Pnp3498
import found.Pnp3202
namespace Found.Pnp3500
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV)
open Found.Pnp2999 (AllLe vcL_le)
open Found.Pnp3311 (tTy)
open Found.Pnp3479 (Suf mem_suf len_suf)
open LibAccFqRounds (mapL bindL)
open LibAccProdBad (prodL')

theorem len_mapL {A B : Type} (f : A -> B) : forall l : List A, (mapL f l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_mapL f l)

theorem len_bindL {A B : Type} (f : A -> List B) (m : Nat) (h : forall x, (f x).length <= m) :
    forall l : List A, (bindL f l).length <= l.length * m
  | [] => Nat.zero_le _
  | x :: l => by
    show (f x ++ bindL f l).length <= (l.length + 1) * m
    rw [Found.Pnp2467.len_app, Nat.succ_mul, Nat.add_comm (l.length * m) m]
    exact Nat.add_le_add (h x) (len_bindL f m h l)

theorem mem_app_inv {A : Type} {y : A} (b : List A) : forall a : List A, List.Mem y (List.append a b) -> Or (List.Mem y a) (List.Mem y b)
  | [], h => Or.inr h
  | _ :: a, .head _ => Or.inl (.head _)
  | z :: a, .tail _ h => match mem_app_inv b a h with
    | Or.inl h' => Or.inl (.tail z h')
    | Or.inr h' => Or.inr h'

theorem mem_bind_inv {A B : Type} (f : A -> List B) {y : B} : forall l : List A, List.Mem y (bindL f l) ->
    Exists fun x => List.Mem x l /\ List.Mem y (f x)
  | [], h => nomatch h
  | x :: l, h => match mem_app_inv (bindL f l) (f x) h with
    | Or.inl h' => ⟨x, .head _, h'⟩
    | Or.inr h' => match mem_bind_inv f l h' with
      | ⟨x', hx, hy⟩ => ⟨x', .tail x hx, hy⟩

theorem mem_map_inv {A B : Type} (f : A -> B) {y : B} : forall l : List A, List.Mem y (mapL f l) ->
    Exists fun x => List.Mem x l /\ f x = y
  | [], h => nomatch h
  | x :: _, .head _ => ⟨x, .head _, rfl⟩
  | x :: l, .tail _ h => match mem_map_inv f l h with
    | ⟨x', hx, e⟩ => ⟨x', .tail x hx, e⟩

theorem le_of_eq_le' (x y z : Nat) (e : x = y) (h : y <= z) : x <= z := e ▸ h

/-- **the number of rows of a product.** -/
theorem len_prod (a : Nat) : forall l : List (List (List (List Nat))), (forall V, List.Mem V l -> V.length <= a) ->
    (prodL' l).length <= a ^ l.length
  | [], _ => Nat.le_refl _
  | V :: l, h => by
    show (bindL (fun t => mapL (fun s => t :: s) (prodL' l)) V).length <= a ^ l.length * a
    have hl := len_prod a l (fun W hW => h W (.tail V hW))
    refine Nat.le_trans (len_bindL _ (a ^ l.length) (fun t => le_of_eq_le' _ _ _ (len_mapL _ _) hl) V) ?_
    rw [Nat.mul_comm (a ^ l.length) a]
    exact Nat.mul_le_mul_right _ (h V (.head l))

/-- **every row has one entry per vector, each from its vector.** -/
theorem row_ok (c : Nat) : forall l : List (List (List (List Nat))),
    (forall V, List.Mem V l -> forall t, List.Mem t V -> (cV (vc tTy t)).length <= c) ->
    forall s, List.Mem s (prodL' l) -> s.length = l.length /\ AllLe (vc tTy) c s
  | [], _, s, h => by
    have h' : List.Mem s [([] : List (List (List Nat)))] := h
    cases h' with
    | head => exact ⟨rfl, True.intro⟩
    | tail _ h2 => cases h2
  | V :: l, hV, s, h =>
    match mem_bind_inv (fun t => mapL (fun s => t :: s) (prodL' l)) V h with
    | ⟨t, ht, hs⟩ => match mem_map_inv (fun s => t :: s) (prodL' l) hs with
      | ⟨s', hs', e⟩ => by
        have ih := row_ok c l (fun W hW => hV W (.tail V hW)) s' hs'
        rw [← e]
        exact ⟨congrArg Nat.succ ih.1, hV V (.head l) t ht, ih.2⟩

/-- the row code bound. -/
def pR (c k : Nat) : Nat := k * (c + c + 2) + 2

/-- the product code bound. -/
def pB (a c k : Nat) : Nat := a ^ k * (pR c k + pR c k + 2) + 2

theorem suf_len {A : Type} (u L : List A) (h : Suf u L) : u.length <= L.length :=
  match h with
  | ⟨v, e⟩ => e ▸ len_suf u v

theorem suf_mem {A : Type} (u L : List A) (h : Suf u L) (x : A) (hx : List.Mem x u) : List.Mem x L :=
  match h with
  | ⟨v, e⟩ => e ▸ Found.Pnp3155.mem_app_r u hx v

theorem allLe_mem {A : Type} (f : A -> V) (m : Nat) (P : List A) (h : forall s, List.Mem s P -> (cV (f s)).length <= m) :
    AllLe f m P := by
  induction P with
  | nil => exact True.intro
  | cons s P ih => exact ⟨h s (.head P), ih (fun s' hs' => h s' (.tail s hs'))⟩

/-- **the codes of all suffix products are at most pB a c k.** -/
theorem prod_code (a c k : Nat) (ha : 1 <= a) (Vs : List (List (List (List Nat)))) (hk : Vs.length <= k)
    (hV : forall V, List.Mem V Vs -> V.length <= a /\ forall t, List.Mem t V -> (cV (vc tTy t)).length <= c) :
    forall l, Suf l Vs -> (cV (vc (.list (.list tTy)) (prodL' l))).length <= pB a c k := by
  intro l hl
  have hlk : l.length <= k := Nat.le_trans (suf_len l Vs hl) hk
  have hV' : forall V, List.Mem V l -> V.length <= a /\ forall t, List.Mem t V -> (cV (vc tTy t)).length <= c :=
    fun V hV0 => hV V (suf_mem l Vs hl V hV0)
  have hrow : forall s, List.Mem s (prodL' l) -> (cV (vc (.list tTy) s)).length <= pR c k := fun s hs =>
    match row_ok c l (fun V hV0 => (hV' V hV0).2) s hs with
    | ⟨e, hA⟩ => Nat.le_trans (vcL_le (vc tTy) c s hA)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (e ▸ hlk)) 2)
  have hnum : (prodL' l).length <= a ^ k :=
    Nat.le_trans (len_prod a l (fun V hV0 => (hV' V hV0).1)) (Found.Pnp3202.pow_mono a l.length ha k hlk)
  exact Nat.le_trans (vcL_le (vc (.list tTy)) (pR c k) (prodL' l) (allLe_mem _ _ _ hrow))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hnum) 2)

end Found.Pnp3500

#print axioms Found.Pnp3500.len_mapL
#print axioms Found.Pnp3500.len_bindL
#print axioms Found.Pnp3500.mem_app_inv
#print axioms Found.Pnp3500.mem_bind_inv
#print axioms Found.Pnp3500.mem_map_inv
#print axioms Found.Pnp3500.le_of_eq_le'
#print axioms Found.Pnp3500.len_prod
#print axioms Found.Pnp3500.row_ok
#print axioms Found.Pnp3500.suf_len
#print axioms Found.Pnp3500.suf_mem
#print axioms Found.Pnp3500.allLe_mem
#print axioms Found.Pnp3500.prod_code
