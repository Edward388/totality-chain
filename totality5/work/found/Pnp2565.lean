/-
  T330 piece 2565. found/Pnp2565 -- W53 attack (d), step D3a: directional derivatives on the Boolean cube.
  cd L C x is the XOR of C over the subcube spanned at x by setting the variables of the list L to true. It is linear
  (cd_xor), and if C depends only on the variables in K (Dep K C), the directions L are distinct (ND L) and one of them
  is outside K, then cd L C vanishes (cd_zero). By counting (len_le: distinct members of K are at most |K|), every
  function of at most d variables has vanishing derivative along d+1 distinct directions (cd_small), and so does an
  XOR of such functions (cd_xorL).
    * setT, cd, ND, Dep, set_ne, set_eq, cd_xor, cd_dep, cd_zero, ers, ers_len, ers_mem, len_le, out_of, cd_small,
      xorL, cd_xorL.
  CIC dependence: none.
-/
import found.Pnp2564
namespace Found.Pnp2565
set_option autoImplicit false
open Found.Pnp2564 (xor_swap4)

def setT (x : Nat -> Bool) (j : Nat) (i : Nat) : Bool := cond (Nat.beq i j) true (x i)

def cd : List Nat -> ((Nat -> Bool) -> Bool) -> (Nat -> Bool) -> Bool
  | [], C, x => C x
  | j :: L, C, x => xor (cd L C x) (cd L C (setT x j))

def ND : List Nat -> Prop
  | [] => True
  | j :: L => Not (List.Mem j L) /\ ND L

def Dep (K : List Nat) (C : (Nat -> Bool) -> Bool) : Prop :=
  forall x y : Nat -> Bool, (forall i, List.Mem i K -> x i = y i) -> C x = C y

theorem beq_ne' {k t : Nat} (h : k ≠ t) : Nat.beq k t = false :=
  match hb : Nat.beq k t with
  | true => absurd (LibMod.beq_true hb) h
  | false => rfl

theorem set_ne (x : Nat -> Bool) (j i : Nat) (h : i ≠ j) : setT x j i = x i := by
  show cond (Nat.beq i j) true (x i) = x i
  rw [beq_ne' h]; rfl

theorem beq_self : forall i : Nat, Nat.beq i i = true
  | 0 => rfl
  | i + 1 => beq_self i

theorem set_eq (x : Nat -> Bool) (j : Nat) : setT x j j = true := by
  show cond (Nat.beq j j) true (x j) = true
  rw [beq_self]; rfl

theorem cd_xor (A B : (Nat -> Bool) -> Bool) : forall (L : List Nat) (x : Nat -> Bool),
    cd L (fun y => xor (A y) (B y)) x = xor (cd L A x) (cd L B x)
  | [], _ => rfl
  | j :: L, x => by
    show xor (cd L (fun y => xor (A y) (B y)) x) (cd L (fun y => xor (A y) (B y)) (setT x j)) =
      xor (xor (cd L A x) (cd L A (setT x j))) (xor (cd L B x) (cd L B (setT x j)))
    rw [cd_xor A B L x, cd_xor A B L (setT x j), xor_swap4]

theorem set_agree (x y : Nat -> Bool) (j i : Nat) (h : i ≠ j -> x i = y i) : setT x j i = setT y j i := by
  show cond (Nat.beq i j) true (x i) = cond (Nat.beq i j) true (y i)
  cases hb : Nat.beq i j with
  | true => rfl
  | false => exact h (fun e => by rw [e, beq_self] at hb; exact Bool.noConfusion hb)

theorem cd_dep (K : List Nat) (C : (Nat -> Bool) -> Bool) (hC : Dep K C) : forall (L : List Nat) (x y : Nat -> Bool),
    (forall i, (List.Mem i K \/ List.Mem i L) -> x i = y i) -> cd L C x = cd L C y
  | [], x, y, h => hC x y (fun i hi => h i (Or.inl hi))
  | j :: L, x, y, h => by
    show xor (cd L C x) (cd L C (setT x j)) = xor (cd L C y) (cd L C (setT y j))
    have h1 : forall i, (List.Mem i K \/ List.Mem i L) -> x i = y i := fun i hi => match hi with
      | Or.inl a => h i (Or.inl a)
      | Or.inr b => h i (Or.inr (List.Mem.tail _ b))
    rw [cd_dep K C hC L x y h1,
      cd_dep K C hC L (setT x j) (setT y j) (fun i hi => set_agree x y j i (fun _ => h1 i hi))]

theorem cd_zero (K : List Nat) (C : (Nat -> Bool) -> Bool) (hC : Dep K C) : forall (L : List Nat), ND L ->
    forall j, List.Mem j L -> Not (List.Mem j K) -> forall x, cd L C x = false
  | [], _, _, hj, _, _ => nomatch hj
  | i :: L, hnd, j, hj, hk, x => by
    show xor (cd L C x) (cd L C (setT x i)) = false
    cases hj with
    | head =>
      rw [cd_dep K C hC L x (setT x i) (fun q hq => (set_ne x i q (fun e => by
        rw [e] at hq
        cases hq with
        | inl a => exact hk a
        | inr b => exact hnd.1 b)).symm)]
      cases cd L C (setT x i) <;> rfl
    | tail _ h' =>
      rw [cd_zero K C hC L hnd.2 j h' hk x, cd_zero K C hC L hnd.2 j h' hk (setT x i)]
      rfl

/-- Remove one occurrence of j. -/
def ers (j : Nat) : List Nat -> List Nat
  | [] => []
  | k :: K => cond (Nat.beq k j) K (k :: ers j K)

theorem ers_len (j : Nat) : forall K : List Nat, List.Mem j K -> (ers j K).length + 1 = K.length
  | [], h => nomatch h
  | k :: K, h => by
    show (cond (Nat.beq k j) K (k :: ers j K)).length + 1 = K.length + 1
    cases hb : Nat.beq k j with
    | true => rfl
    | false =>
      show (ers j K).length + 1 + 1 = K.length + 1
      cases h with
      | head => rw [beq_self] at hb; exact Bool.noConfusion hb
      | tail _ h' => rw [ers_len j K h']

theorem ers_mem (j i : Nat) (hij : i ≠ j) : forall K : List Nat, List.Mem i K -> List.Mem i (ers j K)
  | [], h => nomatch h
  | k :: K, h => by
    show List.Mem i (cond (Nat.beq k j) K (k :: ers j K))
    cases hb : Nat.beq k j with
    | true =>
      cases h with
      | head => exact absurd (LibMod.beq_true hb) hij
      | tail _ h' => exact h'
    | false =>
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (ers_mem j i hij K h')

/-- Distinct members of K number at most |K|. -/
theorem len_le : forall (L K : List Nat), ND L -> (forall i, List.Mem i L -> List.Mem i K) -> L.length ≤ K.length
  | [], _, _, _ => Nat.zero_le _
  | j :: L, K, hnd, h => by
    have hj : List.Mem j K := h j (List.Mem.head _)
    have ih := len_le L (ers j K) hnd.2 (fun i hi => ers_mem j i (fun e => hnd.1 (by rw [<- e]; exact hi)) K
      (h i (List.Mem.tail _ hi)))
    show L.length + 1 ≤ K.length
    rw [<- ers_len j K hj]
    exact Nat.succ_le_succ ih

/-- Some member of L is outside K when |K| < |L| and L is distinct (no decision procedure needed: by recursion). -/
theorem out_of : forall (L K : List Nat), ND L -> K.length < L.length -> exists j, List.Mem j L /\ Not (List.Mem j K)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | j :: L, K, hnd, h => by
    cases memB j K with
    | inl hm =>
      have hlt : (ers j K).length < L.length := by
        apply Nat.lt_of_succ_lt_succ
        show (ers j K).length + 1 < L.length + 1
        rw [ers_len j K hm]; exact h
      obtain ⟨i, hi, hni⟩ := out_of L (ers j K) hnd.2 hlt
      refine ⟨i, List.Mem.tail _ hi, fun hk => hni (ers_mem j i (fun e => hnd.1 (by rw [<- e]; exact hi)) K hk)⟩
    | inr hn => exact ⟨j, List.Mem.head _, hn⟩
where
  memB : forall (j : Nat) (K : List Nat), List.Mem j K \/ Not (List.Mem j K)
    | _, [] => Or.inr (fun h => nomatch h)
    | j, k :: K => by
      cases hb : Nat.beq j k with
      | true => rw [LibMod.beq_true hb]; exact Or.inl (List.Mem.head _)
      | false =>
        cases memB j K with
        | inl h => exact Or.inl (List.Mem.tail _ h)
        | inr h => exact Or.inr (fun hm => by
            cases hm with
            | head => rw [beq_self] at hb; exact Bool.noConfusion hb
            | tail _ h' => exact h h')

/-- A function of at most d variables has vanishing derivative along d+1 distinct directions. -/
theorem cd_small (K : List Nat) (C : (Nat -> Bool) -> Bool) (hC : Dep K C) (L : List Nat) (hnd : ND L)
    (hl : K.length < L.length) (x : Nat -> Bool) : cd L C x = false := by
  obtain ⟨j, hj, hk⟩ := out_of L K hnd hl
  exact cd_zero K C hC L hnd j hj hk x

def xorL (Ts : List ((Nat -> Bool) -> Bool)) (x : Nat -> Bool) : Bool :=
  match Ts with
  | [] => false
  | T :: Ts => xor (T x) (xorL Ts x)

theorem cd_false (L : List Nat) : forall x : Nat -> Bool, cd L (fun _ => false) x = false := by
  induction L with
  | nil => intro _; rfl
  | cons j L ih => intro x; show xor (cd L (fun _ => false) x) (cd L (fun _ => false) (setT x j)) = false; rw [ih, ih]; rfl

theorem cd_congr (C D : (Nat -> Bool) -> Bool) (h : forall y, C y = D y) : forall (L : List Nat) (x : Nat -> Bool),
    cd L C x = cd L D x
  | [], x => h x
  | j :: L, x => by
    show xor (cd L C x) (cd L C (setT x j)) = xor (cd L D x) (cd L D (setT x j))
    rw [cd_congr C D h L x, cd_congr C D h L (setT x j)]

/-- An XOR of functions each of at most d variables has vanishing derivative along d+1 distinct directions. -/
theorem cd_xorL (d : Nat) (L : List Nat) (hnd : ND L) (hl : d < L.length) :
    forall (Ts : List ((Nat -> Bool) -> Bool)), (forall T, List.Mem T Ts -> exists K, K.length ≤ d /\ Dep K T) ->
    forall x, cd L (xorL Ts) x = false
  | [], _, x => cd_false L x
  | T :: Ts, h, x => by
    obtain ⟨K, hK, hD⟩ := h T (List.Mem.head _)
    rw [cd_congr (xorL (T :: Ts)) (fun y => xor (T y) (xorL Ts y)) (fun _ => rfl) L x, cd_xor,
      cd_small K T hD L hnd (Nat.lt_of_le_of_lt hK hl) x,
      cd_xorL d L hnd hl Ts (fun T' hT' => h T' (List.Mem.tail _ hT')) x]
    rfl

end Found.Pnp2565

#print axioms Found.Pnp2565.beq_ne'
#print axioms Found.Pnp2565.set_ne
#print axioms Found.Pnp2565.beq_self
#print axioms Found.Pnp2565.set_eq
#print axioms Found.Pnp2565.cd_xor
#print axioms Found.Pnp2565.set_agree
#print axioms Found.Pnp2565.cd_dep
#print axioms Found.Pnp2565.cd_zero
#print axioms Found.Pnp2565.ers_len
#print axioms Found.Pnp2565.ers_mem
#print axioms Found.Pnp2565.len_le
#print axioms Found.Pnp2565.out_of
#print axioms Found.Pnp2565.cd_small
#print axioms Found.Pnp2565.cd_false
#print axioms Found.Pnp2565.cd_congr
#print axioms Found.Pnp2565.cd_xorL
