/-
  T330 piece 2455. found/Pnp2455 -- literal occurrences of a CNF (M8, Sig3Lang bridge step 2).

  Variable indices of a Sigma_3-SAT instance can be exponential in its length, so the bridge assigns values to
  literal occurrences (positions in the flat list joinL f) instead of variables. For three occurrence vectors A, B, C
  the occurrence of literal l at position j reads pick (tag l) (A_j) (B_j) (C_j) (pv3), and cnfO evaluates the CNF with
  these values. If every occurrence reads the value of an assignment alpha at its variable, cnfO is cnfT alpha
  (cnfO_eq). consK k X O checks that occurrences of the same variable of kind k (tag 0, tag 1, tag >= 2) carry the same
  value in X (consL_true, consL_intro); fst k X v O reads the value of the first occurrence of v, which is the value of
  every occurrence when X is consistent (fst_val). mapV g O writes g at the variable of every occurrence, which is
  consistent for every kind (cons_mapV) and is read back by asg (asg_mapV).
    * pick, kind, qv, band_true, beqB, beqB_eq, beqB_refl, qv_eq, qv_kind, qv_refl, OccG, At, occ_at, occ_intro,
      at_app_l, at_app_r, occ_app, litV, pv3, clO, cnfO, clO_eq, cnfO_eq, cAll, cAll_true, cAll_intro, consL, consL_true,
      consL_intro, consK, fst, fst_val, mapV, len_mapV, asg_pre, asg_mapV, cons_mapV.
  CIC dependence: none.
-/
import found.Pnp2454

namespace Found.Pnp2455

set_option autoImplicit false

open LibAccCoEdCnf (Lit litT clT cnfT joinL)
open Found.Pnp191 (asg)

def pick : Nat -> Bool -> Bool -> Bool -> Bool
  | 0, a, _, _ => a
  | 1, _, b, _ => b
  | _ + 2, _, _, c => c

def kind : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | _ + 2 => 2

/-- Same variable, of kind k. -/
def qv (k : Nat) (v v' : Prod Nat Nat) : Bool := Nat.beq (kind v.1) k && (Nat.beq v.1 v'.1 && Nat.beq v.2 v'.2)

theorem band_true : forall a b : Bool, (a && b) = true -> a = true /\ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

def beqB : Bool -> Bool -> Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

theorem beqB_eq : forall a b : Bool, beqB a b = true -> a = b
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h
  | false, false, _ => rfl

theorem beqB_refl : forall a : Bool, beqB a a = true
  | true => rfl
  | false => rfl

theorem qv_eq (k : Nat) (v v' : Prod Nat Nat) (h : qv k v v' = true) : v = v' := by
  cases v with
  | mk a b =>
    cases v' with
    | mk a' b' =>
      have h' : (Nat.beq (kind a) k && (Nat.beq a a' && Nat.beq b b')) = true := h
      have ⟨_, h2⟩ := band_true _ _ h'
      have ⟨h3, h4⟩ := band_true _ _ h2
      rw [LibMod.beq_true h3, LibMod.beq_true h4]

theorem qv_kind (k : Nat) (v v' : Prod Nat Nat) (h : qv k v v' = true) : kind v.1 = k :=
  LibMod.beq_true (band_true _ _ h).1

theorem qv_refl (v : Prod Nat Nat) : qv (kind v.1) v v = true := by
  show (Nat.beq (kind v.1) (kind v.1) && (Nat.beq v.1 v.1 && Nat.beq v.2 v.2)) = true
  rw [LibMod.beq_self, LibMod.beq_self, LibMod.beq_self]
  try rfl

/-- P holds at every occurrence of O, positions counted from k. -/
def OccG (P : Nat -> Lit -> Prop) : List Lit -> Nat -> Prop
  | [], _ => True
  | l :: O, k => P k l /\ OccG P O (k + 1)

/-- l occurs at position j of O (positions from k). -/
def At (j : Nat) (l : Lit) : List Lit -> Nat -> Prop
  | [], _ => False
  | l' :: O, k => (j = k /\ l = l') \/ At j l O (k + 1)

theorem occ_at (P : Nat -> Lit -> Prop) : forall (O : List Lit) (k j : Nat) (l : Lit), OccG P O k -> At j l O k -> P j l
  | [], _, _, _, _, h => h.elim
  | _ :: O, k, j, l, hg, h => by
    cases h with
    | inl e =>
      rw [e.1, e.2]
      exact hg.1
    | inr h' => exact occ_at P O (k + 1) j l hg.2 h'

theorem occ_intro (P : Nat -> Lit -> Prop) : forall (O : List Lit) (k : Nat),
    (forall j l, At j l O k -> P j l) -> OccG P O k
  | [], _, _ => True.intro
  | l :: O, k, h => ⟨h k l (Or.inl ⟨rfl, rfl⟩), occ_intro P O (k + 1) (fun j l' h' => h j l' (Or.inr h'))⟩

theorem at_app_l (j : Nat) (l : Lit) (O2 : List Lit) : forall (O1 : List Lit) (k : Nat), At j l O1 k -> At j l (O1 ++ O2) k
  | [], _, h => h.elim
  | _ :: O1, k, h => by
    cases h with
    | inl e => exact Or.inl e
    | inr h' => exact Or.inr (at_app_l j l O2 O1 (k + 1) h')

theorem at_app_r (j : Nat) (l : Lit) (O2 : List Lit) : forall (O1 : List Lit) (k : Nat),
    At j l O2 (k + O1.length) -> At j l (O1 ++ O2) k
  | [], _, h => h
  | _ :: O1, k, h => by
    have e : k + (O1.length + 1) = k + 1 + O1.length := by lib_nat
    have h' : At j l O2 (k + 1 + O1.length) := by
      rw [<- e]
      exact h
    exact Or.inr (at_app_r j l O2 O1 (k + 1) h')

theorem occ_app (P : Nat -> Lit -> Prop) (O1 O2 : List Lit) (k : Nat) (h : OccG P (O1 ++ O2) k) :
    OccG P O1 k /\ OccG P O2 (k + O1.length) :=
  ⟨occ_intro P O1 k (fun j l a => occ_at P _ k j l h (at_app_l j l O2 O1 k a)),
   occ_intro P O2 _ (fun j l a => occ_at P _ k j l h (at_app_r j l O2 O1 k a))⟩

def litV (l : Lit) (v : Bool) : Bool := cond l.1 v (!v)

def pv3 (A B C : List Bool) (j : Nat) (l : Lit) : Bool := pick l.2.1 (asg A j) (asg B j) (asg C j)

def clO (A B C : List Bool) : List Lit -> Nat -> Bool
  | [], _ => false
  | l :: c, k => litV l (pv3 A B C k l) || clO A B C c (k + 1)

def cnfO (A B C : List Bool) : List (List Lit) -> Nat -> Bool
  | [], _ => true
  | c :: f, k => clO A B C c k && cnfO A B C f (k + c.length)

theorem clO_eq (A B C : List Bool) (α : Prod Nat Nat -> Bool) : forall (c : List Lit) (k : Nat),
    OccG (fun j l => pv3 A B C j l = α l.2) c k -> clO A B C c k = clT α c
  | [], _, _ => rfl
  | l :: c, k, h => by
    have e1 : clO A B C c (k + 1) = clT α c := clO_eq A B C α c (k + 1) h.2
    show (litV l (pv3 A B C k l) || clO A B C c (k + 1)) = (litT α l || clT α c)
    rw [e1, h.1]
    try rfl

theorem cnfO_eq (A B C : List Bool) (α : Prod Nat Nat -> Bool) : forall (f : List (List Lit)) (k : Nat),
    OccG (fun j l => pv3 A B C j l = α l.2) (joinL f) k -> cnfO A B C f k = cnfT α f
  | [], _, _ => rfl
  | c :: f, k, h => by
    have ⟨h1, h2⟩ := occ_app _ c (joinL f) k h
    show (clO A B C c k && cnfO A B C f (k + c.length)) = (clT α c && cnfT α f)
    rw [clO_eq A B C α c k h1, cnfO_eq A B C α f (k + c.length) h2]
    try rfl

def cAll (k : Nat) (X : List Bool) (v : Prod Nat Nat) (w : Bool) : List Lit -> Nat -> Bool
  | [], _ => true
  | l :: O, j => (!(qv k v l.2) || beqB (asg X j) w) && cAll k X v w O (j + 1)

theorem cAll_true (k : Nat) (X : List Bool) (v : Prod Nat Nat) (w : Bool) : forall (O : List Lit) (j : Nat),
    cAll k X v w O j = true -> OccG (fun j' l' => qv k v l'.2 = true -> asg X j' = w) O j
  | [], _, _ => True.intro
  | l :: O, j, h => by
    have ⟨h1, h2⟩ := band_true _ _ h
    refine ⟨fun hq => ?_, cAll_true k X v w O (j + 1) h2⟩
    rw [hq] at h1
    exact beqB_eq _ _ h1

theorem cAll_intro (k : Nat) (X : List Bool) (v : Prod Nat Nat) (w : Bool) : forall (O : List Lit) (j : Nat),
    OccG (fun j' l' => qv k v l'.2 = true -> asg X j' = w) O j -> cAll k X v w O j = true
  | [], _, _ => rfl
  | l :: O, j, h => by
    have e2 : cAll k X v w O (j + 1) = true := cAll_intro k X v w O (j + 1) h.2
    show ((!(qv k v l.2) || beqB (asg X j) w) && cAll k X v w O (j + 1)) = true
    rw [e2]
    cases hq : qv k v l.2 with
    | false => rfl
    | true =>
      rw [h.1 hq, beqB_refl]
      try rfl

def consL (k : Nat) (X : List Bool) (Oa : List Lit) : List Lit -> Nat -> Bool
  | [], _ => true
  | l :: O, j => cAll k X l.2 (asg X j) Oa 0 && consL k X Oa O (j + 1)

theorem consL_true (k : Nat) (X : List Bool) (Oa : List Lit) : forall (O : List Lit) (j : Nat), consL k X Oa O j = true ->
    OccG (fun j l => OccG (fun j' l' => qv k l.2 l'.2 = true -> asg X j' = asg X j) Oa 0) O j
  | [], _, _ => True.intro
  | l :: O, j, h => by
    have ⟨h1, h2⟩ := band_true _ _ h
    exact ⟨cAll_true k X l.2 (asg X j) Oa 0 h1, consL_true k X Oa O (j + 1) h2⟩

theorem consL_intro (k : Nat) (X : List Bool) (Oa : List Lit) : forall (O : List Lit) (j : Nat),
    OccG (fun j l => OccG (fun j' l' => qv k l.2 l'.2 = true -> asg X j' = asg X j) Oa 0) O j -> consL k X Oa O j = true
  | [], _, _ => rfl
  | l :: O, j, h => by
    show (cAll k X l.2 (asg X j) Oa 0 && consL k X Oa O (j + 1)) = true
    rw [cAll_intro k X l.2 (asg X j) Oa 0 h.1, consL_intro k X Oa O (j + 1) h.2]
    try rfl

def consK (k : Nat) (X : List Bool) (O : List Lit) : Bool := consL k X O O 0

def fst (k : Nat) (X : List Bool) (v : Prod Nat Nat) : List Lit -> Nat -> Bool
  | [], _ => false
  | l :: O, j => cond (qv k v l.2) (asg X j) (fst k X v O (j + 1))

theorem fst_val (k : Nat) (X : List Bool) (v : Prod Nat Nat) (w : Bool) : forall (O : List Lit) (j0 j : Nat) (l : Lit),
    OccG (fun j' l' => qv k v l'.2 = true -> asg X j' = w) O j0 -> At j l O j0 -> qv k v l.2 = true ->
    fst k X v O j0 = w
  | [], _, _, _, _, h, _ => h.elim
  | l' :: O, j0, j, l, hg, ha, hq => by
    show cond (qv k v l'.2) (asg X j0) (fst k X v O (j0 + 1)) = w
    cases hq' : qv k v l'.2 with
    | true => exact hg.1 hq'
    | false =>
      cases ha with
      | inl e =>
        rw [e.2] at hq
        rw [hq] at hq'
        exact Bool.noConfusion hq'
      | inr ha' => exact fst_val k X v w O (j0 + 1) j l hg.2 ha' hq

def mapV (g : Prod Nat Nat -> Bool) : List Lit -> List Bool
  | [] => []
  | l :: O => g l.2 :: mapV g O

theorem len_mapV (g : Prod Nat Nat -> Bool) : forall O : List Lit, (mapV g O).length = O.length
  | [] => rfl
  | _ :: O => congrArg (· + 1) (len_mapV g O)

theorem asg_pre : forall (pre s : List Bool) (i : Nat), asg (pre ++ s) (i + pre.length) = asg s i
  | [], _, _ => rfl
  | _ :: pre, s, i => asg_pre pre s i

theorem asg_mapV (g : Prod Nat Nat -> Bool) (r : List Bool) : forall (O : List Lit) (j0 j : Nat) (l : Lit) (pre : List Bool),
    pre.length = j0 -> At j l O j0 -> asg (pre ++ (mapV g O ++ r)) j = g l.2
  | [], _, _, _, _, _, h => h.elim
  | l' :: O, j0, j, l, pre, hp, ha => by
    cases ha with
    | inl e =>
      rw [e.1, e.2, <- hp]
      have t := asg_pre pre (g l'.2 :: (mapV g O ++ r)) 0
      rw [Nat.zero_add] at t
      exact t
    | inr ha' =>
      have hp' : (pre ++ [g l'.2]).length = j0 + 1 := by
        rw [Found.Pnp2398.len_appG, hp]
        rfl
      have t := asg_mapV g r O (j0 + 1) j l (pre ++ [g l'.2]) hp' ha'
      rw [Found.Pnp2436.bassoc] at t
      exact t

theorem cons_mapV (k : Nat) (g : Prod Nat Nat -> Bool) (r : List Bool) (O : List Lit) :
    consK k (mapV g O ++ r) O = true := by
  refine consL_intro k _ O O 0 (occ_intro _ O 0 (fun j l ha => occ_intro _ O 0 (fun j' l' ha' hq => ?_)))
  have e1 := asg_mapV g r O 0 j l [] rfl ha
  have e2 := asg_mapV g r O 0 j' l' [] rfl ha'
  have e3 : l.2 = l'.2 := qv_eq k _ _ hq
  show asg ([] ++ (mapV g O ++ r)) j' = asg ([] ++ (mapV g O ++ r)) j
  rw [e1, e2, e3]

end Found.Pnp2455

#print axioms Found.Pnp2455.band_true
#print axioms Found.Pnp2455.beqB_eq
#print axioms Found.Pnp2455.beqB_refl
#print axioms Found.Pnp2455.qv_eq
#print axioms Found.Pnp2455.qv_kind
#print axioms Found.Pnp2455.qv_refl
#print axioms Found.Pnp2455.occ_at
#print axioms Found.Pnp2455.occ_intro
#print axioms Found.Pnp2455.at_app_l
#print axioms Found.Pnp2455.at_app_r
#print axioms Found.Pnp2455.occ_app
#print axioms Found.Pnp2455.clO_eq
#print axioms Found.Pnp2455.cnfO_eq
#print axioms Found.Pnp2455.cAll_true
#print axioms Found.Pnp2455.cAll_intro
#print axioms Found.Pnp2455.consL_true
#print axioms Found.Pnp2455.consL_intro
#print axioms Found.Pnp2455.fst_val
#print axioms Found.Pnp2455.len_mapV
#print axioms Found.Pnp2455.asg_pre
#print axioms Found.Pnp2455.asg_mapV
#print axioms Found.Pnp2455.cons_mapV
