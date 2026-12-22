/-
  T330 piece 2512. found/Pnp2512 -- a concrete circuit MCSP for form (i) of H67, step 1: NAND circuits, their
  enumeration, and the exact MCSP decision.
  Form (i) of Pnp2507 needs a concrete problem P; Oliveira-Santhanam 2018 Thm 20(ii) is about MCSP for general circuits
  (original checked). A NAND circuit on n inputs is a list of gates (i, j); gate k reads wires i, j < n + k (WFC) of
  the wire list x ++ (earlier gate values) and outputs !(w_i && w_j) (runN). Its table on n inputs lists the value of
  wire o over allBits n (tabN). enumC n s k lists exactly the well-formed gate lists of length s starting at position
  k (enum_iff). mcspN n s T decides whether some NAND circuit with at most s gates has table T at some wire
  (mcsp_iff, both directions).
    * NG, runN, MemL, anyL, any_iff, rng, mem_rng, bindL, mem_bind, mapL, mem_map, pairsL, mem_pairs, WFC, enumC,
      enum_iff, beqB, eqLB, eqLB_iff, tabN, mcspN, mcsp_iff.
  CIC dependence: none.
-/
import found.Pnp679
import lib.acc.AccRestrict
namespace Found.Pnp2512
set_option autoImplicit false
open Found.Pnp679 (rdW)

abbrev NG := Prod Nat Nat

/-- Run NAND gates on the wire list vs. -/
def runN : List Bool -> List NG -> List Bool
  | vs, [] => vs
  | vs, g :: C => runN (vs ++ [!(rdW vs g.1 && rdW vs g.2)]) C

def MemL {A : Type} (a : A) : List A -> Prop
  | [] => False
  | b :: l => a = b \/ MemL a l

def anyL {A : Type} (p : A -> Bool) : List A -> Bool
  | [] => false
  | a :: l => p a || anyL p l

theorem any_iff {A : Type} (p : A -> Bool) : forall l : List A, anyL p l = true <-> Exists fun a => MemL a l /\ p a = true
  | [] => ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => False.elim h⟩
  | b :: l => by
    constructor
    · intro h
      cases e : p b with
      | true => exact ⟨b, Or.inl rfl, e⟩
      | false =>
        have h' : anyL p l = true := by
          have t : (p b || anyL p l) = true := h
          rw [e] at t; exact t
        match (any_iff p l).mp h' with
        | ⟨a, ha, pa⟩ => exact ⟨a, Or.inr ha, pa⟩
    · intro ⟨a, ha, pa⟩
      show (p b || anyL p l) = true
      cases ha with
      | inl e => rw [← e, pa]; rfl
      | inr hm => rw [(any_iff p l).mpr ⟨a, hm, pa⟩]; cases p b <;> rfl

def rng : Nat -> List Nat
  | 0 => []
  | k + 1 => k :: rng k

theorem mem_rng : forall (k i : Nat), MemL i (rng k) <-> i < k
  | 0, i => ⟨fun h => False.elim h, fun h => False.elim (Nat.not_lt_zero i h)⟩
  | k + 1, i => by
    constructor
    · intro h
      cases h with
      | inl e => rw [e]; exact Nat.lt_succ_self k
      | inr hm => exact Nat.lt_succ_of_lt ((mem_rng k i).mp hm)
    · intro h
      cases Nat.lt_or_ge i k with
      | inl hl => exact Or.inr ((mem_rng k i).mpr hl)
      | inr hg => exact Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ h) hg)

def mapL {A B : Type} (f : A -> B) : List A -> List B
  | [] => []
  | a :: l => f a :: mapL f l

theorem mem_map {A B : Type} (f : A -> B) : forall (l : List A) (b : B),
    MemL b (mapL f l) <-> Exists fun a => MemL a l /\ b = f a
  | [], _ => ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => False.elim h⟩
  | a :: l, b => by
    constructor
    · intro h
      cases h with
      | inl e => exact ⟨a, Or.inl rfl, e⟩
      | inr hm => match (mem_map f l b).mp hm with
        | ⟨c, hc, e⟩ => exact ⟨c, Or.inr hc, e⟩
    · intro ⟨c, hc, e⟩
      cases hc with
      | inl e' => rw [e'] at e; rw [e]; exact Or.inl rfl
      | inr hm => exact Or.inr ((mem_map f l b).mpr ⟨c, hm, e⟩)

theorem mem_app {A : Type} (b : A) : forall l m : List A, MemL b (l ++ m) <-> MemL b l \/ MemL b m
  | [], m => ⟨fun h => Or.inr h, fun h => match h with | Or.inl h' => False.elim h' | Or.inr h' => h'⟩
  | a :: l, m => by
    constructor
    · intro h
      cases h with
      | inl e => exact Or.inl (Or.inl e)
      | inr hm => match (mem_app b l m).mp hm with
        | Or.inl h1 => exact Or.inl (Or.inr h1)
        | Or.inr h2 => exact Or.inr h2
    · intro h
      cases h with
      | inl h1 => cases h1 with
        | inl e => exact Or.inl e
        | inr hm => exact Or.inr ((mem_app b l m).mpr (Or.inl hm))
      | inr h2 => exact Or.inr ((mem_app b l m).mpr (Or.inr h2))

def bindL {A B : Type} (f : A -> List B) : List A -> List B
  | [] => []
  | a :: l => f a ++ bindL f l

theorem mem_bind {A B : Type} (f : A -> List B) : forall (l : List A) (b : B),
    MemL b (bindL f l) <-> Exists fun a => MemL a l /\ MemL b (f a)
  | [], _ => ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => False.elim h⟩
  | a :: l, b => by
    constructor
    · intro h
      match (mem_app b (f a) (bindL f l)).mp h with
      | Or.inl h1 => exact ⟨a, Or.inl rfl, h1⟩
      | Or.inr h2 => match (mem_bind f l b).mp h2 with
        | ⟨c, hc, hb⟩ => exact ⟨c, Or.inr hc, hb⟩
    · intro ⟨c, hc, hb⟩
      cases hc with
      | inl e => rw [e] at hb; exact (mem_app b (f a) (bindL f l)).mpr (Or.inl hb)
      | inr hm => exact (mem_app b (f a) (bindL f l)).mpr (Or.inr ((mem_bind f l b).mpr ⟨c, hm, hb⟩))

def pairsL (m : Nat) : List NG := bindL (fun i => mapL (fun j => (i, j)) (rng m)) (rng m)

theorem mem_pairs (m : Nat) (g : NG) : MemL g (pairsL m) <-> g.1 < m /\ g.2 < m := by
  constructor
  · intro h
    match (mem_bind _ (rng m) g).mp h with
    | ⟨i, hi, hg⟩ => match (mem_map _ (rng m) g).mp hg with
      | ⟨j, hj, e⟩ => rw [e]; exact ⟨(mem_rng m i).mp hi, (mem_rng m j).mp hj⟩
  · intro ⟨h1, h2⟩
    exact (mem_bind _ (rng m) g).mpr ⟨g.1, (mem_rng m g.1).mpr h1, (mem_map _ (rng m) g).mpr ⟨g.2, (mem_rng m g.2).mpr h2, rfl⟩⟩

/-- Gate at position k reads only wires below n + k. -/
def WFC (n : Nat) : Nat -> List NG -> Prop
  | _, [] => True
  | k, g :: C => (g.1 < n + k /\ g.2 < n + k) /\ WFC n (k + 1) C

/-- All well-formed gate lists of length s starting at position k. -/
def enumC (n : Nat) : Nat -> Nat -> List (List NG)
  | 0, _ => [[]]
  | s + 1, k => bindL (fun g => mapL (fun C => g :: C) (enumC n s (k + 1))) (pairsL (n + k))

theorem enum_iff (n : Nat) : forall (s k : Nat) (C : List NG), MemL C (enumC n s k) <-> C.length = s /\ WFC n k C
  | 0, _, C => by
    constructor
    · intro h
      cases h with
      | inl e => rw [e]; exact ⟨rfl, True.intro⟩
      | inr hm => exact False.elim hm
    · intro ⟨hl, _⟩
      cases C with
      | nil => exact Or.inl rfl
      | cons _ _ => exact Nat.noConfusion hl
  | s + 1, k, C => by
    constructor
    · intro h
      match (mem_bind _ (pairsL (n + k)) C).mp h with
      | ⟨g, hg, hC⟩ => match (mem_map _ (enumC n s (k + 1)) C).mp hC with
        | ⟨D, hD, e⟩ =>
          rw [e]
          have ih := (enum_iff n s (k + 1) D).mp hD
          exact ⟨congrArg Nat.succ ih.1, (mem_pairs (n + k) g).mp hg, ih.2⟩
    · intro ⟨hl, hw⟩
      cases C with
      | nil => exact Nat.noConfusion hl
      | cons g D =>
        exact (mem_bind _ (pairsL (n + k)) (g :: D)).mpr ⟨g, (mem_pairs (n + k) g).mpr hw.1,
          (mem_map _ (enumC n s (k + 1)) (g :: D)).mpr ⟨D, (enum_iff n s (k + 1) D).mpr
            ⟨Nat.succ.inj hl, hw.2⟩, rfl⟩⟩

def beqB (a b : Bool) : Bool := cond a b (!b)

def eqLB : List Bool -> List Bool -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => beqB a b && eqLB l m

theorem eqLB_iff : forall l m : List Bool, eqLB l m = true <-> l = m
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | a :: l, b :: m => by
    constructor
    · intro h
      have t : (beqB a b && eqLB l m) = true := h
      cases a <;> cases b
      · rw [(eqLB_iff l m).mp t]
      · exact Bool.noConfusion t
      · exact Bool.noConfusion t
      · rw [(eqLB_iff l m).mp t]
    · intro h
      cases h
      show (beqB a a && eqLB l l) = true
      rw [(eqLB_iff l l).mpr rfl]
      cases a <;> rfl

/-- The table of wire o of C on n inputs, in the order of allBits n. -/
def tabN (n : Nat) (C : List NG) (o : Nat) : List Bool :=
  mapL (fun x => rdW (runN x C) o) (LibAccRestrict.allBits n)

/-- Some NAND circuit with at most s gates has table T at some wire. -/
def mcspN (n s : Nat) (T : List Bool) : Bool :=
  anyL (fun k => anyL (fun C => anyL (fun o => eqLB (tabN n C o) T) (rng (n + k))) (enumC n k 0)) (rng (s + 1))

/-- **mcspN decides circuit MCSP exactly.** -/
theorem mcsp_iff (n s : Nat) (T : List Bool) : mcspN n s T = true <->
    Exists fun C : List NG => Exists fun o : Nat =>
      C.length <= s /\ WFC n 0 C /\ o < n + C.length /\ tabN n C o = T := by
  constructor
  · intro h
    match (any_iff _ (rng (s + 1))).mp h with
    | ⟨k, hk, h1⟩ => match (any_iff _ (enumC n k 0)).mp h1 with
      | ⟨C, hC, h2⟩ => match (any_iff _ (rng (n + k))).mp h2 with
        | ⟨o, ho, h3⟩ =>
          have e := (enum_iff n k 0 C).mp hC
          have hl : C.length <= s := by rw [e.1]; exact Nat.le_of_lt_succ ((mem_rng (s + 1) k).mp hk)
          have ho' : o < n + C.length := by rw [e.1]; exact (mem_rng (n + k) o).mp ho
          exact ⟨C, o, hl, e.2, ho', (eqLB_iff _ _).mp h3⟩
  · intro ⟨C, o, hl, hw, ho, ht⟩
    exact (any_iff _ (rng (s + 1))).mpr ⟨C.length, (mem_rng (s + 1) C.length).mpr (Nat.lt_succ_of_le hl),
      (any_iff _ (enumC n C.length 0)).mpr ⟨C, (enum_iff n C.length 0 C).mpr ⟨rfl, hw⟩,
        (any_iff _ (rng (n + C.length))).mpr ⟨o, (mem_rng _ o).mpr ho, (eqLB_iff _ _).mpr ht⟩⟩⟩

end Found.Pnp2512

#print axioms Found.Pnp2512.any_iff
#print axioms Found.Pnp2512.mem_rng
#print axioms Found.Pnp2512.mem_map
#print axioms Found.Pnp2512.mem_app
#print axioms Found.Pnp2512.mem_bind
#print axioms Found.Pnp2512.mem_pairs
#print axioms Found.Pnp2512.enum_iff
#print axioms Found.Pnp2512.eqLB_iff
#print axioms Found.Pnp2512.mcsp_iff
