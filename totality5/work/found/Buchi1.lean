/-
  Line automata ↔ MSO (Büchi–Elgot–Trakhtenbrot), part 1. found/Buchi1 —
  finite automata with Boolean start, transition and acceptance, and a list
  of states closed under the transitions (Good: finitely many reachable
  states); closure of the recognised languages under intersection
  (product), projection of a Boolean track, and complement through the
  subset construction on Boolean vectors over the state list.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Bu

/-! ## Boolean and list utilities (proved here: the core list lemmas use propext) -/

theorem or_t {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem and_t {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

theorem or_l {a : Bool} (b : Bool) (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_r (a : Bool) {b : Bool} (h : b = true) : (a || b) = true := by
  cases a with
  | true => rfl
  | false => exact h
theorem and_i {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

theorem not_t {a : Bool} : (!a) = true ↔ ¬ a = true := by
  cases a with
  | true => exact ⟨fun h => Bool.noConfusion h, fun h => absurd rfl h⟩
  | false => exact ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩

/-- ∃ i < n, p i, as a Boolean -/
def anyI (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => anyI p n || p n

theorem anyI_t (p : Nat → Bool) : (n : Nat) → anyI p n = true → ∃ i, i < n ∧ p i = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => (or_t h).elim (fun h => match anyI_t p n h with
      | ⟨i, hi, hp⟩ => ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), hp⟩) (fun h => ⟨n, Nat.lt_succ_self n, h⟩)

theorem t_anyI (p : Nat → Bool) : (n i : Nat) → i < n → p i = true → anyI p n = true
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h, hp => (TT'.le_cases (Nat.le_of_lt_succ h)).elim
      (fun e => or_r _ (e ▸ hp)) (fun hl => or_l _ (t_anyI p n i hl hp))
where
  TT'.le_cases {a b : Nat} (h : a ≤ b) : a = b ∨ a < b := by
    induction h with
    | refl => exact Or.inl rfl
    | step h _ => exact Or.inr (Nat.lt_succ_of_le h)

theorem le_cases {a b : Nat} (h : a ≤ b) : a = b ∨ a < b := t_anyI.TT'.le_cases h

def nthO {Q : Type} : List Q → Nat → Option Q
  | [], _ => none
  | q :: _, 0 => some q
  | _ :: l, i + 1 => nthO l i

def nthB : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => nthB l i

def len {Q : Type} : List Q → Nat
  | [] => 0
  | _ :: l => len l + 1

inductive Mem {Q : Type} (q : Q) : List Q → Prop where
  | head (l : List Q) : Mem q (q :: l)
  | tail (p : Q) {l : List Q} : Mem q l → Mem q (p :: l)

theorem mem_idx {Q : Type} {q : Q} : {l : List Q} → Mem q l → ∃ i, i < len l ∧ nthO l i = some q
  | _, .head l => ⟨0, Nat.succ_pos _, rfl⟩
  | _, .tail _ m => match mem_idx m with
    | ⟨i, hi, e⟩ => ⟨i + 1, Nat.succ_lt_succ hi, e⟩

theorem idx_mem {Q : Type} {q : Q} : (l : List Q) → (i : Nat) → nthO l i = some q → Mem q l
  | [], _, h => nomatch h
  | _ :: l, 0, h => (Option.some.inj h) ▸ .head l
  | p :: l, i + 1, h => .tail p (idx_mem l i h)

/-- the vector [f i, f (i+1), …] of length n -/
def vecFrom (f : Nat → Bool) (i : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => f i :: vecFrom f (i + 1) n

theorem nth_vecFrom (f : Nat → Bool) : (n i j : Nat) → j < n → nthB (vecFrom f i n) j = f (i + j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, 0, _ => rfl
  | n + 1, i, j + 1, h => by
    show nthB (vecFrom f (i + 1) n) j = f (i + (j + 1))
    rw [nth_vecFrom f n (i + 1) j (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]

theorem len_vecFrom (f : Nat → Bool) : (n i : Nat) → len (vecFrom f i n) = n
  | 0, _ => rfl
  | n + 1, i => congrArg (· + 1) (len_vecFrom f n (i + 1))

/-- all Boolean vectors of length n -/
def mapCons (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | l :: ls => (b :: l) :: mapCons b ls

def app2 : List (List Bool) → List (List Bool) → List (List Bool)
  | [], r => r
  | l :: ls, r => l :: app2 ls r

def allVec : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => app2 (mapCons false (allVec n)) (mapCons true (allVec n))

theorem mem_mapCons (b : Bool) {l : List Bool} : {ls : List (List Bool)} → Mem l ls → Mem (b :: l) (mapCons b ls)
  | _, .head _ => .head _
  | _, .tail _ m => .tail _ (mem_mapCons b m)

theorem mem_app2_l {l : List Bool} : {a : List (List Bool)} → (b : List (List Bool)) → Mem l a → Mem l (app2 a b)
  | _, _, .head _ => .head _
  | _, b, .tail _ m => .tail _ (mem_app2_l b m)

theorem mem_app2_r {l : List Bool} : (a : List (List Bool)) → {b : List (List Bool)} → Mem l b → Mem l (app2 a b)
  | [], _, m => m
  | _ :: a, _, m => .tail _ (mem_app2_r a m)

theorem mem_allVec : (l : List Bool) → Mem l (allVec (len l))
  | [] => .head _
  | false :: l => mem_app2_l _ (mem_mapCons false (mem_allVec l))
  | true :: l => mem_app2_r _ (mem_mapCons true (mem_allVec l))

def beqL : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: r => (a == b) && beqL l r

theorem beqL_t : (l r : List Bool) → beqL l r = true → l = r
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: l, b :: r, h => by
    have h' := and_t h
    have e : a = b := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h'.1
    rw [e, beqL_t l r h'.2]

theorem beqL_self : (l : List Bool) → beqL l l = true
  | [] => rfl
  | a :: l => and_i (by cases a <;> rfl) (beqL_self l)

/-! ## finite automata -/

structure FA (α : Type) where
  Q : Type
  enum : List Q
  start : Q → Bool
  δ : Q → α → Q → Bool
  acc : Q → Bool

variable {α β : Type}

inductive Run (A : FA α) : A.Q → List α → A.Q → Prop where
  | nil (q : A.Q) : Run A q [] q
  | cons {q q' q'' : A.Q} {a : α} {w : List α} : A.δ q a q' = true → Run A q' w q'' → Run A q (a :: w) q''

def accepts (A : FA α) (w : List α) : Prop := ∃ q q', A.start q = true ∧ Run A q w q' ∧ A.acc q' = true

/-- finitely many reachable states: the state list contains the start states and is closed -/
structure Good (A : FA α) : Prop where
  st : ∀ q, A.start q = true → Mem q A.enum
  cl : ∀ q a q', Mem q A.enum → A.δ q a q' = true → Mem q' A.enum

/-! ## intersection -/

def prod (A B : FA α) : FA α where
  Q := A.Q × B.Q
  enum := A.enum.flatMap (fun p => B.enum.map (fun q => (p, q)))
  start p := A.start p.1 && B.start p.2
  δ p a p' := A.δ p.1 a p'.1 && B.δ p.2 a p'.2
  acc p := A.acc p.1 && B.acc p.2

theorem run_prod {A B : FA α} : {p : (prod A B).Q} → {w : List α} → {p' : (prod A B).Q} →
    Run (prod A B) p w p' → Run A p.1 w p'.1 ∧ Run B p.2 w p'.2
  | _, _, _, .nil _ => ⟨.nil _, .nil _⟩
  | _, _, _, .cons h r => match run_prod r with
    | ⟨r1, r2⟩ => ⟨.cons (and_t h).1 r1, .cons (and_t h).2 r2⟩

theorem prod_run {A B : FA α} : {p : A.Q} → {q : B.Q} → {w : List α} → {p' : A.Q} → {q' : B.Q} →
    Run A p w p' → Run B q w q' → Run (prod A B) (p, q) w (p', q')
  | _, _, _, _, _, .nil _, .nil _ => .nil _
  | _, _, _, _, _, .cons h1 r1, .cons h2 r2 => .cons (and_i h1 h2) (prod_run r1 r2)

theorem accepts_prod (A B : FA α) (w : List α) : accepts (prod A B) w ↔ accepts A w ∧ accepts B w :=
  ⟨fun ⟨_, _, hs, r, ha⟩ => match run_prod r with
    | ⟨r1, r2⟩ => ⟨⟨_, _, (and_t hs).1, r1, (and_t ha).1⟩, ⟨_, _, (and_t hs).2, r2, (and_t ha).2⟩⟩,
   fun ⟨⟨p, p', hs1, r1, ha1⟩, ⟨q, q', hs2, r2, ha2⟩⟩ =>
    ⟨(p, q), (p', q'), and_i hs1 hs2, prod_run r1 r2, and_i ha1 ha2⟩⟩

theorem mem_flatMap_map {A B : Type} {p : A} {q : B} : {la : List A} → (lb : List B) → Mem p la → Mem q lb →
    Mem (p, q) (la.flatMap (fun p => lb.map (fun q => (p, q))))
  | _, lb, .head la, mq => by
    show Mem (p, q) (lb.map (fun q => (p, q)) ++ la.flatMap _)
    exact memApp_l (memMap mq)
  | _, lb, .tail x m, mq => by
    show Mem (p, q) (lb.map (fun q => (x, q)) ++ _)
    exact memApp_r _ (mem_flatMap_map lb m mq)
where
  memMap {C D : Type} {f : C → D} {c : C} : {l : List C} → Mem c l → Mem (f c) (l.map f)
    | _, .head _ => .head _
    | _, .tail _ m => .tail _ (memMap m)
  memApp_l {C : Type} {c : C} : {a : List C} → {b : List C} → Mem c a → Mem c (a ++ b)
    | _, _, .head _ => .head _
    | _, _, .tail _ m => .tail _ (memApp_l m)
  memApp_r {C : Type} {c : C} : (a : List C) → {b : List C} → Mem c b → Mem c (a ++ b)
    | [], _, m => m
    | _ :: a, _, m => .tail _ (memApp_r a m)

theorem good_prod {A B : FA α} (ga : Good A) (gb : Good B) : Good (prod A B) :=
  ⟨fun p h => mem_flatMap_map _ (ga.st _ (and_t h).1) (gb.st _ (and_t h).2),
   fun p _ _ m h => by
    have hm : Mem p.1 A.enum ∧ Mem p.2 B.enum := memPair m
    exact mem_flatMap_map _ (ga.cl _ _ _ hm.1 (and_t h).1) (gb.cl _ _ _ hm.2 (and_t h).2)⟩
where
  memPair {p : A.Q × B.Q} : {la : List A.Q} → Mem p (la.flatMap (fun x => B.enum.map (fun q => (x, q)))) →
      Mem p.1 la ∧ Mem p.2 B.enum := fun {la} m => by
    induction la with
    | nil => exact nomatch m
    | cons x la ih =>
      have split : ∀ {l1 l2 : List (A.Q × B.Q)}, Mem p (l1 ++ l2) → Mem p l1 ∨ Mem p l2 := by
        intro l1
        induction l1 with
        | nil => intro l2 m; exact Or.inr m
        | cons y l1 ih1 =>
          intro l2 m
          cases m with
          | head => exact Or.inl (.head _)
          | tail _ m => exact (ih1 m).elim (fun h => Or.inl (.tail _ h)) Or.inr
      have inMap : ∀ {l : List B.Q}, Mem p (l.map (fun q => (x, q))) → p.1 = x ∧ Mem p.2 l := by
        intro l
        induction l with
        | nil => intro m; exact nomatch m
        | cons q l ih2 =>
          intro m
          cases m with
          | head => exact ⟨rfl, .head _⟩
          | tail _ m => exact ⟨(ih2 m).1, .tail _ (ih2 m).2⟩
      cases split m with
      | inl h => exact ⟨(inMap h).1 ▸ .head _, (inMap h).2⟩
      | inr h => exact ⟨.tail _ (ih h).1, (ih h).2⟩

/-! ## projection of the first Boolean track -/

def proj (A : FA (α × List Bool)) : FA (α × List Bool) where
  Q := A.Q
  enum := A.enum
  start := A.start
  δ q x q' := A.δ q (x.1, false :: x.2) q' || A.δ q (x.1, true :: x.2) q'
  acc := A.acc

theorem good_proj {A : FA (α × List Bool)} (g : Good A) : Good (proj A) :=
  ⟨g.st, fun _ _ _ m h => (or_t h).elim (g.cl _ _ _ m) (g.cl _ _ _ m)⟩

/-- add a track: each letter gets one more bit, chosen by the track -/
def addTrack (bs : List Bool) : List (α × List Bool) → List (α × List Bool)
  | [] => []
  | x :: w => match bs with
    | [] => (x.1, false :: x.2) :: addTrack [] w
    | b :: bs => (x.1, b :: x.2) :: addTrack bs w

theorem proj_run {A : FA (α × List Bool)} : {q : A.Q} → {w : List (α × List Bool)} → {q' : A.Q} →
    Run (proj A) q w q' → ∃ bs, Run A q (addTrack bs w) q'
  | _, _, _, .nil _ => ⟨[], .nil _⟩
  | _, _, _, .cons h r => match proj_run r with
    | ⟨bs, r'⟩ => (or_t h).elim (fun h => ⟨false :: bs, .cons h r'⟩) (fun h => ⟨true :: bs, .cons h r'⟩)

theorem run_proj {A : FA (α × List Bool)} : (bs : List Bool) → {q : A.Q} → {w : List (α × List Bool)} →
    {q' : A.Q} → Run A q (addTrack bs w) q' → Run (proj A) q w q'
  | _, _, [], _, r => by cases r; exact .nil _
  | [], _, x :: w, _, r => by
    cases r with
    | cons h r => exact .cons (or_l _ h) (run_proj [] r)
  | b :: bs, _, x :: w, _, r => by
    cases r with
    | cons h r =>
      cases b with
      | false => exact .cons (or_l _ h) (run_proj bs r)
      | true => exact .cons (or_r _ h) (run_proj bs r)

theorem accepts_proj (A : FA (α × List Bool)) (w : List (α × List Bool)) :
    accepts (proj A) w ↔ ∃ bs, accepts A (addTrack bs w) :=
  ⟨fun ⟨q, q', hs, r, ha⟩ => match proj_run r with
    | ⟨bs, r'⟩ => ⟨bs, q, q', hs, r', ha⟩,
   fun ⟨bs, q, q', hs, r, ha⟩ => ⟨q, q', hs, run_proj bs r, ha⟩⟩

/-! ## subset construction on Boolean vectors, complement -/

section
variable (A : FA α)

def stAt (i : Nat) : Bool := match nthO A.enum i with
  | some q => A.start q
  | none => false

def accAt (i : Nat) : Bool := match nthO A.enum i with
  | some q => A.acc q
  | none => false

def δAt (a : α) (i j : Nat) : Bool := match nthO A.enum i, nthO A.enum j with
  | some p, some q => A.δ p a q
  | some _, none => false
  | none, _ => false

def dstep (S : List Bool) (a : α) : List Bool :=
  vecFrom (fun j => anyI (fun i => nthB S i && δAt A a i j) (len A.enum)) 0 (len A.enum)

def S0 : List Bool := vecFrom (stAt A) 0 (len A.enum)

def dacc (S : List Bool) : Bool := anyI (fun i => nthB S i && accAt A i) (len A.enum)

/-- the subset automaton, deterministic; with `flip` the complement -/
def det (flip : Bool) : FA α where
  Q := List Bool
  enum := allVec (len A.enum)
  start S := beqL S (S0 A)
  δ S a T := beqL T (dstep A S a)
  acc S := cond flip (!dacc A S) (dacc A S)

end

/-- the meaning of a vector: the states it marks -/
def mean (A : FA α) (S : List Bool) (q : A.Q) : Prop := ∃ i, i < len A.enum ∧ nthO A.enum i = some q ∧ nthB S i = true

theorem nthO_lt {Q : Type} : (l : List Q) → (i : Nat) → (q : Q) → nthO l i = some q → i < len l
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: l, i + 1, q, h => Nat.succ_lt_succ (nthO_lt l i q h)

theorem mean_step (A : FA α) (g : Good A) (S : List Bool) (a : α) (q' : A.Q) :
    mean A (dstep A S a) q' ↔ ∃ q, mean A S q ∧ A.δ q a q' = true := by
  constructor
  · intro ⟨j, hj, ej, hb⟩
    unfold dstep at hb
    rw [nth_vecFrom _ _ 0 j hj, Nat.zero_add] at hb
    match anyI_t _ _ hb with
    | ⟨i, hi, hp⟩ =>
      have hp' := and_t hp
      have hd : δAt A a i j = true := hp'.2
      unfold δAt at hd
      match ei : nthO A.enum i with
      | some p => rw [ei, ej] at hd; exact ⟨p, ⟨i, hi, ei, hp'.1⟩, hd⟩
      | none => rw [ei] at hd; exact Bool.noConfusion hd
  · intro ⟨q, ⟨i, hi, ei, hb⟩, hd⟩
    match mem_idx (g.cl q a q' (idx_mem _ i ei) hd) with
    | ⟨j, hj, ej⟩ =>
      refine ⟨j, hj, ej, ?_⟩
      unfold dstep
      rw [nth_vecFrom _ _ 0 j hj, Nat.zero_add]
      exact t_anyI _ _ i hi (and_i hb (by unfold δAt; rw [ei, ej]; exact hd))

theorem mean_S0 (A : FA α) (g : Good A) (q : A.Q) : mean A (S0 A) q ↔ A.start q = true := by
  constructor
  · intro ⟨i, hi, ei, hb⟩
    unfold S0 at hb
    rw [nth_vecFrom _ _ 0 i hi, Nat.zero_add] at hb
    unfold stAt at hb
    rw [ei] at hb
    exact hb
  · intro h
    match mem_idx (g.st q h) with
    | ⟨i, hi, ei⟩ => exact ⟨i, hi, ei, by unfold S0; rw [nth_vecFrom _ _ 0 i hi, Nat.zero_add]; unfold stAt; rw [ei]; exact h⟩

theorem mean_acc (A : FA α) (S : List Bool) : dacc A S = true ↔ ∃ q, mean A S q ∧ A.acc q = true := by
  constructor
  · intro h
    match anyI_t _ _ h with
    | ⟨i, hi, hp⟩ =>
      have hp' := and_t hp
      have ha : accAt A i = true := hp'.2
      unfold accAt at ha
      revert ha
      match ei : nthO A.enum i with
      | some q => intro ha; exact ⟨q, ⟨i, hi, ei, hp'.1⟩, ha⟩
      | none => intro ha; exact Bool.noConfusion ha
  · intro ⟨q, ⟨i, hi, ei, hb⟩, ha⟩
    exact t_anyI _ _ i hi (and_i hb (by unfold accAt; rw [ei]; exact ha))

/-- the deterministic run -/
def drun (A : FA α) (S : List Bool) : List α → List Bool
  | [] => S
  | a :: w => drun A (dstep A S a) w

theorem det_run (A : FA α) (fl : Bool) : {S : List Bool} → {w : List α} → {T : List Bool} →
    Run (det A fl) S w T → T = drun A S w
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons h r => (det_run A fl r).trans (congrArg (fun S => drun A S _) (beqL_t _ _ h))

theorem run_det (A : FA α) (fl : Bool) : (S : List Bool) → (w : List α) → Run (det A fl) S w (drun A S w)
  | S, [] => Run.nil (A := det A fl) S
  | S, a :: w => .cons (beqL_self (dstep A S a)) (run_det A fl _ w)

theorem mean_drun (A : FA α) (g : Good A) : (w : List α) → (S : List Bool) → (q' : A.Q) →
    mean A (drun A S w) q' ↔ ∃ q, mean A S q ∧ Run A q w q'
  | [], S, q' => ⟨fun h => ⟨q', h, .nil _⟩, fun ⟨_, h, r⟩ => by cases r; exact h⟩
  | a :: w, S, q' => by
    show mean A (drun A (dstep A S a) w) q' ↔ _
    refine (mean_drun A g w (dstep A S a) q').trans ?_
    constructor
    · intro ⟨q1, h1, r⟩
      match (mean_step A g S a q1).1 h1 with
      | ⟨q, hq, hd⟩ => exact ⟨q, hq, .cons hd r⟩
    · intro ⟨q, hq, r⟩
      cases r with
      | cons hd r => exact ⟨_, (mean_step A g S a _).2 ⟨q, hq, hd⟩, r⟩

theorem det_accepts (A : FA α) (g : Good A) (w : List α) :
    dacc A (drun A (S0 A) w) = true ↔ accepts A w := by
  refine (mean_acc A _).trans ?_
  constructor
  · intro ⟨q', hm, ha⟩
    match (mean_drun A g w (S0 A) q').1 hm with
    | ⟨q, hq, r⟩ => exact ⟨q, q', (mean_S0 A g q).1 hq, r, ha⟩
  · intro ⟨q, q', hs, r, ha⟩
    exact ⟨q', (mean_drun A g w (S0 A) q').2 ⟨q, (mean_S0 A g q).2 hs, r⟩, ha⟩

theorem accepts_det (A : FA α) (fl : Bool) (w : List α) :
    accepts (det A fl) w ↔ (det A fl).acc (drun A (S0 A) w) = true :=
  ⟨fun ⟨S, T, hs, r, ha⟩ => by
    have e1 : S = S0 A := beqL_t _ _ hs
    rw [e1] at r
    rw [det_run A fl r] at ha
    exact ha,
   fun h => ⟨S0 A, _, beqL_self _, run_det A fl _ w, h⟩⟩

def compl (A : FA α) : FA α := det A true

theorem accepts_compl (A : FA α) (g : Good A) (w : List α) : accepts (compl A) w ↔ ¬ accepts A w := by
  unfold compl
  refine (accepts_det A true w).trans (not_t.trans ⟨fun h a => h ((det_accepts A g w).2 a), fun h a => h ((det_accepts A g w).1 a)⟩)

theorem len_dstep (A : FA α) (S : List Bool) (a : α) : len (dstep A S a) = len A.enum := by
  unfold dstep
  exact len_vecFrom _ _ _

theorem good_det (A : FA α) (fl : Bool) : Good (det A fl) :=
  ⟨fun S h => by
    have e : S = S0 A := beqL_t _ _ h
    rw [e]
    have := mem_allVec (S0 A)
    unfold S0 at this ⊢
    rw [len_vecFrom] at this
    exact this,
   fun S a T _ h => by
    have e : T = dstep A S a := beqL_t _ _ h
    rw [e]
    show Mem (dstep A S a) (allVec (len A.enum))
    rw [← len_dstep A S a]
    exact mem_allVec _⟩

end Bu

end Found

#print axioms Found.Bu.accepts_prod
#print axioms Found.Bu.good_prod
#print axioms Found.Bu.accepts_proj
#print axioms Found.Bu.good_proj
#print axioms Found.Bu.mean_step
#print axioms Found.Bu.det_accepts
#print axioms Found.Bu.accepts_compl
#print axioms Found.Bu.good_det
#print axioms Found.Bu.nth_vecFrom
#print axioms Found.Bu.anyI_t
#print axioms Found.Bu.t_anyI
#print axioms Found.Bu.mem_idx
#print axioms Found.Bu.idx_mem
#print axioms Found.Bu.mem_allVec
#print axioms Found.Bu.len_vecFrom
#print axioms Found.Bu.len_dstep
#print axioms Found.Bu.mean_S0
#print axioms Found.Bu.mean_acc
#print axioms Found.Bu.le_cases
#print axioms Found.Bu.mean_drun
#print axioms Found.Bu.or_t
#print axioms Found.Bu.and_t
#print axioms Found.Bu.or_l
#print axioms Found.Bu.or_r
#print axioms Found.Bu.and_i
#print axioms Found.Bu.not_t
#print axioms Found.Bu.mem_mapCons
#print axioms Found.Bu.mem_app2_l
#print axioms Found.Bu.mem_app2_r
#print axioms Found.Bu.beqL_t
#print axioms Found.Bu.beqL_self
#print axioms Found.Bu.run_prod
#print axioms Found.Bu.prod_run
#print axioms Found.Bu.mem_flatMap_map
#print axioms Found.Bu.proj_run
#print axioms Found.Bu.run_proj
#print axioms Found.Bu.nthO_lt
#print axioms Found.Bu.det_run
#print axioms Found.Bu.run_det
#print axioms Found.Bu.accepts_det
