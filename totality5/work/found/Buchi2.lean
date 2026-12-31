/-
  Line automata ↔ MSO, part 2. found/Buchi2 — monadic second-order logic of
  words with set variables only (atoms X ⊆ Y, Sing X, X < Y, every position
  of X has a letter in p; ¬, ∧, ∃X; de Bruijn indices), words with k
  Boolean tracks for the free variables, automata for the atoms, and the
  theorem MSO → automata: every formula with free variables below k is
  recognised on the tracked words by a finite automaton (mso_to_fa).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Buchi1

namespace Found

namespace Bu

variable {α : Type}

inductive Fm (α : Type) where
  | sub : Nat → Nat → Fm α
  | sing : Nat → Fm α
  | lt : Nat → Nat → Fm α
  | lab : (α → Bool) → Nat → Fm α
  | neg : Fm α → Fm α
  | and : Fm α → Fm α → Fm α
  | ex : Fm α → Fm α

abbrev Val := Nat → Nat → Bool

def cons (S : Nat → Bool) (ν : Val) : Val
  | 0 => S
  | j + 1 => ν j

def sat : List α → Val → Fm α → Prop
  | w, ν, .sub X Y => ∀ i, i < len w → ν X i = true → ν Y i = true
  | w, ν, .sing X => ∃ i, i < len w ∧ ν X i = true ∧ ∀ j, j < len w → ν X j = true → j = i
  | w, ν, .lt X Y => ∀ i j, i < len w → j < len w → ν X i = true → ν Y j = true → i < j
  | w, ν, .lab p X => ∀ i a, nthO w i = some a → ν X i = true → p a = true
  | w, ν, .neg φ => ¬ sat w ν φ
  | w, ν, .and φ ψ => sat w ν φ ∧ sat w ν ψ
  | w, ν, .ex φ => ∃ S, sat w (cons S ν) φ

/-- the free variables are below k -/
def Bnd : Fm α → Nat → Prop
  | .sub X Y, k => X < k ∧ Y < k
  | .sing X, k => X < k
  | .lt X Y, k => X < k ∧ Y < k
  | .lab _ X, k => X < k
  | .neg φ, k => Bnd φ k
  | .and φ ψ, k => Bnd φ k ∧ Bnd ψ k
  | .ex φ, k => Bnd φ (k + 1)

def shv (ν : Val) : Val := fun j i => ν j (i + 1)

/-- the word with k tracks -/
def extW : List α → Val → Nat → List (α × List Bool)
  | [], _, _ => []
  | a :: w, ν, k => (a, vecFrom (fun j => ν j 0) 0 k) :: extW w (shv ν) k

theorem vecFrom_congr {f g : Nat → Bool} : (n i : Nat) → (∀ j, i ≤ j → j < i + n → f j = g j) →
    vecFrom f i n = vecFrom g i n
  | 0, _, _ => rfl
  | n + 1, i, h => by
    show f i :: vecFrom f (i + 1) n = g i :: vecFrom g (i + 1) n
    rw [h i (Nat.le_refl i) (Nat.lt_add_of_pos_right (Nat.succ_pos n)),
      vecFrom_congr n (i + 1) (fun j h1 h2 => h j (Nat.le_trans (Nat.le_succ i) h1)
        (by rw [Nat.add_assoc, Nat.add_comm 1 n] at h2; exact h2))]

theorem extW_congr : (w : List α) → (ν μ : Val) → (k : Nat) → (∀ j, j < k → ∀ i, ν j i = μ j i) →
    extW w ν k = extW w μ k
  | [], _, _, _, _ => rfl
  | a :: w, ν, μ, k, h => by
    show (a, vecFrom _ 0 k) :: extW w (shv ν) k = (a, vecFrom _ 0 k) :: extW w (shv μ) k
    rw [vecFrom_congr k 0 (fun j _ hj => h j (by rw [Nat.zero_add] at hj; exact hj) 0),
      extW_congr w (shv ν) (shv μ) k (fun j hj i => h j hj (i + 1))]

theorem vecFrom_shift (f : Nat → Bool) : (k i : Nat) → vecFrom f (i + 1) k = vecFrom (fun j => f (j + 1)) i k
  | 0, _ => rfl
  | k + 1, i => by
    show f (i + 1) :: vecFrom f (i + 1 + 1) k = f (i + 1) :: vecFrom (fun j => f (j + 1)) (i + 1) k
    rw [vecFrom_shift f k (i + 1)]

/-- adding the track of S in front -/
theorem addTrack_extW : (w : List α) → (S : Nat → Bool) → (ν : Val) → (k : Nat) →
    addTrack (vecFrom S 0 (len w)) (extW w ν k) = extW w (cons S ν) (k + 1)
  | [], _, _, _ => rfl
  | a :: w, S, ν, k => by
    show (a, S 0 :: vecFrom (fun j => ν j 0) 0 k) :: addTrack (vecFrom S 1 (len w)) (extW w (shv ν) k) =
      (a, vecFrom (fun j => cons S ν j 0) 0 (k + 1)) :: extW w (shv (cons S ν)) (k + 1)
    have e1 : vecFrom (fun j => cons S ν j 0) 0 (k + 1) = S 0 :: vecFrom (fun j => ν j 0) 0 k := by
      show S 0 :: vecFrom (fun j => cons S ν j 0) 1 k = _
      rw [vecFrom_shift]; rfl
    rw [e1, vecFrom_shift, addTrack_extW w (fun j => S (j + 1)) (shv ν) k]
    exact congrArg _ (extW_congr w _ _ (k + 1) (fun j _ i => by cases j <;> rfl))

/-- and every track list of the right length comes from a set -/
theorem addTrack_any : (w : List α) → (bs : List Bool) → (ν : Val) → (k : Nat) →
    addTrack bs (extW w ν k) = extW w (cons (nthB bs) ν) (k + 1)
  | [], _, _, _ => rfl
  | a :: w, [], ν, k => by
    show (a, false :: vecFrom (fun j => ν j 0) 0 k) :: addTrack [] (extW w (shv ν) k) = _
    rw [addTrack_any w [] (shv ν) k]
    show _ = (a, vecFrom (fun j => cons (nthB []) ν j 0) 0 (k + 1)) :: extW w (shv (cons (nthB []) ν)) (k + 1)
    have e1 : vecFrom (fun j => cons (nthB []) ν j 0) 0 (k + 1) = false :: vecFrom (fun j => ν j 0) 0 k := by
      show nthB [] 0 :: vecFrom (fun j => cons (nthB []) ν j 0) 1 k = _
      rw [vecFrom_shift]; rfl
    rw [e1]
    exact congrArg _ (extW_congr w _ _ (k + 1) (fun j _ i => by cases j <;> rfl))
  | a :: w, b :: bs, ν, k => by
    show (a, b :: vecFrom (fun j => ν j 0) 0 k) :: addTrack bs (extW w (shv ν) k) = _
    rw [addTrack_any w bs (shv ν) k]
    show _ = (a, vecFrom (fun j => cons (nthB (b :: bs)) ν j 0) 0 (k + 1)) :: extW w (shv (cons (nthB (b :: bs)) ν)) (k + 1)
    have e1 : vecFrom (fun j => cons (nthB (b :: bs)) ν j 0) 0 (k + 1) = b :: vecFrom (fun j => ν j 0) 0 k := by
      show nthB (b :: bs) 0 :: vecFrom (fun j => cons (nthB (b :: bs)) ν j 0) 1 k = _
      rw [vecFrom_shift]; rfl
    rw [e1]
    exact congrArg _ (extW_congr w _ _ (k + 1) (fun j _ i => by cases j <;> rfl))

/-! ## semantics depends only on the positions of the word -/

theorem nth_vec0 (ν : Val) (k X : Nat) (h : X < k) : nthB (vecFrom (fun j => ν j 0) 0 k) X = ν X 0 := by
  rw [nth_vecFrom _ k 0 X h, Nat.zero_add]

/-! ## runs from a state -/

def AF (A : FA α) (q : A.Q) (u : List α) : Prop := ∃ q', Run A q u q' ∧ A.acc q' = true

theorem af_nil (A : FA α) (q : A.Q) : AF A q [] ↔ A.acc q = true :=
  ⟨fun ⟨_, r, h⟩ => by cases r; exact h, fun h => ⟨q, .nil q, h⟩⟩

theorem af_cons (A : FA α) (q : A.Q) (x : α) (u : List α) :
    AF A q (x :: u) ↔ ∃ q', A.δ q x q' = true ∧ AF A q' u :=
  ⟨fun ⟨_, r, h⟩ => by cases r with
    | cons hd r => exact ⟨_, hd, _, r, h⟩,
   fun ⟨_, hd, q'', r, h⟩ => ⟨q'', .cons hd r, h⟩⟩

theorem accepts_af (A : FA α) (u : List α) : accepts A u ↔ ∃ q, A.start q = true ∧ AF A q u :=
  ⟨fun ⟨q, q', hs, r, h⟩ => ⟨q, hs, q', r, h⟩, fun ⟨q, hs, q', r, h⟩ => ⟨q, q', hs, r, h⟩⟩

def bitX (X : Nat) (x : α × List Bool) : Bool := nthB x.2 X

theorem bit_head (a : α) (ν : Val) {k X : Nat} (h : X < k) :
    bitX X (a, vecFrom (fun j => ν j 0) 0 k) = ν X 0 := nth_vec0 ν k X h

theorem all_cons {P : Nat → Prop} (n : Nat) : (∀ i, i < n + 1 → P i) ↔ P 0 ∧ ∀ i, i < n → P (i + 1) :=
  ⟨fun h => ⟨h 0 (Nat.succ_pos n), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩,
   fun ⟨h0, h⟩ i hi => match i with
    | 0 => h0
    | i + 1 => h i (Nat.lt_of_succ_lt_succ hi)⟩

/-! ## one-state automata: a test on every letter -/

def autT (t : (α × List Bool) → Bool) : FA (α × List Bool) where
  Q := Unit
  enum := [()]
  start _ := true
  δ _ x _ := t x
  acc _ := true

def AllB (t : (α × List Bool) → Bool) : List (α × List Bool) → Prop
  | [] => True
  | x :: u => t x = true ∧ AllB t u

theorem af_autT (t : (α × List Bool) → Bool) : (u : List (α × List Bool)) → AF (autT t) () u ↔ AllB t u
  | [] => ⟨fun _ => trivial, fun _ => (af_nil (autT t) ()).2 rfl⟩
  | x :: u => (af_cons (autT t) () x u).trans
      ⟨fun ⟨(), h, a⟩ => ⟨h, (af_autT t u).1 a⟩, fun ⟨h, a⟩ => ⟨(), h, (af_autT t u).2 a⟩⟩

theorem accepts_autT (t : (α × List Bool) → Bool) (u : List (α × List Bool)) : accepts (autT t) u ↔ AllB t u :=
  (accepts_af _ u).trans ⟨fun ⟨(), _, a⟩ => (af_autT t u).1 a, fun h => ⟨(), rfl, (af_autT t u).2 h⟩⟩

theorem good_autT (t : (α × List Bool) → Bool) : Good (autT t) :=
  ⟨fun () _ => .head _, fun () _ () _ _ => .head _⟩

theorem sub_atom (X Y : Nat) {k : Nat} (hX : X < k) (hY : Y < k) : (w : List α) → (ν : Val) →
    (AllB (fun x => !bitX X x || bitX Y x) (extW w ν k) ↔ sat w ν (.sub X Y))
  | [], _ => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩
  | a :: w, ν => by
    show (!bitX X (a, _) || bitX Y (a, _)) = true ∧ AllB _ (extW w (shv ν) k) ↔
      ∀ i, i < len w + 1 → ν X i = true → ν Y i = true
    rw [bit_head a ν hX, bit_head a ν hY]
    refine Iff.trans ?_ (all_cons (P := fun i => ν X i = true → ν Y i = true) (len w)).symm
    refine ⟨fun ⟨h0, h⟩ => ⟨fun hx => ?_, (sub_atom X Y hX hY w (shv ν)).1 h⟩,
      fun ⟨h0, h⟩ => ⟨?_, (sub_atom X Y hX hY w (shv ν)).2 h⟩⟩
    · rw [hx] at h0; exact h0
    · cases e : ν X 0 with
      | false => rfl
      | true => rw [h0 e]; rfl

theorem lab_atom (p : α → Bool) (X : Nat) {k : Nat} (hX : X < k) : (w : List α) → (ν : Val) →
    (AllB (fun x => !bitX X x || p x.1) (extW w ν k) ↔ sat w ν (.lab p X))
  | [], _ => ⟨fun _ _ _ h => (nomatch h), fun _ => trivial⟩
  | a :: w, ν => by
    show (!bitX X (a, _) || p a) = true ∧ AllB _ (extW w (shv ν) k) ↔
      ∀ i b, nthO (a :: w) i = some b → ν X i = true → p b = true
    rw [bit_head a ν hX]
    constructor
    · intro ⟨h0, h⟩ i b hb hx
      match i, hb with
      | 0, hb =>
        have e : a = b := Option.some.inj hb
        rw [hx] at h0; rw [← e]; exact h0
      | i + 1, hb => exact (lab_atom p X hX w (shv ν)).1 h i b hb hx
    · intro h
      refine ⟨?_, (lab_atom p X hX w (shv ν)).2 (fun i b hb hx => h (i + 1) b hb hx)⟩
      cases e : ν X 0 with
      | false => rfl
      | true => rw [h 0 a rfl e]; rfl

/-! ## two-state atoms -/

inductive S2 where
  | a : S2
  | b : S2

def isA : S2 → Bool
  | .a => true
  | .b => false

def isB : S2 → Bool
  | .a => false
  | .b => true

/-- Sing X: exactly one position in X -/
def autSing (X : Nat) : FA (α × List Bool) where
  Q := S2
  enum := [.a, .b]
  start := isA
  δ q x q' := match q, q' with
    | .a, .a => !bitX X x
    | .a, .b => bitX X x
    | .b, .b => !bitX X x
    | .b, .a => false
  acc := isB

/-- X < Y: every position of X is before every position of Y -/
def autLt (X Y : Nat) : FA (α × List Bool) where
  Q := S2
  enum := [.a, .b]
  start := isA
  δ q x q' := match q, q' with
    | .a, .a => !bitX Y x
    | .a, .b => bitX Y x && !bitX X x
    | .b, .b => !bitX X x
    | .b, .a => false
  acc _ := true

theorem good_S2 (A : FA (α × List Bool)) (hq : A.Q = S2) (he : HEq A.enum [S2.a, S2.b]) : Good A := by
  cases A with
  | mk Q enum st δ acc =>
    cases hq
    cases he
    exact ⟨fun q _ => match q with
      | .a => .head _
      | .b => .tail _ (.head _),
     fun _ _ q' _ _ => match q' with
      | .a => .head _
      | .b => .tail _ (.head _)⟩

theorem bne {b : Bool} : (!b) = true ↔ b = false := by
  cases b with
  | true => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false => exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem sing_b (X : Nat) {k : Nat} (hX : X < k) : (w : List α) → (ν : Val) →
    (AF (autSing X) .b (extW w ν k) ↔ ∀ i, i < len w → ν X i = false)
  | [], _ => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => (af_nil (autSing X) .b).2 rfl⟩
  | a :: w, ν => by
    refine (af_cons (autSing X) .b _ _).trans ?_
    refine Iff.trans ?_ (all_cons (P := fun i => ν X i = false) (len w)).symm
    constructor
    · intro ⟨q', h, r⟩
      match q', h with
      | .b, h =>
        have h' : (!bitX X (a, vecFrom (fun j => ν j 0) 0 k)) = true := h
        rw [bit_head a ν hX] at h'
        exact ⟨bne.1 h', (sing_b X hX w (shv ν)).1 r⟩
      | .a, h => exact Bool.noConfusion h
    · intro ⟨h0, h⟩
      refine ⟨.b, ?_, (sing_b X hX w (shv ν)).2 h⟩
      show (!bitX X (a, vecFrom (fun j => ν j 0) 0 k)) = true
      rw [bit_head a ν hX, h0]; rfl

theorem sing_a (X : Nat) {k : Nat} (hX : X < k) : (w : List α) → (ν : Val) →
    (AF (autSing X) .a (extW w ν k) ↔ ∃ i, i < len w ∧ ν X i = true ∧ ∀ j, j < len w → ν X j = true → j = i)
  | [], _ => ⟨fun h => Bool.noConfusion ((af_nil (autSing X) .a).1 h), fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | a :: w, ν => by
    refine (af_cons (autSing X) .a _ _).trans ?_
    constructor
    · intro ⟨q', h, r⟩
      match q', h with
      | .a, h =>
        have h' : (!bitX X (a, vecFrom (fun j => ν j 0) 0 k)) = true := h
        rw [bit_head a ν hX] at h'
        match (sing_a X hX w (shv ν)).1 r with
        | ⟨i, hi, hx, hu⟩ =>
          refine ⟨i + 1, Nat.succ_lt_succ hi, hx, fun j hj hxj => ?_⟩
          match j, hj, hxj with
          | 0, _, hxj => exact absurd hxj (by rw [bne.1 h']; exact fun e => Bool.noConfusion e)
          | j + 1, hj, hxj => exact congrArg (· + 1) (hu j (Nat.lt_of_succ_lt_succ hj) hxj)
      | .b, h =>
        have h' : bitX X (a, vecFrom (fun j => ν j 0) 0 k) = true := h
        rw [bit_head a ν hX] at h'
        have hn := (sing_b X hX w (shv ν)).1 r
        refine ⟨0, Nat.succ_pos _, h', fun j hj hxj => ?_⟩
        match j, hj, hxj with
        | 0, _, _ => rfl
        | j + 1, hj, hxj => exact absurd ((hn j (Nat.lt_of_succ_lt_succ hj)).symm.trans hxj) (fun e => Bool.noConfusion e)
    · intro ⟨i, hi, hx, hu⟩
      match i, hi, hx, hu with
      | 0, _, hx, hu =>
        refine ⟨.b, ?_, (sing_b X hX w (shv ν)).2 (fun j hj => ?_)⟩
        · show bitX X (a, vecFrom (fun j => ν j 0) 0 k) = true
          rw [bit_head a ν hX]; exact hx
        · cases e : ν X (j + 1) with
          | false => exact e
          | true => exact Nat.noConfusion (hu (j + 1) (Nat.succ_lt_succ hj) e)
      | i + 1, hi, hx, hu =>
        refine ⟨.a, ?_, (sing_a X hX w (shv ν)).2 ⟨i, Nat.lt_of_succ_lt_succ hi, hx,
          fun j hj hxj => Nat.succ.inj (hu (j + 1) (Nat.succ_lt_succ hj) hxj)⟩⟩
        show (!bitX X (a, vecFrom (fun j => ν j 0) 0 k)) = true
        rw [bit_head a ν hX]
        cases e : ν X 0 with
        | false => rfl
        | true => exact Nat.noConfusion (hu 0 (Nat.succ_pos _) e)

theorem lt_b (X Y : Nat) {k : Nat} (hX : X < k) : (w : List α) → (ν : Val) →
    (AF (autLt X Y) .b (extW w ν k) ↔ ∀ i, i < len w → ν X i = false)
  | [], _ => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => (af_nil (autLt X Y) .b).2 rfl⟩
  | a :: w, ν => by
    refine (af_cons (autLt X Y) .b _ _).trans ?_
    refine Iff.trans ?_ (all_cons (P := fun i => ν X i = false) (len w)).symm
    constructor
    · intro ⟨q', h, r⟩
      match q', h with
      | .b, h =>
        have h' : (!bitX X (a, vecFrom (fun j => ν j 0) 0 k)) = true := h
        rw [bit_head a ν hX] at h'
        exact ⟨bne.1 h', (lt_b X Y hX w (shv ν)).1 r⟩
      | .a, h => exact Bool.noConfusion h
    · intro ⟨h0, h⟩
      refine ⟨.b, ?_, (lt_b X Y hX w (shv ν)).2 h⟩
      show (!bitX X (a, vecFrom (fun j => ν j 0) 0 k)) = true
      rw [bit_head a ν hX, h0]; rfl

theorem lt_a (X Y : Nat) {k : Nat} (hX : X < k) (hY : Y < k) : (w : List α) → (ν : Val) →
    (AF (autLt X Y) .a (extW w ν k) ↔ sat w ν (.lt X Y))
  | [], _ => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ => (af_nil (autLt X Y) .a).2 rfl⟩
  | a :: w, ν => by
    refine (af_cons (autLt X Y) .a _ _).trans ?_
    show _ ↔ ∀ i j, i < len w + 1 → j < len w + 1 → ν X i = true → ν Y j = true → i < j
    have ih := lt_a X Y hX hY w (shv ν)
    have hb := lt_b X Y hX w (shv ν)
    constructor
    · intro ⟨q', h, r⟩
      match q', h with
      | .a, h =>
        have h' : (!bitX Y (a, vecFrom (fun j => ν j 0) 0 k)) = true := h
        rw [bit_head a ν hY] at h'
        have hr := ih.1 r
        intro i j hi hj hx hy
        match i, j, hi, hj, hx, hy with
        | _, 0, _, _, _, hy => exact absurd hy (by rw [bne.1 h']; exact fun e => Bool.noConfusion e)
        | 0, j + 1, _, _, _, _ => exact Nat.succ_pos j
        | i + 1, j + 1, hi, hj, hx, hy =>
          exact Nat.succ_lt_succ (hr i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hx hy)
      | .b, h =>
        have h' := and_t (show (bitX Y (a, vecFrom (fun j => ν j 0) 0 k) && !bitX X (a, vecFrom (fun j => ν j 0) 0 k)) = true from h)
        rw [bit_head a ν hY] at h'
        rw [bit_head a ν hX] at h'
        have hn := hb.1 r
        intro i j hi hj hx hy
        match i, hi, hx with
        | 0, _, hx => exact absurd hx (by rw [bne.1 h'.2]; exact fun e => Bool.noConfusion e)
        | i + 1, hi, hx => exact absurd ((hn i (Nat.lt_of_succ_lt_succ hi)).symm.trans hx) (fun e => Bool.noConfusion e)
    · intro h
      cases ey : ν Y 0 with
      | false =>
        refine ⟨.a, ?_, ih.2 (fun i j hi hj hx hy =>
          Nat.lt_of_succ_lt_succ (h (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) hx hy))⟩
        show (!bitX Y (a, vecFrom (fun j => ν j 0) 0 k)) = true
        rw [bit_head a ν hY, ey]; rfl
      | true =>
        have x0 : ν X 0 = false := by
          cases e : ν X 0 with
          | false => rfl
          | true => exact absurd (h 0 0 (Nat.succ_pos _) (Nat.succ_pos _) e ey) (Nat.lt_irrefl 0)
        refine ⟨.b, ?_, hb.2 (fun i hi => ?_)⟩
        · show (bitX Y (a, vecFrom (fun j => ν j 0) 0 k) && !bitX X (a, vecFrom (fun j => ν j 0) 0 k)) = true
          rw [bit_head a ν hY, bit_head a ν hX, ey, x0]; rfl
        · cases e : ν X (i + 1) with
          | false => exact e
          | true => exact absurd (h (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.succ_pos _) e ey) (Nat.not_lt_zero _)

/-! ## MSO → automata -/

theorem mso_to_fa : (φ : Fm α) → (k : Nat) → Bnd φ k →
    ∃ A : FA (α × List Bool), Good A ∧ ∀ w ν, (sat w ν φ ↔ accepts A (extW w ν k))
  | .sub X Y, k, ⟨hX, hY⟩ => ⟨autT _, good_autT _, fun w ν =>
      (sub_atom X Y hX hY w ν).symm.trans (accepts_autT _ _).symm⟩
  | .lab p X, k, hX => ⟨autT _, good_autT _, fun w ν =>
      (lab_atom p X hX w ν).symm.trans (accepts_autT _ _).symm⟩
  | .sing X, k, hX => ⟨autSing X, good_S2 _ rfl HEq.rfl, fun w ν =>
      (sing_a X hX w ν).symm.trans (Iff.trans ⟨fun h => ⟨.a, rfl, h⟩, fun ⟨q, hs, h⟩ => by
        cases q with
        | a => exact h
        | b => exact Bool.noConfusion hs⟩ (accepts_af _ _).symm)⟩
  | .lt X Y, k, ⟨hX, hY⟩ => ⟨autLt X Y, good_S2 _ rfl HEq.rfl, fun w ν =>
      (lt_a X Y hX hY w ν).symm.trans (Iff.trans ⟨fun h => ⟨.a, rfl, h⟩, fun ⟨q, hs, h⟩ => by
        cases q with
        | a => exact h
        | b => exact Bool.noConfusion hs⟩ (accepts_af _ _).symm)⟩
  | .neg φ, k, h => match mso_to_fa φ k h with
    | ⟨A, g, hA⟩ => ⟨compl A, good_det A true, fun w ν =>
        Iff.trans ⟨fun hn ha => hn ((hA w ν).2 ha), fun hn hs => hn ((hA w ν).1 hs)⟩ (accepts_compl A g _).symm⟩
  | .and φ ψ, k, ⟨h1, h2⟩ => match mso_to_fa φ k h1, mso_to_fa ψ k h2 with
    | ⟨A, ga, hA⟩, ⟨B, gb, hB⟩ => ⟨prod A B, good_prod ga gb, fun w ν =>
        Iff.trans ⟨fun ⟨a, b⟩ => ⟨(hA w ν).1 a, (hB w ν).1 b⟩, fun ⟨a, b⟩ => ⟨(hA w ν).2 a, (hB w ν).2 b⟩⟩
          (accepts_prod A B _).symm⟩
  | .ex φ, k, h => match mso_to_fa φ (k + 1) h with
    | ⟨A, g, hA⟩ => ⟨proj A, good_proj g, fun w ν =>
        Iff.trans ⟨fun ⟨S, hs⟩ => ⟨vecFrom S 0 (len w), by rw [addTrack_extW]; exact (hA w _).1 hs⟩,
          fun ⟨bs, ha⟩ => ⟨nthB bs, (hA w _).2 (by rw [← addTrack_any]; exact ha)⟩⟩ (accepts_proj A _).symm⟩

end Bu

end Found

#print axioms Found.Bu.accepts_autT
#print axioms Found.Bu.sub_atom
#print axioms Found.Bu.lab_atom
#print axioms Found.Bu.addTrack_extW
#print axioms Found.Bu.addTrack_any
#print axioms Found.Bu.sing_a
#print axioms Found.Bu.lt_a
#print axioms Found.Bu.mso_to_fa
#print axioms Found.Bu.vecFrom_congr
#print axioms Found.Bu.extW_congr
#print axioms Found.Bu.vecFrom_shift
#print axioms Found.Bu.nth_vec0
#print axioms Found.Bu.af_nil
#print axioms Found.Bu.af_cons
#print axioms Found.Bu.accepts_af
#print axioms Found.Bu.bit_head
#print axioms Found.Bu.all_cons
#print axioms Found.Bu.af_autT
#print axioms Found.Bu.good_autT
#print axioms Found.Bu.good_S2
#print axioms Found.Bu.bne
#print axioms Found.Bu.sing_b
#print axioms Found.Bu.lt_b
