/-
  lib/acc/AccMagQ4Core.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, q4): the checker for the q4 table.
  A SYM∘AND circuit of size t is a list Ts of t AND terms (bit masks); p(x) = #{T ∈ Ts : T ⊆ x}. f is computed by it
  (for some symmetric top function h) exactly when p separates f^{-1}(0) from f^{-1}(1) on all n-bit inputs.
    f32, f23        the depth-2 CC0 circuits MOD_3∘MOD_2 and MOD_2∘MOD_3 with bottom masks Ss
    band            structural bitwise and of the low n bits
    pv              p(x)
    sepB            the separation check as a Bool (evaluated by the kernel in the generated table)
    sep_spec        sepB = true ⇒ f x ≠ f y → pv x ≠ pv y for all x, y < N
    sym_and         sepB = true ⇒ ∃ h, ∀ x < N, f x = h (pv n Ts x)    (the SYM∘AND circuit computes f)
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibAccMagQ4Core

def pc : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => x % 2 + pc k (x / 2)

/-- bitwise and of the low k bits (structural; core Nat.land is well-founded). -/
def band : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y => x % 2 * (y % 2) + 2 * band k (x / 2) (y / 2)

def f32 (n : Nat) (Ss : List Nat) (x : Nat) : Bool :=
  Nat.beq ((Ss.map (fun S => pc n (band n x S) % 2)).foldr (· + ·) 0 % 3) 0

def f23 (n : Nat) (Ss : List Nat) (x : Nat) : Bool :=
  Nat.beq ((Ss.map (fun S => if pc n (band n x S) % 3 = 0 then 1 else 0)).foldr (· + ·) 0 % 2) 0

def pv (n : Nat) (Ts : List Nat) (x : Nat) : Nat := (Ts.map (fun T => if band n x T = T then 1 else 0)).foldr (· + ·) 0

def allB (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => P k && allB P k

def eqb : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

theorem and_t {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true :=
  match x, y, h with
  | true, true, _ => ⟨rfl, rfl⟩

theorem or_t {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true :=
  match x, y, h with
  | true, _, _ => Or.inl rfl
  | false, true, _ => Or.inr rfl

theorem eqb_eq : ∀ {a b : Bool}, eqb a b = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl

theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem allB_spec (P : Nat → Bool) : ∀ N, allB P N = true → ∀ x, x < N → P x = true
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | N + 1, h, x, hx => match and_t h with
    | ⟨h1, h2⟩ => match Nat.lt_or_ge x N with
      | Or.inl hl => allB_spec P N h2 x hl
      | Or.inr hg => (Nat.le_antisymm (Nat.le_of_lt_succ hx) hg) ▸ h1

/-- the separation check. -/
def sepB (n : Nat) (f : Nat → Bool) (Ts : List Nat) (N : Nat) : Bool :=
  allB (fun x => allB (fun y => eqb (f x) (f y) || !(Nat.beq (pv n Ts x) (pv n Ts y))) N) N

theorem sep_spec (n : Nat) (f : Nat → Bool) (Ts : List Nat) (N : Nat) (h : sepB n f Ts N = true) :
    ∀ x y, x < N → y < N → f x ≠ f y → pv n Ts x ≠ pv n Ts y := by
  intro x y hx hy hne he
  have h1 := allB_spec _ N (allB_spec _ N h x hx) y hy
  cases or_t h1 with
  | inl h2 => exact hne (eqb_eq h2)
  | inr h2 =>
    have h3 : Nat.beq (pv n Ts x) (pv n Ts y) = true := Eq.subst (motive := fun z => Nat.beq (pv n Ts x) z = true) he (beq_self (pv n Ts x))
    have h4 : (!Nat.beq (pv n Ts x) (pv n Ts y)) = (!true) := congrArg (fun z => !z) h3
    exact Bool.noConfusion (h2.symm.trans h4)

/-- the largest x < N with pv x = v (0 if none). -/
def fxA (n : Nat) (Ts : List Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => match Nat.decEq (pv n Ts k) v with
    | isTrue _ => k
    | isFalse _ => fxA n Ts v k

theorem fxA_spec (n : Nat) (Ts : List Nat) (v : Nat) : ∀ N x, x < N → pv n Ts x = v → fxA n Ts v N < N ∧ pv n Ts (fxA n Ts v N) = v
  | 0, x, hx, _ => absurd hx (Nat.not_lt_zero x)
  | N + 1, x, hx, hv => by
    show (match Nat.decEq (pv n Ts N) v with
      | isTrue _ => N
      | isFalse _ => fxA n Ts v N) < N + 1 ∧ pv n Ts (match Nat.decEq (pv n Ts N) v with
      | isTrue _ => N
      | isFalse _ => fxA n Ts v N) = v
    cases Nat.decEq (pv n Ts N) v with
    | isTrue e => exact ⟨Nat.lt_succ_self N, e⟩
    | isFalse ne =>
      match Nat.lt_or_ge x N with
      | Or.inl hl => match fxA_spec n Ts v N x hl hv with
        | ⟨r1, r2⟩ => exact ⟨Nat.lt_succ_of_lt r1, r2⟩
      | Or.inr hg =>
        have e : x = N := Nat.le_antisymm (Nat.le_of_lt_succ hx) hg
        exact absurd (Eq.subst (motive := fun z => pv n Ts z = v) e hv) ne

/-- the top symmetric function read off the table. -/
def hOf (n : Nat) (f : Nat → Bool) (Ts : List Nat) (N v : Nat) : Bool := f (fxA n Ts v N)

/-- **The SYM∘AND circuit Ts computes f on all inputs below N.** -/
theorem sym_and (n : Nat) (f : Nat → Bool) (Ts : List Nat) (N : Nat) (h : sepB n f Ts N = true) :
    ∀ x, x < N → f x = hOf n f Ts N (pv n Ts x) := by
  intro x hx
  have r := fxA_spec n Ts (pv n Ts x) N x hx rfl
  show f x = f (fxA n Ts (pv n Ts x) N)
  cases Bool.decEq (f x) (f (fxA n Ts (pv n Ts x) N)) with
  | isTrue e => exact e
  | isFalse ne => exact absurd r.2 (sep_spec n f Ts N h _ x r.1 hx (fun e => ne e.symm))

/-- some T < N with P T. -/
def anyT (P : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => P k || anyT P k

theorem or_f {x y : Bool} (h : (x || y) = false) : x = false ∧ y = false :=
  match x, y, h with
  | false, false, _ => ⟨rfl, rfl⟩

theorem anyT_spec (P : Nat → Bool) : ∀ N, anyT P N = false → ∀ T, T < N → P T = false
  | 0, _, T, hT => absurd hT (Nat.not_lt_zero T)
  | N + 1, h, T, hT => match or_f h with
    | ⟨h1, h2⟩ => match Nat.lt_or_ge T N with
      | Or.inl hl => anyT_spec P N h2 T hl
      | Or.inr hg => Eq.subst (motive := fun z => P z = false) (Nat.le_antisymm hg (Nat.le_of_lt_succ hT)) h1

/-- is there a list of k more terms below N (prepended to acc) that separates f? -/
def existsL (n : Nat) (f : Nat → Bool) (N : Nat) : Nat → List Nat → Bool
  | 0, acc => sepB n f acc N
  | k + 1, acc => anyT (fun T => existsL n f N k (T :: acc)) N

/-- all entries below N. -/
def Below (N : Nat) : List Nat → Prop
  | [] => True
  | T :: Ts => T < N ∧ Below N Ts

/-- reverse onto an accumulator (own, to avoid core list lemmas). -/
def ra : List Nat → List Nat → List Nat
  | [], acc => acc
  | T :: Ts, acc => ra Ts (T :: acc)

def app : List Nat → List Nat → List Nat
  | [], M => M
  | a :: L, M => a :: app L M

theorem ra_app1 (a : Nat) : ∀ (A acc : List Nat), ra (app A [a]) acc = a :: ra A acc
  | [], _ => rfl
  | b :: A, acc => ra_app1 a A (b :: acc)

theorem app_ra : ∀ (L acc : List Nat), ra L acc = app (ra L []) acc
  | [], _ => rfl
  | T :: Ts, acc => by
    show ra Ts (T :: acc) = app (ra Ts [T]) acc
    rw [app_ra Ts (T :: acc), app_ra Ts [T]]
    exact (app_assoc1 (ra Ts []) T acc).symm
where
  app_assoc1 : ∀ (A : List Nat) (T : Nat) (acc : List Nat), app (app A [T]) acc = app A (T :: acc)
    | [], _, _ => rfl
    | a :: A, T, acc => congrArg (a :: ·) (app_assoc1 A T acc)

theorem ra_ra : ∀ L : List Nat, ra (ra L []) [] = L
  | [] => rfl
  | a :: L => by
    show ra (ra L [a]) [] = a :: L
    rw [app_ra L [a], ra_app1 a (ra L []) [], ra_ra L]

theorem ra_len : ∀ (L acc : List Nat), (ra L acc).length = L.length + acc.length
  | [], _ => (Nat.zero_add _).symm
  | T :: Ts, acc => (ra_len Ts (T :: acc)).trans (Nat.succ_add Ts.length acc.length).symm

theorem ra_below (N : Nat) : ∀ (L acc : List Nat), Below N L → Below N acc → Below N (ra L acc)
  | [], _, _, ha => ha
  | _ :: Ts, _, hl, ha => ra_below N Ts _ hl.2 ⟨hl.1, ha⟩

theorem min_rev (n : Nat) (f : Nat → Bool) (N : Nat) :
    ∀ k acc, existsL n f N k acc = false → ∀ Ts : List Nat, Ts.length = k → Below N Ts → sepB n f (ra Ts acc) N = false
  | 0, _, h, [], _, _ => h
  | k + 1, acc, h, T :: Ts, hl, hb =>
    min_rev n f N k (T :: acc) (anyT_spec _ N h T hb.1) Ts (Nat.succ.inj hl) hb.2

/-- **Minimality: no list of k terms below N separates f.** -/
theorem min_sound (n : Nat) (f : Nat → Bool) (N k : Nat) (h : existsL n f N k [] = false) :
    ∀ L : List Nat, L.length = k → Below N L → sepB n f L N = false := by
  intro L hl hb
  have h1 := min_rev n f N k [] h (ra L []) ((ra_len L []).trans hl) (ra_below N L [] hb trivial)
  rw [ra_ra L] at h1; exact h1

end LibAccMagQ4Core

#print axioms LibAccMagQ4Core.and_t
#print axioms LibAccMagQ4Core.or_t
#print axioms LibAccMagQ4Core.eqb_eq
#print axioms LibAccMagQ4Core.beq_self
#print axioms LibAccMagQ4Core.allB_spec
#print axioms LibAccMagQ4Core.sep_spec
#print axioms LibAccMagQ4Core.fxA_spec
#print axioms LibAccMagQ4Core.sym_and
#print axioms LibAccMagQ4Core.or_f
#print axioms LibAccMagQ4Core.anyT_spec
#print axioms LibAccMagQ4Core.ra_app1
#print axioms LibAccMagQ4Core.app_ra
#print axioms LibAccMagQ4Core.ra_ra
#print axioms LibAccMagQ4Core.ra_len
#print axioms LibAccMagQ4Core.ra_below
#print axioms LibAccMagQ4Core.min_rev
#print axioms LibAccMagQ4Core.min_sound
