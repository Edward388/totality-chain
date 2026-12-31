/-
  lib/acc/AccB2Walsh.lean — T46 shared library, P vs NP cell 5' (round 1173, ladder X1-X3 of W66xm3).
  Walsh coefficients of the second count bit b2(w) = floor(w/2) mod 2. For a mask m (a list of booleans, true = the
  input is in m), WS m s = sum over x of b2(|x| + s) * eps m x. Adding an input outside m maps the shift vector
  (WS at s = 0..3) by v -> v(s) + v(s+1) (opP); adding an input in m maps it by v -> v(s) - v(s+1) (opM).
  The two maps commute, and starting from opM base they alternate between two families of shapes
  {A, C} and {B, D}, each scaled by plus or minus 2^j (stepP, stepM). Main results:
    b2_walsh: if m has even length and at least one true entry, the Walsh coefficient of b2 at m is
      plus or minus 2^j;
    b2_walsh3: the same coefficient is 1 or 2 mod 3 (never divisible by 3).
  This is the integer form of the F_9 closed form of PNP_MAG round 1172, proved without F_9.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWalsh3
namespace LibAccB2Walsh
open LibAccWalsh3

/-- Four integers: the values at shifts 0, 1, 2, 3 (mod 4). -/
structure Q4 where
  a : Int
  b : Int
  c : Int
  d : Int

/-- New input outside m: v(s) + v(s+1). -/
def opP (v : Q4) : Q4 := ⟨v.a + v.b, v.b + v.c, v.c + v.d, v.d + v.a⟩
/-- New input in m: v(s) - v(s+1). -/
def opM (v : Q4) : Q4 := ⟨v.a - v.b, v.b - v.c, v.c - v.d, v.d - v.a⟩

/-- b2 at shifts 0..3 with no inputs: b2(0), b2(1), b2(2), b2(3). -/
def base : Q4 := ⟨0, 0, 1, 1⟩

def sc (x : Int) (v : Q4) : Q4 := ⟨x * v.a, x * v.b, x * v.c, x * v.d⟩
def shA : Q4 := ⟨0, -1, 0, 1⟩
def shB : Q4 := ⟨1, -1, -1, 1⟩
def shC : Q4 := ⟨1, 0, -1, 0⟩
def shD : Q4 := ⟨1, 1, -1, -1⟩

/-- Plus or minus 2^j. -/
def val (σ : Bool) (j : Nat) : Int := cond σ (-((2 : Int) ^ j)) ((2 : Int) ^ j)

theorem val_neg (σ : Bool) (j : Nat) : -(val σ j) = val (!σ) j := by
  cases σ
  · rfl
  · show -(-((2 : Int) ^ j)) = (2 : Int) ^ j
    generalize (2 : Int) ^ j = z
    lib_int

theorem val_two (σ : Bool) (j : Nat) : 2 * val σ j = val σ (j + 1) := by
  cases σ
  · show 2 * (2 : Int) ^ j = (2 : Int) ^ j * 2
    generalize (2 : Int) ^ j = z
    lib_int
  · show 2 * (-((2 : Int) ^ j)) = -((2 : Int) ^ j * 2)
    generalize (2 : Int) ^ j = z
    lib_int

theorem q4_eq {u v : Q4} (h1 : u.a = v.a) (h2 : u.b = v.b) (h3 : u.c = v.c) (h4 : u.d = v.d) : u = v := by
  cases u; cases v
  cases h1; cases h2; cases h3; cases h4; rfl

theorem pm_comm (v : Q4) : opP (opM v) = opM (opP v) :=
  q4_eq (by show v.a - v.b + (v.b - v.c) = v.a + v.b - (v.b + v.c); lib_int)
    (by show v.b - v.c + (v.c - v.d) = v.b + v.c - (v.c + v.d); lib_int)
    (by show v.c - v.d + (v.d - v.a) = v.c + v.d - (v.d + v.a); lib_int)
    (by show v.d - v.a + (v.a - v.b) = v.d + v.a - (v.a + v.b); lib_int)

/-- The two shape families: true = {A, C}, false = {B, D}, each scaled by plus or minus 2^j. -/
def Cls (p : Bool) (v : Q4) : Prop :=
  ∃ σ j, cond p (v = sc (val σ j) shA ∨ v = sc (val σ j) shC) (v = sc (val σ j) shB ∨ v = sc (val σ j) shD)

theorem pA (x : Int) : opP (sc x shA) = sc (-x) shD :=
  q4_eq (by show x * 0 + x * -1 = -x * 1; lib_int) (by show x * -1 + x * 0 = -x * 1; lib_int)
    (by show x * 0 + x * 1 = -x * -1; lib_int) (by show x * 1 + x * 0 = -x * -1; lib_int)
theorem mA (x : Int) : opM (sc x shA) = sc x shB :=
  q4_eq (by show x * 0 - x * -1 = x * 1; lib_int) (by show x * -1 - x * 0 = x * -1; lib_int)
    (by show x * 0 - x * 1 = x * -1; lib_int) (by show x * 1 - x * 0 = x * 1; lib_int)
theorem pC (x : Int) : opP (sc x shC) = sc x shB :=
  q4_eq (by show x * 1 + x * 0 = x * 1; lib_int) (by show x * 0 + x * -1 = x * -1; lib_int)
    (by show x * -1 + x * 0 = x * -1; lib_int) (by show x * 0 + x * 1 = x * 1; lib_int)
theorem mC (x : Int) : opM (sc x shC) = sc x shD :=
  q4_eq (by show x * 1 - x * 0 = x * 1; lib_int) (by show x * 0 - x * -1 = x * 1; lib_int)
    (by show x * -1 - x * 0 = x * -1; lib_int) (by show x * 0 - x * 1 = x * -1; lib_int)
theorem pB (x : Int) : opP (sc x shB) = sc (2 * x) shA :=
  q4_eq (by show x * 1 + x * -1 = 2 * x * 0; lib_int) (by show x * -1 + x * -1 = 2 * x * -1; lib_int)
    (by show x * -1 + x * 1 = 2 * x * 0; lib_int) (by show x * 1 + x * 1 = 2 * x * 1; lib_int)
theorem mB (x : Int) : opM (sc x shB) = sc (2 * x) shC :=
  q4_eq (by show x * 1 - x * -1 = 2 * x * 1; lib_int) (by show x * -1 - x * -1 = 2 * x * 0; lib_int)
    (by show x * -1 - x * 1 = 2 * x * -1; lib_int) (by show x * 1 - x * 1 = 2 * x * 0; lib_int)
theorem pD (x : Int) : opP (sc x shD) = sc (2 * x) shC :=
  q4_eq (by show x * 1 + x * 1 = 2 * x * 1; lib_int) (by show x * 1 + x * -1 = 2 * x * 0; lib_int)
    (by show x * -1 + x * -1 = 2 * x * -1; lib_int) (by show x * -1 + x * 1 = 2 * x * 0; lib_int)
theorem mD (x : Int) : opM (sc x shD) = sc (-(2 * x)) shA :=
  q4_eq (by show x * 1 - x * 1 = -(2 * x) * 0; lib_int) (by show x * 1 - x * -1 = -(2 * x) * -1; lib_int)
    (by show x * -1 - x * -1 = -(2 * x) * 0; lib_int) (by show x * -1 - x * 1 = -(2 * x) * 1; lib_int)

theorem stepP : ∀ (p : Bool) (v : Q4), Cls p v → Cls (!p) (opP v)
  | true, v, ⟨σ, j, Or.inl h⟩ => ⟨!σ, j, Or.inr (by rw [h, pA, val_neg])⟩
  | true, v, ⟨σ, j, Or.inr h⟩ => ⟨σ, j, Or.inl (by rw [h, pC])⟩
  | false, v, ⟨σ, j, Or.inl h⟩ => ⟨σ, j + 1, Or.inl (by rw [h, pB, val_two])⟩
  | false, v, ⟨σ, j, Or.inr h⟩ => ⟨σ, j + 1, Or.inr (by rw [h, pD, val_two])⟩

theorem stepM : ∀ (p : Bool) (v : Q4), Cls p v → Cls (!p) (opM v)
  | true, v, ⟨σ, j, Or.inl h⟩ => ⟨σ, j, Or.inl (by rw [h, mA])⟩
  | true, v, ⟨σ, j, Or.inr h⟩ => ⟨σ, j, Or.inr (by rw [h, mC])⟩
  | false, v, ⟨σ, j, Or.inl h⟩ => ⟨σ, j + 1, Or.inr (by rw [h, mB, val_two])⟩
  | false, v, ⟨σ, j, Or.inr h⟩ => ⟨!σ, j + 1, Or.inl (by rw [h, mD, val_two, val_neg])⟩


def Pk : Nat → Q4 → Q4
  | 0, v => v
  | k + 1, v => opP (Pk k v)
def Mk : Nat → Q4 → Q4
  | 0, v => v
  | k + 1, v => opM (Mk k v)
def par : Nat → Bool
  | 0 => false
  | k + 1 => !par k

theorem pk_m : ∀ (f : Nat) (v : Q4), Pk f (opM v) = opM (Pk f v)
  | 0, _ => rfl
  | f + 1, v => by
    show opP (Pk f (opM v)) = opM (opP (Pk f v))
    rw [pk_m f v, pm_comm]

theorem clsP : ∀ (k : Nat) (p : Bool) (v : Q4), Cls p v → Cls (xor p (par k)) (Pk k v)
  | 0, p, v, h => by cases p <;> exact h
  | k + 1, p, v, h => by
    have := stepP _ _ (clsP k p v h)
    show Cls (xor p (!par k)) (opP (Pk k v))
    revert this; generalize par k = q; cases p <;> cases q <;> exact id

theorem clsM : ∀ (k : Nat) (p : Bool) (v : Q4), Cls p v → Cls (xor p (par k)) (Mk k v)
  | 0, p, v, h => by cases p <;> exact h
  | k + 1, p, v, h => by
    have := stepM _ _ (clsM k p v h)
    show Cls (xor p (!par k)) (opM (Mk k v))
    revert this; generalize par k = q; cases p <;> cases q <;> exact id

theorem par_add (a : Nat) : ∀ b, par (a + b) = xor (par a) (par b)
  | 0 => by cases par a <;> rfl
  | b + 1 => by
    show (!par (a + b)) = xor (par a) (!par b)
    rw [par_add a b]
    cases par a <;> cases par b <;> rfl

theorem m_base : Cls true (opM base) :=
  ⟨false, 0, Or.inl (q4_eq (by show (0 : Int) - 0 = 1 * 0; lib_int) (by show (0 : Int) - 1 = 1 * -1; lib_int)
    (by show (1 : Int) - 1 = 1 * 0; lib_int) (by show (1 : Int) - 0 = 1 * 1; lib_int))⟩

theorem cls_even (v : Q4) (h : Cls false v) : ∃ σ j, v.a = val σ j := by
  obtain ⟨σ, j, h | h⟩ := h
  · exact ⟨σ, j, by rw [h]; show val σ j * 1 = val σ j; generalize val σ j = z; lib_int⟩
  · exact ⟨σ, j, by rw [h]; show val σ j * 1 = val σ j; generalize val σ j = z; lib_int⟩

/-- **Counts form.** f inputs outside m, t + 1 inputs in m, f + t + 1 even: the shift-0 entry is plus or minus 2^j. -/
theorem count_nz (f t : Nat) (he : par (f + t + 1) = false) : ∃ σ j, (Pk f (Mk t (opM base))).a = val σ j := by
  apply cls_even
  have h := clsP f _ _ (clsM t true _ m_base)
  have e : xor (xor true (par t)) (par f) = false := by
    have e2 : par (f + t + 1) = xor (par f) (!par t) := by
      show (!par (f + t)) = xor (par f) (!par t)
      rw [par_add]; cases par f <;> cases par t <;> rfl
    rw [e2] at he
    revert he; cases par f <;> cases par t <;> intro he <;> first | rfl | exact absurd he (by decide)
  rw [e] at h
  exact h

/-- The shift vector of a list m (true = the input is in m), innermost input last. -/
def runL : List Bool → Q4
  | [] => base
  | b :: m => cond b (opM (runL m)) (opP (runL m))

def cntT : List Bool → Nat
  | [] => 0
  | b :: m => cond b (cntT m + 1) (cntT m)
def cntF : List Bool → Nat
  | [] => 0
  | b :: m => cond b (cntF m) (cntF m + 1)

theorem mk_m : ∀ (t : Nat) (v : Q4), Mk t (opM v) = opM (Mk t v)
  | 0, _ => rfl
  | t + 1, v => by show opM (Mk t (opM v)) = opM (opM (Mk t v)); rw [mk_m t v]

theorem runL_eq : ∀ m : List Bool, runL m = Pk (cntF m) (Mk (cntT m) base)
  | [] => rfl
  | true :: m => by
    show opM (runL m) = Pk (cntF m) (opM (Mk (cntT m) base))
    rw [runL_eq m, pk_m]
  | false :: m => by
    show opP (runL m) = opP (Pk (cntF m) (Mk (cntT m) base))
    rw [runL_eq m]

theorem cnt_len : ∀ m : List Bool, cntF m + cntT m = m.length
  | [] => rfl
  | true :: m => by
    show cntF m + (cntT m + 1) = m.length + 1
    rw [← cnt_len m]; rfl
  | false :: m => by
    show cntF m + 1 + cntT m = m.length + 1
    rw [← cnt_len m, Nat.add_right_comm]

/-- **b2 Walsh nonvanishing in shift form.** If m has even length and at least one true entry, the shift-0 entry of
    runL m is plus or minus 2^j (in particular not divisible by 3). -/
theorem runL_nz (m : List Bool) (hl : par m.length = false) (ht : 1 ≤ cntT m) : ∃ σ j, (runL m).a = val σ j := by
  obtain ⟨t, htt⟩ := Nat.le.dest ht
  rw [runL_eq]
  have e : cntT m = t + 1 := by rw [← htt, Nat.add_comm]
  rw [e]
  rw [show Mk (t + 1) base = Mk t (opM base) from (mk_m t base).symm]
  apply count_nz
  have hc := cnt_len m
  rw [e] at hc
  show par (cntF m + (t + 1)) = false
  rw [hc]
  exact hl

/-- Entry at shift s (read mod 4). -/
def get4 (v : Q4) : Nat → Int
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | 3 => v.d
  | k + 4 => get4 v k

theorem get4_P (v : Q4) : ∀ s, get4 (opP v) s = get4 v s + get4 v (s + 1)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => get4_P v k

theorem get4_M (v : Q4) : ∀ s, get4 (opM v) s = get4 v s - get4 v (s + 1)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => get4_M v k

def cntB : List Bool → Nat
  | [] => 0
  | b :: x => cond b (cntB x + 1) (cntB x)

/-- The F_3-relevant Walsh sum of the second count bit, shifted by s:
    sum over x of b2(|x| + s) * eps m x, with b2(w) = get4 base w. -/
def WS (m : List Bool) (s : Nat) : Int := sumV m.length (fun x => get4 base (cntB x + s) * eps m x)

theorem ws_eq : ∀ (m : List Bool) (s : Nat), WS m s = get4 (runL m) s
  | [], s => by
    show get4 base (0 + s) * 1 = get4 base s
    rw [Nat.zero_add]; generalize get4 base s = z; lib_int
  | false :: m, s => by
    show sumV m.length (fun x => get4 base (cntB x + s) * eps (false :: m) (false :: x)) +
      sumV m.length (fun x => get4 base (cntB x + 1 + s) * eps (false :: m) (true :: x)) = get4 (opP (runL m)) s
    rw [get4_P, ← ws_eq m s, ← ws_eq m (s + 1)]
    have h1 : sumV m.length (fun x => get4 base (cntB x + s) * eps (false :: m) (false :: x)) = WS m s :=
      sumV_congr _ _ _ (fun x _ => by rw [e_f])
    have h2 : sumV m.length (fun x => get4 base (cntB x + 1 + s) * eps (false :: m) (true :: x)) = WS m (s + 1) :=
      sumV_congr _ _ _ (fun x _ => by rw [e_t0, Nat.add_assoc, Nat.add_comm 1 s])
    rw [h1, h2]
  | true :: m, s => by
    show sumV m.length (fun x => get4 base (cntB x + s) * eps (true :: m) (false :: x)) +
      sumV m.length (fun x => get4 base (cntB x + 1 + s) * eps (true :: m) (true :: x)) = get4 (opM (runL m)) s
    rw [get4_M, ← ws_eq m s, ← ws_eq m (s + 1)]
    have h1 : sumV m.length (fun x => get4 base (cntB x + s) * eps (true :: m) (false :: x)) = WS m s :=
      sumV_congr _ _ _ (fun x _ => by rw [e_f])
    have h2 : sumV m.length (fun x => get4 base (cntB x + 1 + s) * eps (true :: m) (true :: x)) =
        sumV m.length (fun x => (-1) * (get4 base (cntB x + (s + 1)) * eps m x)) :=
      sumV_congr _ _ _ (fun x _ => by
        rw [e_t1, Nat.add_assoc, Nat.add_comm 1 s]
        generalize get4 base (cntB x + (s + 1)) = p; generalize eps m x = q; lib_int)
    rw [h1, h2, sumV_mul]
    show WS m s + (-1) * WS m (s + 1) = WS m s - WS m (s + 1)
    generalize WS m s = p; generalize WS m (s + 1) = q; lib_int

/-- **Main.** For m of even length with at least one 1, the Walsh coefficient
    sum over x of b2(|x|) * (-1)^(m.x) is plus or minus a power of 2. -/
theorem b2_walsh (m : List Bool) (hl : par m.length = false) (ht : 1 ≤ cntT m) :
    ∃ σ j, sumV m.length (fun x => get4 base (cntB x) * eps m x) = val σ j := by
  have e : sumV m.length (fun x => get4 base (cntB x) * eps m x) = WS m 0 := rfl
  rw [e, ws_eq]
  exact runL_nz m hl ht

/-- 2^j is 1 or 2 mod 3. -/
theorem pow2_res : ∀ j : Nat, ∃ k : Int, (2 : Int) ^ j = 3 * k + 1 ∨ (2 : Int) ^ j = 3 * k + 2
  | 0 => ⟨0, Or.inl rfl⟩
  | j + 1 => by
    obtain ⟨k, h | h⟩ := pow2_res j
    · refine ⟨2 * k, Or.inr ?_⟩
      show (2 : Int) ^ j * 2 = 3 * (2 * k) + 2
      rw [h]; lib_int
    · refine ⟨2 * k + 1, Or.inl ?_⟩
      show (2 : Int) ^ j * 2 = 3 * (2 * k + 1) + 1
      rw [h]; lib_int

/-- Plus or minus 2^j is never a multiple of 3. -/
theorem val_res (σ : Bool) (j : Nat) : ∃ k : Int, val σ j = 3 * k + 1 ∨ val σ j = 3 * k + 2 := by
  obtain ⟨k, h | h⟩ := pow2_res j
  · cases σ
    · exact ⟨k, Or.inl h⟩
    · refine ⟨-k - 1, Or.inr ?_⟩
      show -((2 : Int) ^ j) = 3 * (-k - 1) + 2
      rw [h]; lib_int
  · cases σ
    · exact ⟨k, Or.inr h⟩
    · refine ⟨-k - 1, Or.inl ?_⟩
      show -((2 : Int) ^ j) = 3 * (-k - 1) + 1
      rw [h]; lib_int

/-- **F_3 form.** For m of even length with at least one 1, the Walsh coefficient of b2 at m is 1 or 2 mod 3. -/
theorem b2_walsh3 (m : List Bool) (hl : par m.length = false) (ht : 1 ≤ cntT m) :
    ∃ k : Int, sumV m.length (fun x => get4 base (cntB x) * eps m x) = 3 * k + 1 ∨
      sumV m.length (fun x => get4 base (cntB x) * eps m x) = 3 * k + 2 := by
  obtain ⟨σ, j, h⟩ := b2_walsh m hl ht
  rw [h]; exact val_res σ j

end LibAccB2Walsh
#print axioms LibAccB2Walsh.b2_walsh3
#print axioms LibAccB2Walsh.b2_walsh
#print axioms LibAccB2Walsh.val_neg
#print axioms LibAccB2Walsh.val_two
#print axioms LibAccB2Walsh.q4_eq
#print axioms LibAccB2Walsh.pm_comm
#print axioms LibAccB2Walsh.pA
#print axioms LibAccB2Walsh.mA
#print axioms LibAccB2Walsh.pC
#print axioms LibAccB2Walsh.mC
#print axioms LibAccB2Walsh.pB
#print axioms LibAccB2Walsh.mB
#print axioms LibAccB2Walsh.pD
#print axioms LibAccB2Walsh.mD
#print axioms LibAccB2Walsh.stepP
#print axioms LibAccB2Walsh.stepM
#print axioms LibAccB2Walsh.pk_m
#print axioms LibAccB2Walsh.clsP
#print axioms LibAccB2Walsh.clsM
#print axioms LibAccB2Walsh.par_add
#print axioms LibAccB2Walsh.m_base
#print axioms LibAccB2Walsh.cls_even
#print axioms LibAccB2Walsh.count_nz
#print axioms LibAccB2Walsh.mk_m
#print axioms LibAccB2Walsh.runL_eq
#print axioms LibAccB2Walsh.cnt_len
#print axioms LibAccB2Walsh.runL_nz
#print axioms LibAccB2Walsh.get4_P
#print axioms LibAccB2Walsh.get4_M
#print axioms LibAccB2Walsh.ws_eq
#print axioms LibAccB2Walsh.pow2_res
#print axioms LibAccB2Walsh.val_res
