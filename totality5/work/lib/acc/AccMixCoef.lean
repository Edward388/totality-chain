/-
  lib/acc/AccMixCoef.lean — T46 shared library, P vs NP cell 5' (round 771). **F_2 coefficients of mixed-weight
  gates.** For a gate y -> g(E y + sum over j in L of a_j y_j) whose rest E does not read L, the coefficient of the
  monomial x_L (subXL L) is the iterated difference DL (a_j for j in L) g evaluated at E x, with
  DL (w :: ws) g v = DL ws g v xor DL ws g (v + w) (subXL_w). For a MOD_6 gate y -> h((sum_j a_j y_j) mod 6) on [0, n)
  this gives subXL L gate x = DL (map a L) (h o mod 6) (sum of the weights outside L at x) (subXL_gate, sw_split).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccChargeK
namespace LibAccMixCoef
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (upd)
open LibAccFacetList (memB nd subXL subXL_congr upd_eq upd_ne mem_cons_f)

/-- Weighted count over a list. -/
def swL (a : Nat → Nat) : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | i :: L, y => cond (y i) (a i) 0 + swL a L y

/-- Iterated differences with steps ws. -/
def DL : List Nat → (Nat → Bool) → Nat → Bool
  | [], g => g
  | w :: ws, g => fun v => xor (DL ws g v) (DL ws g (v + w))

theorem DL_shift (g : Nat → Bool) (c : Nat) : ∀ ws : List Nat, ∀ v, DL ws (fun u => g (c + u)) v = DL ws g (c + v)
  | [], _ => rfl
  | w :: ws, v => by
    show xor (DL ws (fun u => g (c + u)) v) (DL ws (fun u => g (c + u)) (v + w)) = xor (DL ws g (c + v)) (DL ws g (c + v + w))
    rw [DL_shift g c ws v, DL_shift g c ws (v + w), Nat.add_assoc]

/-- **Coefficient of x_L for a weighted gate.** -/
theorem subXL_w (g : Nat → Bool) (a : Nat → Nat) : ∀ (L : List Nat) (E : (Nat → Bool) → Nat) (x : Nat → Bool), nd L = true →
    (∀ y y' : Nat → Bool, (∀ j, memB L j = false → y j = y' j) → E y = E y') →
    subXL L (fun y => g (E y + swL a L y)) x = DL (L.map a) g (E x)
  | [], _, _, _, _ => rfl
  | i :: L, E, x, hn, hE => by
    have hn' : (!memB L i && nd L) = true := hn
    have mi : memB L i = false := by
      cases h : memB L i
      · rfl
      · rw [h] at hn'; exact Bool.noConfusion hn'
    have ndL : nd L = true := by rw [mi] at hn'; exact hn'
    show xor (subXL L (fun y => g (E y + (cond (y i) (a i) 0 + swL a L y))) (upd x i false))
        (subXL L (fun y => g (E y + (cond (y i) (a i) 0 + swL a L y))) (upd x i true))
      = xor (DL (L.map a) g (E x)) (DL (L.map a) g (E x + a i))
    have hE' : ∀ y y' : Nat → Bool, (∀ j, memB L j = false → y j = y' j) →
        E y + cond (y i) (a i) 0 = E y' + cond (y' i) (a i) 0 := by
      intro y y' h
      rw [hE y y' (fun j hj => h j (mem_cons_f i L j hj).2), h i mi]
    have st : ∀ v, subXL L (fun y => g (E y + (cond (y i) (a i) 0 + swL a L y))) (upd x i v)
        = DL (L.map a) g (E x + cond v (a i) 0) := by
      intro v
      have q := subXL_w g a L (fun y => E y + cond (y i) (a i) 0) (upd x i v) ndL hE'
      rw [upd_eq x i v, hE (upd x i v) x (fun j hj => upd_ne x i j v (mem_cons_f i L j hj).1)] at q
      rw [← q]
      exact subXL_congr L _ _ _ (fun y _ => by rw [Nat.add_assoc])
    rw [st false, st true]
    rfl

/-- Weights outside / inside L. -/
def aOff (a : Nat → Nat) (L : List Nat) : Nat → Nat := fun j => cond (memB L j) 0 (a j)
def aOn (a : Nat → Nat) (L : List Nat) : Nat → Nat := fun j => cond (memB L j) (a j) 0

theorem sw_addw (a b : Nat → Nat) (y : Nat → Bool) : ∀ n, sw (fun j => a j + b j) y n = sw a y n + sw b y n
  | 0 => rfl
  | n + 1 => by
    show sw (fun j => a j + b j) y n + cond (y n) (a n + b n) 0 = (sw a y n + cond (y n) (a n) 0) + (sw b y n + cond (y n) (b n) 0)
    rw [sw_addw a b y n]
    generalize sw a y n = A; generalize sw b y n = B
    cases y n
    · show A + B + 0 = A + 0 + (B + 0); rfl
    · show A + B + (a n + b n) = A + a n + (B + b n); generalize a n = p; generalize b n = q; lib_nat

theorem sw_one (c i : Nat) (y : Nat → Bool) : ∀ n, i < n → sw (fun j => cond (Nat.beq j i) c 0) y n = cond (y i) c 0
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    show sw (fun j => cond (Nat.beq j i) c 0) y n + cond (y n) (cond (Nat.beq n i) c 0) 0 = cond (y i) c 0
    cases Nat.lt_or_ge i n with
    | inl l =>
      rw [sw_one c i y n l, LibAccMod2Affine.beq_ne (Nat.ne_of_gt l)]
      cases y n <;> exact Nat.add_zero _
    | inr g =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      have z : sw (fun j => cond (Nat.beq j i) c 0) y n = 0 := by
        have zz : ∀ m, m ≤ i → sw (fun j => cond (Nat.beq j i) c 0) y m = 0 := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro hm
            show sw (fun j => cond (Nat.beq j i) c 0) y m + cond (y m) (cond (Nat.beq m i) c 0) 0 = 0
            rw [ih (Nat.le_of_succ_le hm), LibAccMod2Affine.beq_ne (Nat.ne_of_lt hm)]
            cases y m <;> rfl
        exact zz n (by rw [e]; exact Nat.le_refl n)
      rw [z, ← e, LibMod.beq_self, Nat.zero_add]
      cases y i <;> rfl

theorem sw_split (a : Nat → Nat) (y : Nat → Bool) (L : List Nat) (n : Nat) :
    sw a y n = sw (aOff a L) y n + sw (aOn a L) y n := by
  rw [← sw_addw]
  exact LibAccDep2Sub.sw_wcongr a _ y n (fun j _ => by
    show a j = cond (memB L j) 0 (a j) + cond (memB L j) (a j) 0
    cases memB L j
    · rfl
    · show a j = 0 + a j; rw [Nat.zero_add])

theorem sw_on (a : Nat → Nat) (y : Nat → Bool) : ∀ (L : List Nat) (n : Nat), nd L = true →
    (∀ j, memB L j = true → j < n) → sw (aOn a L) y n = swL a L y
  | [], n, _, _ => by
    show sw (aOn a []) y n = 0
    induction n with
    | zero => rfl
    | succ n ih => show sw (aOn a []) y n + cond (y n) (aOn a [] n) 0 = 0; rw [ih (fun j h => Bool.noConfusion h)]; cases y n <;> rfl
  | i :: L, n, hn, hm => by
    have hn' : (!memB L i && nd L) = true := hn
    have mi : memB L i = false := by
      cases h : memB L i
      · rfl
      · rw [h] at hn'; exact Bool.noConfusion hn'
    have ndL : nd L = true := by rw [mi] at hn'; exact hn'
    have hi : i < n := hm i (by show (Nat.beq i i || memB L i) = true; rw [LibMod.beq_self]; rfl)
    have pt : ∀ j, aOn a (i :: L) j = cond (Nat.beq j i) (a i) 0 + aOn a L j := by
      intro j
      show cond (Nat.beq j i || memB L j) (a j) 0 = cond (Nat.beq j i) (a i) 0 + cond (memB L j) (a j) 0
      cases e : Nat.beq j i
      · show cond (memB L j) (a j) 0 = 0 + cond (memB L j) (a j) 0; rw [Nat.zero_add]
      · have ej : j = i := LibMod.beq_true e
        rw [ej, mi]; rfl
    rw [LibAccDep2Sub.sw_wcongr _ (fun j => cond (Nat.beq j i) (a i) 0 + aOn a L j) y n (fun j _ => pt j), sw_addw,
      sw_one (a i) i y n hi, sw_on a y L n ndL (fun j hj => hm j (by show (Nat.beq j i || memB L j) = true; rw [hj, Bool.or_true]))]
    rfl

theorem off_ind (a : Nat → Nat) (L : List Nat) (n : Nat) (y y' : Nat → Bool)
    (h : ∀ j, memB L j = false → y j = y' j) : sw (aOff a L) y n = sw (aOff a L) y' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sw (aOff a L) y n + cond (y n) (aOff a L n) 0 = sw (aOff a L) y' n + cond (y' n) (aOff a L n) 0
    rw [ih]
    cases m : memB L n
    · rw [h n m]
    · show _ + cond (y n) (cond (memB L n) 0 (a n)) 0 = _ + cond (y' n) (cond (memB L n) 0 (a n)) 0
      rw [m]; cases y n <;> cases y' n <;> rfl

/-- **Coefficient of x_L for a MOD_6 gate with weights a on [0, n).** -/
theorem subXL_gate (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (L : List Nat) (hn : nd L = true)
    (hm : ∀ j, memB L j = true → j < n) (x : Nat → Bool) :
    subXL L (fun y => h (md 6 (sw a y n))) x = DL (L.map a) (fun v => h (md 6 v)) (sw (aOff a L) x n) := by
  rw [subXL_congr L _ (fun y => (fun v => h (md 6 v)) (sw (aOff a L) y n + swL a L y)) x (fun y _ => by
    show h (md 6 (sw a y n)) = h (md 6 (sw (aOff a L) y n + swL a L y))
    rw [sw_split a y L n, sw_on a y L n hn hm])]
  exact subXL_w (fun v => h (md 6 v)) a L (fun y => sw (aOff a L) y n) x hn (fun y y' hy => off_ind a L n y y' hy)

end LibAccMixCoef

#print axioms LibAccMixCoef.swL
#print axioms LibAccMixCoef.DL
#print axioms LibAccMixCoef.DL_shift
#print axioms LibAccMixCoef.subXL_w
#print axioms LibAccMixCoef.aOff
#print axioms LibAccMixCoef.aOn
#print axioms LibAccMixCoef.sw_addw
#print axioms LibAccMixCoef.sw_one
#print axioms LibAccMixCoef.sw_split
#print axioms LibAccMixCoef.sw_on
#print axioms LibAccMixCoef.off_ind
#print axioms LibAccMixCoef.subXL_gate
