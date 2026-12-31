/-
  T330 piece 420. found/Pnp420 -- from majority to parity: a formula for majority of 2n bits gives
  a formula for parity of n bits, three levels deeper and about 2(n + 1) times larger
  (route W: sixty-second piece).

  Fixing the bits n .. n + j - 1 of a majority formula M to 1 and the rest beyond n to 0 (subst,
  tau) gives the threshold "cnt a n + j >= n" (ev_T); the count equals n - j exactly when the
  thresholds for j and j - 1 differ (hit0, hitS); parity of the first n bits is the parity of the
  count (par_cnt), so parity is the OR over j <= n of [count = n - j] AND [parity of n - j]
  (or_hit). The formula P = OR_j (const AND T_j AND NOT T_(j-1)) has depth three more than M,
  size at most (n + 1)(2 sz M + 3) + 1, and variables below n (maj_to_par).
    * bn, cnt, oddB, cst, neg, subst, litV, tau, yv, OrD, termF, termsD, parF;
    * par_cnt, oddB_add, px_px, cnt_le, le_ex, add_cancel, blt_t, blt_f, ev_cst, ev_neg, ev_subst,
      ev_tau, cnt_yv_lo, cnt_yv_mid, cnt_yv_hi, cnt_yv, ev_T, ble_beq0, hit0, hitS, orD_false,
      or_hit, sz_neg, sz_subst, dp_mono, dp_neg, dp_subst, vars_subst, ev_term, maj_to_par.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp419

namespace Found.Pnp420

open Found.RootComp (Lit evalLit)
open Found.Pnp417 (AC evA evAO evAA sz szL VarsLt VarsLtL AllL DpLe)
open Found.Pnp217 (parN px_not_l)
open Found.Pnp211 (px)
open Found.Pnp414 (beq_t beq_f)
open Found.Pnp393 (beq_self')

def bn : Bool -> Nat
  | true => 1
  | false => 0

/-- The number of ones among the first n bits. -/
def cnt (a : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => cnt a n + bn (a n)

def oddB : Nat -> Bool
  | 0 => false
  | k + 1 => !(oddB k)

/-- The constant formulas: true is the empty AND, false the empty OR. -/
def cst : Bool -> AC
  | true => .gand []
  | false => .gor []

mutual
def neg : AC -> AC
  | .lit x => .lit (!x.1, x.2)
  | .gor l => .gand (negL l)
  | .gand l => .gor (negL l)
def negL : List AC -> List AC
  | [] => []
  | g :: l => neg g :: negL l
end

mutual
/-- Replace every literal x by the formula tau x. -/
def subst (tau : Lit -> AC) : AC -> AC
  | .lit x => tau x
  | .gor l => .gor (substL tau l)
  | .gand l => .gand (substL tau l)
def substL (tau : Lit -> AC) : List AC -> List AC
  | [] => []
  | g :: l => subst tau g :: substL tau l
end

def litV : Bool -> Bool -> Bool
  | true, p => p
  | false, p => !p

/-- Variables below n stay; n .. n + j - 1 become 1, the others 0. -/
def tau (n j : Nat) (x : Lit) : AC :=
  cond (Nat.blt x.2 n) (.lit x) (cst (litV x.1 (Nat.blt x.2 (n + j))))

def yv (n j : Nat) (a : Nat -> Bool) (v : Nat) : Bool :=
  cond (Nat.blt v n) (a v) (Nat.blt v (n + j))

/-- f n || f (n - 1) || ... || f 0. -/
def OrD (f : Nat -> Bool) : Nat -> Bool
  | 0 => f 0 || false
  | n + 1 => f (n + 1) || OrD f n

def termF (n : Nat) (M : AC) : Nat -> AC
  | 0 => .gand [cst (px (oddB 0) (oddB n)), subst (tau n 0) M]
  | j + 1 => .gand [cst (px (oddB (j + 1)) (oddB n)), subst (tau n (j + 1)) M, neg (subst (tau n j) M)]

def termsD (n : Nat) (M : AC) : Nat -> List AC
  | 0 => [termF n M 0]
  | j + 1 => termF n M (j + 1) :: termsD n M j

/-- The parity formula built from M. -/
def parF (n : Nat) (M : AC) : AC := .gor (termsD n M n)

/-! ## Counting -/

theorem par_cnt (a : Nat -> Bool) : forall n, parN a n = oddB (cnt a n)
  | 0 => rfl
  | n + 1 => by
    show px (a n) (parN a n) = oddB (cnt a n + bn (a n))
    rw [par_cnt a n]
    cases a n with
    | true => rfl
    | false => rfl

theorem oddB_add (c : Nat) : forall j, oddB (c + j) = px (oddB j) (oddB c)
  | 0 => rfl
  | j + 1 => by
    show (!(oddB (c + j))) = px (!(oddB j)) (oddB c)
    rw [oddB_add c j, px_not_l]

theorem px_px : forall x y : Bool, px x (px x y) = y
  | true, true => rfl
  | true, false => rfl
  | false, _ => rfl

theorem cnt_le (a : Nat -> Bool) : forall n, cnt a n <= n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show cnt a n + bn (a n) <= n + 1
    cases a n with
    | true => exact Nat.succ_le_succ (cnt_le a n)
    | false => exact Nat.le_succ_of_le (cnt_le a n)

theorem le_ex (c n : Nat) (h : c <= n) : Exists fun k => c + k = n := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    have ⟨k, e⟩ := ih
    exact ⟨k + 1, congrArg Nat.succ e⟩

theorem add_cancel : forall (c j k : Nat), c + j = c + k -> j = k
  | 0, j, k, e => by rw [Nat.zero_add, Nat.zero_add] at e; exact e
  | c + 1, j, k, e => by
    rw [Nat.succ_add, Nat.succ_add] at e
    exact add_cancel c j k (Nat.succ.inj e)

theorem blt_t (v n : Nat) (h : v < n) : Nat.blt v n = true := Nat.ble_eq_true_of_le h

theorem blt_f (v n : Nat) (h : n <= v) : Nat.blt v n = false := by
  cases e : Nat.blt v n with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl v)

/-! ## Values -/

theorem ev_cst (a : Nat -> Bool) : forall b, evA a (cst b) = b
  | true => rfl
  | false => rfl

mutual
theorem ev_neg (a : Nat -> Bool) : forall g : AC, evA a (neg g) = !(evA a g)
  | .lit x => by
    show evalLit a (!x.1, x.2) = !(evalLit a x)
    cases x with
    | mk s v => cases s with
      | true => rfl
      | false => exact (Found.Pnp337.not_not' (a v)).symm
  | .gor l => by
    show evAA a (negL l) = !(evAO a l)
    exact ev_negO a l
  | .gand l => by
    show evAO a (negL l) = !(evAA a l)
    exact ev_negA a l
theorem ev_negO (a : Nat -> Bool) : forall l : List AC, evAA a (negL l) = !(evAO a l)
  | [] => rfl
  | g :: l => by
    show (evA a (neg g) && evAA a (negL l)) = !(evA a g || evAO a l)
    rw [ev_neg a g, ev_negO a l]
    cases evA a g <;> cases evAO a l <;> rfl
theorem ev_negA (a : Nat -> Bool) : forall l : List AC, evAO a (negL l) = !(evAA a l)
  | [] => rfl
  | g :: l => by
    show (evA a (neg g) || evAO a (negL l)) = !(evA a g && evAA a l)
    rw [ev_neg a g, ev_negA a l]
    cases evA a g <;> cases evAA a l <;> rfl
end

mutual
theorem ev_subst (a b : Nat -> Bool) (tau : Lit -> AC) (ht : forall x, evA a (tau x) = evalLit b x) :
    forall g : AC, evA a (subst tau g) = evA b g
  | .lit x => ht x
  | .gor l => ev_substO a b tau ht l
  | .gand l => ev_substA a b tau ht l
theorem ev_substO (a b : Nat -> Bool) (tau : Lit -> AC) (ht : forall x, evA a (tau x) = evalLit b x) :
    forall l : List AC, evAO a (substL tau l) = evAO b l
  | [] => rfl
  | g :: l => by
    show (evA a (subst tau g) || evAO a (substL tau l)) = (evA b g || evAO b l)
    rw [ev_subst a b tau ht g, ev_substO a b tau ht l]
theorem ev_substA (a b : Nat -> Bool) (tau : Lit -> AC) (ht : forall x, evA a (tau x) = evalLit b x) :
    forall l : List AC, evAA a (substL tau l) = evAA b l
  | [] => rfl
  | g :: l => by
    show (evA a (subst tau g) && evAA a (substL tau l)) = (evA b g && evAA b l)
    rw [ev_subst a b tau ht g, ev_substA a b tau ht l]
end

theorem ev_tau (n j : Nat) (a : Nat -> Bool) (x : Lit) : evA a (tau n j x) = evalLit (yv n j a) x := by
  cases x with
  | mk s v =>
    show evA a (cond (Nat.blt v n) (.lit (s, v)) (cst (litV s (Nat.blt v (n + j))))) = evalLit (yv n j a) (s, v)
    cases e : Nat.blt v n with
    | true =>
      have hy : yv n j a v = a v := by
        show cond (Nat.blt v n) (a v) (Nat.blt v (n + j)) = a v
        rw [e]
        rfl
      show evalLit a (s, v) = evalLit (yv n j a) (s, v)
      cases s with
      | true => exact hy.symm
      | false => exact congrArg (fun b => !b) hy.symm
    | false =>
      have hy : yv n j a v = Nat.blt v (n + j) := by
        show cond (Nat.blt v n) (a v) (Nat.blt v (n + j)) = _
        rw [e]
        rfl
      show evA a (cst (litV s (Nat.blt v (n + j)))) = evalLit (yv n j a) (s, v)
      rw [ev_cst]
      cases s with
      | true => exact hy.symm
      | false => exact congrArg (fun b => !b) hy.symm

theorem cnt_yv_lo (n j : Nat) (a : Nat -> Bool) : forall m, m <= n -> cnt (yv n j a) m = cnt a m
  | 0, _ => rfl
  | m + 1, h => by
    show cnt (yv n j a) m + bn (cond (Nat.blt m n) (a m) (Nat.blt m (n + j))) = cnt a m + bn (a m)
    rw [cnt_yv_lo n j a m (Nat.le_of_succ_le h), blt_t m n h]
    rfl

theorem cnt_yv_mid (n j : Nat) (a : Nat -> Bool) : forall i, i <= j -> cnt (yv n j a) (n + i) = cnt a n + i
  | 0, _ => cnt_yv_lo n j a n (Nat.le_refl n)
  | i + 1, h => by
    show cnt (yv n j a) (n + i) + bn (cond (Nat.blt (n + i) n) (a (n + i)) (Nat.blt (n + i) (n + j))) =
      cnt a n + i + 1
    rw [cnt_yv_mid n j a i (Nat.le_of_succ_le h), blt_f (n + i) n (Nat.le_add_right n i),
      blt_t (n + i) (n + j) (Nat.add_lt_add_left h n)]
    rfl

theorem cnt_yv_hi (n j : Nat) (a : Nat -> Bool) : forall z, cnt (yv n j a) (n + j + z) = cnt a n + j
  | 0 => cnt_yv_mid n j a j (Nat.le_refl j)
  | z + 1 => by
    show cnt (yv n j a) (n + j + z) +
      bn (cond (Nat.blt (n + j + z) n) (a (n + j + z)) (Nat.blt (n + j + z) (n + j))) = cnt a n + j
    rw [cnt_yv_hi n j a z, blt_f (n + j + z) n (Nat.le_trans (Nat.le_add_right n j) (Nat.le_add_right _ z)),
      blt_f (n + j + z) (n + j) (Nat.le_add_right _ z)]
    rfl

theorem cnt_yv (n j : Nat) (a : Nat -> Bool) (h : j <= n) : cnt (yv n j a) (n + n) = cnt a n + j := by
  have ⟨z, e⟩ := le_ex j n h
  have h2 : n + n = n + j + z := by rw [Nat.add_assoc, e]
  rw [h2]
  exact cnt_yv_hi n j a z

/-- The threshold formula: cnt a n + j >= n. -/
theorem ev_T (n j : Nat) (M : AC) (hM : forall a, evA a M = Nat.ble n (cnt a (n + n))) (h : j <= n)
    (a : Nat -> Bool) : evA a (subst (tau n j) M) = Nat.ble n (cnt a n + j) := by
  rw [ev_subst a (yv n j a) (tau n j) (ev_tau n j a) M, hM, cnt_yv n j a h]

theorem ble_beq0 (c n : Nat) (h : c <= n) : Nat.ble n c = Nat.beq c n := by
  cases e : Nat.ble n c with
  | true => rw [Nat.le_antisymm h (Nat.le_of_ble_eq_true e), beq_self']
  | false =>
    exact (beq_f c n (fun ec => by
      rw [ec, Nat.ble_eq_true_of_le (Nat.le_refl n)] at e
      exact Bool.noConfusion e)).symm

theorem hit0 (c n : Nat) (h : c <= n) : (Nat.ble n (c + 0) && true) = Nat.beq (c + 0) n := by
  show (Nat.ble n c && true) = Nat.beq c n
  rw [ble_beq0 c n h]
  cases Nat.beq c n <;> rfl

theorem hitS (c n j : Nat) :
    (Nat.ble n (c + (j + 1)) && ((!(Nat.ble n (c + j))) && true)) = Nat.beq (c + (j + 1)) n := by
  cases e : Nat.ble n (c + j) with
  | true =>
    have h1 : n <= c + j := Nat.le_of_ble_eq_true e
    rw [beq_f (c + (j + 1)) n (fun ec => by
      rw [← ec] at h1
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self (c + j)) h1))]
    cases Nat.ble n (c + (j + 1)) <;> rfl
  | false =>
    have h1 : c + j < n := by
      cases Nat.lt_or_ge (c + j) n with
      | inl h => exact h
      | inr h =>
        rw [Nat.ble_eq_true_of_le h] at e
        exact Bool.noConfusion e
    cases e2 : Nat.ble n (c + (j + 1)) with
    | true =>
      have e3 : c + (j + 1) = n := Nat.le_antisymm h1 (Nat.le_of_ble_eq_true e2)
      rw [e3, beq_self']
      rfl
    | false =>
      rw [beq_f (c + (j + 1)) n (fun ec => by
        rw [ec, Nat.ble_eq_true_of_le (Nat.le_refl n)] at e2
        exact Bool.noConfusion e2)]
      rfl

theorem orD_false (f : Nat -> Bool) : forall n, (forall j, j <= n -> f j = false) -> OrD f n = false
  | 0, h => by show (f 0 || false) = false; rw [h 0 (Nat.le_refl 0)]; rfl
  | n + 1, h => by
    show (f (n + 1) || OrD f n) = false
    rw [h (n + 1) (Nat.le_refl _), orD_false f n (fun j hj => h j (Nat.le_succ_of_le hj))]
    rfl

/-- One hit j0 <= n, all other values up to n false: the OR is the hit value. -/
theorem or_hit (f : Nat -> Bool) (j0 : Nat) (v : Bool) (hv : f j0 = v) :
    forall n, j0 <= n -> (forall j, j <= n -> Not (j = j0) -> f j = false) -> OrD f n = v
  | 0, h, _ => by
    have e : j0 = 0 := Nat.le_antisymm h (Nat.zero_le _)
    show (f 0 || false) = v
    rw [← e, hv]
    cases v <;> rfl
  | n + 1, h, ho => by
    show (f (n + 1) || OrD f n) = v
    cases Nat.lt_or_ge n j0 with
    | inl hl =>
      have e : j0 = n + 1 := Nat.le_antisymm h hl
      rw [← e, hv, orD_false f n (fun j hj => ho j (Nat.le_succ_of_le hj) (fun ej => by
        rw [ej, e] at hj
        exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hj)))]
      cases v <;> rfl
    | inr hl =>
      rw [ho (n + 1) (Nat.le_refl _) (fun ej => by
        rw [← ej] at hl
        exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hl)),
        or_hit f j0 v hv n hl (fun j hj => ho j (Nat.le_succ_of_le hj))]
      rfl

/-! ## Size, depth, variables -/

mutual
theorem sz_neg : forall g : AC, sz (neg g) = sz g
  | .lit _ => rfl
  | .gor l => congrArg (fun k => k + 1) (szL_neg l)
  | .gand l => congrArg (fun k => k + 1) (szL_neg l)
theorem szL_neg : forall l : List AC, szL (negL l) = szL l
  | [] => rfl
  | g :: l => by
    show sz (neg g) + szL (negL l) = sz g + szL l
    rw [sz_neg g, szL_neg l]
end

mutual
theorem sz_subst (tau : Lit -> AC) (ht : forall x, sz (tau x) = 1) : forall g : AC, sz (subst tau g) = sz g
  | .lit x => ht x
  | .gor l => congrArg (fun k => k + 1) (szL_subst tau ht l)
  | .gand l => congrArg (fun k => k + 1) (szL_subst tau ht l)
theorem szL_subst (tau : Lit -> AC) (ht : forall x, sz (tau x) = 1) : forall l : List AC, szL (substL tau l) = szL l
  | [] => rfl
  | g :: l => by
    show sz (subst tau g) + szL (substL tau l) = sz g + szL l
    rw [sz_subst tau ht g, szL_subst tau ht l]
end

theorem sz_tau (n j : Nat) (x : Lit) : sz (tau n j x) = 1 := by
  show sz (cond (Nat.blt x.2 n) (.lit x) (cst (litV x.1 (Nat.blt x.2 (n + j))))) = 1
  cases Nat.blt x.2 n with
  | true => rfl
  | false => cases litV x.1 (Nat.blt x.2 (n + j)) <;> rfl

theorem dp_mono : forall (t : Nat) (g : AC), DpLe t g -> DpLe (t + 1) g
  | 0, .lit _, _ => True.intro
  | 0, .gor _, h => nomatch h
  | 0, .gand _, h => nomatch h
  | _ + 1, .lit _, _ => True.intro
  | t + 1, .gor l, h => Found.Pnp417.allL_imp _ _ (fun c hc => dp_mono t c hc) l h
  | t + 1, .gand l, h => Found.Pnp417.allL_imp _ _ (fun c hc => dp_mono t c hc) l h

theorem allL_negL (P Q : AC -> Prop) (h : forall c, P c -> Q (neg c)) : forall l : List AC, AllL P l -> AllL Q (negL l)
  | [], _ => True.intro
  | c :: l, hl => ⟨h c hl.1, allL_negL P Q h l hl.2⟩

theorem allL_substL (tau : Lit -> AC) (P Q : AC -> Prop) (h : forall c, P c -> Q (subst tau c)) :
    forall l : List AC, AllL P l -> AllL Q (substL tau l)
  | [], _ => True.intro
  | c :: l, hl => ⟨h c hl.1, allL_substL tau P Q h l hl.2⟩

theorem dp_neg : forall (t : Nat) (g : AC), DpLe t g -> DpLe t (neg g)
  | 0, .lit _, _ => True.intro
  | 0, .gor _, h => nomatch h
  | 0, .gand _, h => nomatch h
  | _ + 1, .lit _, _ => True.intro
  | t + 1, .gor l, h => allL_negL _ _ (fun c hc => dp_neg t c hc) l h
  | t + 1, .gand l, h => allL_negL _ _ (fun c hc => dp_neg t c hc) l h

theorem dp_subst (tau : Lit -> AC) (ht : forall x, DpLe 1 (tau x)) :
    forall (t : Nat) (g : AC), DpLe t g -> DpLe (t + 1) (subst tau g)
  | 0, .lit x, _ => ht x
  | 0, .gor _, h => nomatch h
  | 0, .gand _, h => nomatch h
  | t + 1, .lit x, _ => by
    have h1 : forall s, DpLe (s + 1) (tau x) := by
      intro s
      induction s with
      | zero => exact ht x
      | succ s ih => exact dp_mono _ _ ih
    exact h1 (t + 1)
  | t + 1, .gor l, h => allL_substL tau _ _ (fun c hc => dp_subst tau ht t c hc) l h
  | t + 1, .gand l, h => allL_substL tau _ _ (fun c hc => dp_subst tau ht t c hc) l h

theorem dp_tau (n j : Nat) (x : Lit) : DpLe 1 (tau n j x) := by
  show DpLe 1 (cond (Nat.blt x.2 n) (.lit x) (cst (litV x.1 (Nat.blt x.2 (n + j)))))
  cases Nat.blt x.2 n with
  | true => exact True.intro
  | false => cases litV x.1 (Nat.blt x.2 (n + j)) <;> exact True.intro

mutual
theorem vars_subst (n : Nat) (tau : Lit -> AC) (ht : forall x, VarsLt n (tau x)) :
    forall g : AC, VarsLt n (subst tau g)
  | .lit x => ht x
  | .gor l => varsL_subst n tau ht l
  | .gand l => varsL_subst n tau ht l
theorem varsL_subst (n : Nat) (tau : Lit -> AC) (ht : forall x, VarsLt n (tau x)) :
    forall l : List AC, VarsLtL n (substL tau l)
  | [] => True.intro
  | g :: l => ⟨vars_subst n tau ht g, varsL_subst n tau ht l⟩
end

mutual
theorem vars_neg (n : Nat) : forall g : AC, VarsLt n g -> VarsLt n (neg g)
  | .lit _, h => h
  | .gor l, h => varsL_neg n l h
  | .gand l, h => varsL_neg n l h
theorem varsL_neg (n : Nat) : forall l : List AC, VarsLtL n l -> VarsLtL n (negL l)
  | [], _ => True.intro
  | g :: l, h => ⟨vars_neg n g h.1, varsL_neg n l h.2⟩
end

theorem vars_tau (n j : Nat) (x : Lit) : VarsLt n (tau n j x) := by
  cases e : Nat.blt x.2 n with
  | true =>
    show VarsLt n (cond (Nat.blt x.2 n) (.lit x) _)
    rw [e]
    exact Nat.le_of_ble_eq_true e
  | false =>
    show VarsLt n (cond (Nat.blt x.2 n) (.lit x) (cst (litV x.1 (Nat.blt x.2 (n + j)))))
    rw [e]
    cases litV x.1 (Nat.blt x.2 (n + j)) <;> exact True.intro

/-! ## The parity formula -/

theorem ev_term (n : Nat) (M : AC) (hM : forall a, evA a M = Nat.ble n (cnt a (n + n))) (a : Nat -> Bool) :
    forall j, j <= n -> evA a (termF n M j) = (px (oddB j) (oddB n) && Nat.beq (cnt a n + j) n)
  | 0, h => by
    show (evA a (cst (px (oddB 0) (oddB n))) && (evA a (subst (tau n 0) M) && true)) = _
    rw [ev_cst, ev_T n 0 M hM h a, hit0 (cnt a n) n (cnt_le a n)]
  | j + 1, h => by
    show (evA a (cst (px (oddB (j + 1)) (oddB n))) && (evA a (subst (tau n (j + 1)) M) &&
      (evA a (neg (subst (tau n j) M)) && true))) = _
    rw [ev_cst, ev_neg, ev_T n (j + 1) M hM h a, ev_T n j M hM (Nat.le_of_succ_le h) a, hitS]

theorem ev_terms (n : Nat) (M : AC) (a : Nat -> Bool) : forall j, evAO a (termsD n M j) = OrD (fun i => evA a (termF n M i)) j
  | 0 => rfl
  | j + 1 => by
    show (evA a (termF n M (j + 1)) || evAO a (termsD n M j)) = _
    rw [ev_terms n M a j]
    rfl

theorem sz_terms (n s : Nat) (M : AC) (hs : sz M <= s) : forall j, szL (termsD n M j) <= (j + 1) * (2 * s + 3)
  | 0 => by
    show sz (cst _) + (sz (subst (tau n 0) M) + 0) + 1 + 0 <= 1 * (2 * s + 3)
    rw [sz_subst _ (sz_tau n 0), Nat.one_mul]
    have h1 : sz (cst (px (oddB 0) (oddB n))) = 1 := by cases px (oddB 0) (oddB n) <;> rfl
    rw [h1]
    show 1 + (sz M + 0) + 1 <= 2 * s + 3
    show 1 + sz M + 1 <= 2 * s + 3
    rw [Nat.add_comm 1 (sz M), Nat.add_assoc]
    exact Nat.add_le_add (Nat.le_trans hs (Nat.le_trans (Nat.le_add_left s s)
      (Nat.le_of_eq (Nat.two_mul s).symm))) (Nat.le_add_left 2 1)
  | j + 1 => by
    show sz (termF n M (j + 1)) + szL (termsD n M j) <= (j + 1 + 1) * (2 * s + 3)
    rw [Nat.succ_mul, Nat.add_comm _ (2 * s + 3)]
    refine Nat.add_le_add ?_ (sz_terms n s M hs j)
    show sz (cst _) + (sz (subst (tau n (j + 1)) M) + (sz (neg (subst (tau n j) M)) + 0)) + 1 <= 2 * s + 3
    rw [sz_neg, sz_subst _ (sz_tau n (j + 1)), sz_subst _ (sz_tau n j), Nat.add_zero]
    have h1 : sz (cst (px (oddB (j + 1)) (oddB n))) = 1 := by cases px (oddB (j + 1)) (oddB n) <;> rfl
    rw [h1, Nat.two_mul]
    show 1 + (sz M + sz M) + 1 <= s + s + 1 + 1 + 1
    rw [Nat.add_comm 1 (sz M + sz M)]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_succ_of_le (Nat.add_le_add hs hs)) 1) 1

theorem dp_terms (n t : Nat) (M : AC) (hd : DpLe t M) : forall j, AllL (fun c => DpLe (t + 2) c) (termsD n M j)
  | 0 => by
    refine ⟨⟨?_, dp_subst _ (dp_tau n 0) t M hd, True.intro⟩, True.intro⟩
    cases px (oddB 0) (oddB n) <;> exact True.intro
  | j + 1 => by
    refine ⟨⟨?_, dp_subst _ (dp_tau n (j + 1)) t M hd,
      dp_neg _ _ (dp_subst _ (dp_tau n j) t M hd), True.intro⟩, dp_terms n t M hd j⟩
    cases px (oddB (j + 1)) (oddB n) <;> exact True.intro

theorem vars_terms (n : Nat) (M : AC) : forall j, VarsLtL n (termsD n M j)
  | 0 => by
    refine ⟨⟨?_, vars_subst n _ (vars_tau n 0) M, True.intro⟩, True.intro⟩
    cases px (oddB 0) (oddB n) <;> exact True.intro
  | j + 1 => by
    refine ⟨⟨?_, vars_subst n _ (vars_tau n (j + 1)) M,
      vars_neg n _ (vars_subst n _ (vars_tau n j) M), True.intro⟩, vars_terms n M j⟩
    cases px (oddB (j + 1)) (oddB n) <;> exact True.intro

/-- A majority formula for 2n bits gives a parity formula for n bits, three levels deeper. -/
theorem maj_to_par (n s t : Nat) (M : AC) (hM : forall a, evA a M = Nat.ble n (cnt a (n + n)))
    (hd : DpLe t M) (hs : sz M <= s) :
    (forall a, evA a (parF n M) = parN a n) /\ DpLe (t + 3) (parF n M) /\
      sz (parF n M) <= (n + 1) * (2 * s + 3) + 1 /\ VarsLt n (parF n M) := by
  refine ⟨fun a => ?_, dp_terms n t M hd n, Nat.add_le_add_right (sz_terms n s M hs n) 1, vars_terms n M n⟩
  have ⟨j0, e0⟩ := le_ex (cnt a n) n (cnt_le a n)
  show evAO a (termsD n M n) = parN a n
  rw [ev_terms, par_cnt]
  have hj0 : j0 <= n := Nat.le_trans (Nat.le_add_left j0 (cnt a n)) (Nat.le_of_eq e0)
  refine or_hit _ j0 _ ?_ n hj0 (fun j hl hj => ?_)
  · show evA a (termF n M j0) = _
    have key : oddB n = px (oddB j0) (oddB (cnt a n)) := (congrArg oddB e0).symm.trans (oddB_add _ _)
    rw [ev_term n M hM a j0 hj0, e0, beq_self', key, px_px]
    cases oddB (cnt a n) <;> rfl
  · show evA a (termF n M j) = false
    rw [ev_term n M hM a j hl, beq_f (cnt a n + j) n (fun e => hj (add_cancel _ _ _ (e.trans e0.symm)))]
    cases px (oddB j) (oddB n) <;> rfl

end Found.Pnp420

#print axioms Found.Pnp420.par_cnt
#print axioms Found.Pnp420.ev_neg
#print axioms Found.Pnp420.ev_subst
#print axioms Found.Pnp420.ev_tau
#print axioms Found.Pnp420.cnt_yv
#print axioms Found.Pnp420.ev_T
#print axioms Found.Pnp420.hit0
#print axioms Found.Pnp420.hitS
#print axioms Found.Pnp420.or_hit
#print axioms Found.Pnp420.sz_subst
#print axioms Found.Pnp420.dp_subst
#print axioms Found.Pnp420.dp_neg
#print axioms Found.Pnp420.vars_subst
#print axioms Found.Pnp420.ev_term
#print axioms Found.Pnp420.sz_terms
#print axioms Found.Pnp420.maj_to_par
#print axioms Found.Pnp420.oddB_add
#print axioms Found.Pnp420.px_px
#print axioms Found.Pnp420.cnt_le
#print axioms Found.Pnp420.le_ex
#print axioms Found.Pnp420.add_cancel
#print axioms Found.Pnp420.blt_t
#print axioms Found.Pnp420.blt_f
#print axioms Found.Pnp420.ev_cst
#print axioms Found.Pnp420.ev_negO
#print axioms Found.Pnp420.ev_negA
#print axioms Found.Pnp420.ev_substO
#print axioms Found.Pnp420.ev_substA
#print axioms Found.Pnp420.cnt_yv_lo
#print axioms Found.Pnp420.cnt_yv_mid
#print axioms Found.Pnp420.cnt_yv_hi
#print axioms Found.Pnp420.ble_beq0
#print axioms Found.Pnp420.orD_false
#print axioms Found.Pnp420.sz_neg
#print axioms Found.Pnp420.szL_neg
#print axioms Found.Pnp420.szL_subst
#print axioms Found.Pnp420.sz_tau
#print axioms Found.Pnp420.dp_mono
#print axioms Found.Pnp420.allL_negL
#print axioms Found.Pnp420.allL_substL
#print axioms Found.Pnp420.dp_tau
#print axioms Found.Pnp420.varsL_subst
#print axioms Found.Pnp420.vars_neg
#print axioms Found.Pnp420.varsL_neg
#print axioms Found.Pnp420.vars_tau
#print axioms Found.Pnp420.ev_terms
#print axioms Found.Pnp420.dp_terms
#print axioms Found.Pnp420.vars_terms
