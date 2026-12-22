/-
  lib/acc/AccSymAndLite.lean — T46 shared library, P vs NP cell 5' (round 516, for window 5's chain 3). A light,
  self-contained copy (imports only lib.ModN) of the SYM_m o AND block-pair bound: definitions and lemmas copied
  from AccDep2Sep, AccHashSum, AccHashCnt, AccHashAvg, AccIndep, AccPhpEq, AccRowSig, AccPairTouch, AccPairFk,
  AccPairModM, AccPairModM3, AccPairAbsG, AccPairCount, AccPairSymAnd, AccPairSymAndB, under one namespace.
  Main statement: dep_symandB_fk — a top T((sum_u c_u [AND_u]) mod m) over literal ANDs computing fkM B (blocks of
  B >= m bits) has k*k <= k + sum_u t_u^2, t_u the blocks AND u touches.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN
namespace LibAccSymAndLite
set_option autoImplicit false
open LibMod

theorem beq_ne {k t : Nat} (h : k ≠ t) : Nat.beq k t = false :=
  match hb : Nat.beq k t with
  | true => absurd (Nat.eq_of_beq_eq_true hb) h
  | false => rfl

theorem blt_lt {t L : Nat} (h : t < L) : Nat.blt t L = true := Nat.ble_eq_true_of_le h

theorem blt_ge (L t : Nat) : Nat.blt (L + t) L = false := by
  cases q : Nat.blt (L + t) L
  · rfl
  · have h : L + t + 1 ≤ L := Nat.le_of_ble_eq_true q
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right L t)) h) (Nat.lt_irrefl L)

def gsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => gsum f r + f r

theorem gsum_congr (f g : Nat → Nat) : ∀ r, (∀ i, i < r → f i = g i) → gsum f r = gsum g r
  | 0, _ => rfl
  | r + 1, h => by
    show gsum f r + f r = gsum g r + g r
    rw [gsum_congr f g r (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self r))), h r (Nat.lt_succ_self r)]

theorem gsum_add (a b : Nat → Nat) : ∀ N, gsum (fun y => a y + b y) N = gsum a N + gsum b N
  | 0 => rfl
  | N + 1 => by
    show gsum (fun y => a y + b y) N + (a N + b N) = gsum a N + a N + (gsum b N + b N)
    rw [gsum_add a b N]
    generalize gsum a N = A
    generalize gsum b N = B
    lib_nat

theorem gsum_swap (f : Nat → Nat → Nat) (P : Nat) : ∀ N,
    gsum (fun x => gsum (f x) P) N = gsum (fun y => gsum (fun x => f x y) N) P
  | 0 => by
    show 0 = gsum (fun _ => 0) P
    have z : ∀ m, gsum (fun _ => 0) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => show gsum (fun _ => 0) m + 0 = 0; rw [ih]
    rw [z P]
  | N + 1 => by
    show gsum (fun x => gsum (f x) P) N + gsum (f N) P = gsum (fun y => gsum (fun x => f x y) N + f N y) P
    rw [gsum_swap f P N, gsum_add]

def ind (b : Bool) : Nat := cond b 1 0

theorem gsum_const (c : Nat) : ∀ N, gsum (fun _ => c) N = N * c
  | 0 => (Nat.zero_mul c).symm
  | N + 1 => by
    show gsum (fun _ => c) N + c = (N + 1) * c
    rw [gsum_const c N, Nat.succ_mul]

theorem gsum_le (f g : Nat → Nat) : ∀ N, (∀ i, i < N → f i ≤ g i) → gsum f N ≤ gsum g N
  | 0, _ => Nat.le_refl 0
  | N + 1, h => Nat.add_le_add (gsum_le f g N (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self N)))) (h N (Nat.lt_succ_self N))

theorem gsum_mul (c : Nat) (f : Nat → Nat) : ∀ N, gsum (fun i => c * f i) N = c * gsum f N
  | 0 => (Nat.mul_zero c).symm
  | N + 1 => by
    show gsum (fun i => c * f i) N + c * f N = c * (gsum f N + f N)
    rw [gsum_mul c f N, Nat.mul_add]

theorem gsum_pos (f : Nat → Nat) (j0 : Nat) : ∀ n, j0 < n → f j0 ≤ gsum f n
  | 0, h => absurd h (Nat.not_lt_zero j0)
  | n + 1, h => by
    show f j0 ≤ gsum f n + f n
    match Nat.lt_or_ge j0 n with
    | .inl l => exact Nat.le_trans (gsum_pos f j0 n l) (Nat.le_add_right _ _)
    | .inr g =>
      have e : j0 = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [e]; exact Nat.le_add_left _ _

/-- search the first M values for v. -/
theorem find_eq (c : Nat → Nat) (v : Nat) : ∀ M, (∃ i, i < M ∧ c i = v) ∨ (∀ i, i < M → c i ≠ v)
  | 0 => Or.inr (fun i h => absurd h (Nat.not_lt_zero i))
  | M + 1 => match find_eq c v M with
    | Or.inl ⟨i, hi, he⟩ => Or.inl ⟨i, Nat.lt_succ_of_lt hi, he⟩
    | Or.inr hn => match Nat.decEq (c M) v with
      | isTrue he => Or.inl ⟨M, Nat.lt_succ_self M, he⟩
      | isFalse hne => Or.inr (fun i hi => (Nat.lt_or_ge i M).elim (fun h => hn i h)
          (fun h => (Nat.le_antisymm (Nat.le_of_lt_succ hi) h) ▸ hne))

/-- **Pigeonhole with the colliding pair.** -/
theorem php_eq : ∀ M (c : Nat → Nat), (∀ i, i ≤ M → c i < M) → ∃ i j, i < j ∧ j ≤ M ∧ c i = c j
  | 0, c, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | M + 1, c, h => match find_eq c (c (M + 1)) (M + 1) with
    | Or.inl ⟨i, hi, he⟩ => ⟨i, M + 1, hi, Nat.le_refl _, he⟩
    | Or.inr hn =>
      let c' : Nat → Nat := fun i => match Nat.decEq (c i) M with
        | isTrue _ => c (M + 1)
        | isFalse _ => c i
      have hc' : ∀ i, i ≤ M → c' i < M := fun i hi => by
        show (match Nat.decEq (c i) M with | isTrue _ => c (M + 1) | isFalse _ => c i) < M
        match Nat.decEq (c i) M with
        | isTrue e =>
          have hv : c (M + 1) ≠ M := fun ev => hn i (Nat.lt_succ_of_le hi) (e.trans ev.symm)
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h (M + 1) (Nat.le_refl _))) hv
        | isFalse ne => exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h i (Nat.le_succ_of_le hi))) ne
      match php_eq M c' hc' with
      | ⟨i, j, hij, hj, he⟩ => by
        have hi : i ≤ M := Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)
        refine ⟨i, j, hij, Nat.le_succ_of_le hj, ?_⟩
        revert he
        show (match Nat.decEq (c i) M with | isTrue _ => c (M + 1) | isFalse _ => c i) =
          (match Nat.decEq (c j) M with | isTrue _ => c (M + 1) | isFalse _ => c j) → c i = c j
        match Nat.decEq (c i) M, Nat.decEq (c j) M with
        | isTrue ei, isTrue ej => exact fun _ => ei.trans ej.symm
        | isTrue _, isFalse _ => exact fun e => absurd e.symm (hn j (Nat.lt_succ_of_le hj))
        | isFalse _, isTrue _ => exact fun e => absurd e (hn i (Nat.lt_succ_of_le hi))
        | isFalse _, isFalse _ => exact fun e => e

theorem cond_split (b : Bool) (u v : Nat) : cond b u v = cond b u 0 + cond b 0 v := by
  cases b
  · exact (Nat.zero_add v).symm
  · exact (Nat.add_zero u).symm

def anyT (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => anyT p t || p t

theorem anyT_true (p : Nat → Bool) : ∀ N, anyT p N = true → ∃ t, t < N ∧ p t = true
  | 0, h => absurd h (fun e => Bool.noConfusion e)
  | N + 1, h => by
    cases h1 : anyT p N
    · have h2 : p N = true := by
        have w : (anyT p N || p N) = true := h
        rw [h1] at w; exact w
      exact ⟨N, Nat.lt_succ_self N, h2⟩
    · obtain ⟨t, ht, hp⟩ := anyT_true p N h1
      exact ⟨t, Nat.lt_succ_of_lt ht, hp⟩

theorem anyT_false (p : Nat → Bool) : ∀ N, anyT p N = false → ∀ t, t < N → p t = false
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | N + 1, h, t, ht => by
    have w : (anyT p N || p N) = false := h
    cases h1 : anyT p N
    · rw [h1] at w
      match Nat.lt_or_ge t N with
      | .inl l => exact anyT_false p N h1 t l
      | .inr g =>
        have e : t = N := Nat.le_antisymm (Nat.le_of_lt_succ ht) g
        rw [e]; exact w
    · rw [h1] at w; exact absurd w (fun e => Bool.noConfusion e)

/-- inner product of the first N coordinates, mod 2. -/
def ipB (y z : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => xor (ipB y z t) (y t && z t)

/-- 0, e_0, ..., e_5. -/
def uv : Nat → Nat → Bool
  | 0 => fun _ => false
  | i + 1 => fun s => Nat.beq s i

theorem ip_ev (u : Nat) (z : Nat → Bool) : ∀ N, ipB (fun s => Nat.beq s u) z N = (Nat.blt u N && z u)
  | 0 => rfl
  | N + 1 => by
    show xor (ipB (fun s => Nat.beq s u) z N) (Nat.beq N u && z N) = (Nat.blt u (N + 1) && z u)
    rw [ip_ev u z N]
    match Nat.lt_or_ge u N with
    | .inl l =>
      rw [blt_lt l, blt_lt (Nat.lt_succ_of_lt l), beq_ne (Nat.ne_of_gt l)]
      cases z u <;> rfl
    | .inr g =>
      match Nat.lt_or_ge N u with
      | .inl l2 =>
        obtain ⟨d, hd⟩ := Nat.le.dest l2
        have hu : u = N + (1 + d) := hd.symm.trans (Nat.add_assoc N 1 d)
        have e1 : Nat.blt u N = false := by rw [hu]; exact blt_ge N (1 + d)
        have e2 : Nat.blt u (N + 1) = false := by rw [← hd]; exact blt_ge (N + 1) d
        rw [e1, e2, beq_ne (Nat.ne_of_lt l2)]
        rfl
      | .inr g2 =>
        have e : u = N := Nat.le_antisymm g2 g
        rw [e]
        have e1 : Nat.blt N N = false := blt_ge N 0
        rw [e1, blt_lt (Nat.lt_succ_self N), LibMod.beq_self N]
        cases z N <;> rfl

theorem ip_zero (z : Nat → Bool) : ∀ N, ipB (fun _ => false) z N = false
  | 0 => rfl
  | N + 1 => by show xor (ipB (fun _ => false) z N) false = false; rw [ip_zero z N]; rfl

theorem ip_congr (y y' z z' : Nat → Bool) : ∀ N, (∀ s, s < N → y s = y' s) → (∀ s, s < N → z s = z' s) →
    ipB y z N = ipB y' z' N
  | 0, _, _ => rfl
  | N + 1, hy, hz => by
    show xor (ipB y z N) (y N && z N) = xor (ipB y' z' N) (y' N && z' N)
    rw [ip_congr y y' z z' N (fun s hs => hy s (Nat.lt_succ_of_lt hs)) (fun s hs => hz s (Nat.lt_succ_of_lt hs)),
      hy N (Nat.lt_succ_self N), hz N (Nat.lt_succ_self N)]

theorem step_val (b b0 : Nat) (p V : Bool) :
    xor (p && Nat.blt b0 b && V) (Nat.beq b b0 && p && V) = (p && Nat.blt b0 (b + 1) && V) := by
  match Nat.lt_or_ge b0 b with
  | .inl l =>
    rw [blt_lt l, blt_lt (Nat.lt_succ_of_lt l), beq_ne (Nat.ne_of_gt l)]
    cases p <;> cases V <;> rfl
  | .inr g =>
    match Nat.lt_or_ge b b0 with
    | .inl l2 =>
      obtain ⟨d, hd⟩ := Nat.le.dest l2
      have hu : b0 = b + (1 + d) := hd.symm.trans (Nat.add_assoc b 1 d)
      have e1 : Nat.blt b0 b = false := by rw [hu]; exact blt_ge b (1 + d)
      have e2 : Nat.blt b0 (b + 1) = false := by rw [← hd]; exact blt_ge (b + 1) d
      rw [e1, e2, beq_ne (Nat.ne_of_lt l2)]
      cases p <;> cases V <;> rfl
    | .inr g2 =>
      have e : b = b0 := Nat.le_antisymm g g2
      have z0 : Nat.blt b0 b0 = false := blt_ge b0 0
      rw [e, z0, blt_lt (Nat.lt_succ_self b0), LibMod.beq_self]
      cases p <;> cases V <;> rfl

theorem ip_zero_r (y : Nat → Bool) : ∀ N, ipB y (fun _ => false) N = false
  | 0 => rfl
  | N + 1 => by
    show xor (ipB y (fun _ => false) N) (y N && false) = false
    rw [ip_zero_r y N, Bool.and_false]; rfl

def blkM (m b j : Nat) : Bool := Nat.beq (dv m j) b

def embM (m b c : Nat) (y z : Nat → Bool) : Nat → Bool :=
  fun j => cond (blkM m b j) (y (md m j)) (blkM m c j && z (md m j))

def bvM (m : Nat) (x : Nat → Bool) (b : Nat) : Nat → Bool := fun s => x (m * b + s)

def rowM (m : Nat) (x : Nat → Bool) (c : Nat) : Nat → Bool
  | 0 => false
  | b + 1 => xor (rowM m x c b) (ipB (bvM m x b) (bvM m x c) m)

def fkM (m : Nat) (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | c + 1 => xor (fkM m x c) (rowM m x c c)

theorem bv_embM (m : Nat) (b0 c0 : Nat) (y z : Nat → Bool) (d s : Nat) (hs : s < m) :
    bvM m (embM m b0 c0 y z) d s = cond (Nat.beq d b0) (y s) (Nat.beq d c0 && z s) := by
  have u := md_unique (n := m) (a := m * d + s) hs rfl
  show cond (Nat.beq (dv m (m * d + s)) b0) (y (md m (m * d + s))) (Nat.beq (dv m (m * d + s)) c0 && z (md m (m * d + s)))
    = cond (Nat.beq d b0) (y s) (Nat.beq d c0 && z s)
  rw [u.1, u.2]

theorem term_valM (m : Nat) (b0 c0 : Nat) (hbc : b0 < c0) (y z : Nat → Bool) (b c : Nat) (hb : b < c) :
    ipB (bvM m (embM m b0 c0 y z) b) (bvM m (embM m b0 c0 y z) c) m = (Nat.beq b b0 && Nat.beq c c0 && ipB y z m) := by
  have E := bv_embM m b0 c0 y z
  cases q1 : Nat.beq b b0
  · cases q2 : Nat.beq b c0
    · have zb : ∀ s, s < m → bvM m (embM m b0 c0 y z) b s = (fun _ => false) s := fun s hs => by
        rw [E b s hs, q1, q2]; rfl
      rw [ip_congr _ (fun _ => false) _ (bvM m (embM m b0 c0 y z) c) m zb (fun _ _ => rfl), ip_zero]; rfl
    · have e : b = c0 := LibMod.beq_true q2
      have n1 : Nat.beq c b0 = false := beq_ne (Nat.ne_of_gt (Nat.lt_trans hbc (e ▸ hb)))
      have n2 : Nat.beq c c0 = false := beq_ne (Nat.ne_of_gt (e ▸ hb))
      have zc : ∀ s, s < m → bvM m (embM m b0 c0 y z) c s = (fun _ => false) s := fun s hs => by
        rw [E c s hs, n1, n2]; rfl
      rw [ip_congr _ (bvM m (embM m b0 c0 y z) b) _ (fun _ => false) m (fun _ _ => rfl) zc, ip_zero_r]; rfl
  · have e : b = b0 := LibMod.beq_true q1
    have n1 : Nat.beq c b0 = false := beq_ne (Nat.ne_of_gt (e ▸ hb))
    have yb : ∀ s, s < m → bvM m (embM m b0 c0 y z) b s = y s := fun s hs => by rw [E b s hs, q1]; rfl
    cases q2 : Nat.beq c c0
    · have zc : ∀ s, s < m → bvM m (embM m b0 c0 y z) c s = (fun _ => false) s := fun s hs => by
        rw [E c s hs, n1, q2]; rfl
      rw [ip_congr _ (bvM m (embM m b0 c0 y z) b) _ (fun _ => false) m (fun _ _ => rfl) zc, ip_zero_r]; rfl
    · have zc : ∀ s, s < m → bvM m (embM m b0 c0 y z) c s = z s := fun s hs => by
        rw [E c s hs, n1, q2]; rfl
      rw [ip_congr _ y _ z m yb zc]; rfl

theorem row_valM (m : Nat) (b0 c0 : Nat) (hbc : b0 < c0) (y z : Nat → Bool) (c : Nat) :
    ∀ b, b ≤ c → rowM m (embM m b0 c0 y z) c b = (Nat.beq c c0 && Nat.blt b0 b && ipB y z m)
  | 0, _ => by
    show false = (Nat.beq c c0 && Nat.blt b0 0 && ipB y z m)
    rw [show Nat.blt b0 0 = false from blt_ge 0 b0 ▸ (by rw [Nat.zero_add])]
    cases Nat.beq c c0 <;> rfl
  | b + 1, h => by
    show xor (rowM m (embM m b0 c0 y z) c b) (ipB (bvM m (embM m b0 c0 y z) b) (bvM m (embM m b0 c0 y z) c) m) = _
    rw [row_valM m b0 c0 hbc y z c b (Nat.le_of_succ_le h), term_valM m b0 c0 hbc y z b c (Nat.lt_of_succ_le h)]
    have w := step_val b b0 (Nat.beq c c0) (ipB y z m)
    rw [← w]

theorem fk_valM (m : Nat) (b0 c0 : Nat) (hbc : b0 < c0) (y z : Nat → Bool) :
    ∀ c, fkM m (embM m b0 c0 y z) c = (Nat.blt c0 c && ipB y z m)
  | 0 => by
    show false = (Nat.blt c0 0 && ipB y z m)
    rw [show Nat.blt c0 0 = false from blt_ge 0 c0 ▸ (by rw [Nat.zero_add])]; rfl
  | c + 1 => by
    show xor (fkM m (embM m b0 c0 y z) c) (rowM m (embM m b0 c0 y z) c c) = _
    rw [fk_valM m b0 c0 hbc y z c, row_valM m b0 c0 hbc y z c c (Nat.le_refl c)]
    have w := step_val c c0 true (ipB y z m)
    cases q : Nat.beq c c0
    · have w' : xor (Nat.blt c0 c && ipB y z m) false = (Nat.blt c0 (c + 1) && ipB y z m) := by
        rw [q] at w
        have a1 : (true && Nat.blt c0 c && ipB y z m) = (Nat.blt c0 c && ipB y z m) := by cases Nat.blt c0 c <;> rfl
        have a2 : (true && Nat.blt c0 (c + 1) && ipB y z m) = (Nat.blt c0 (c + 1) && ipB y z m) := by
          cases Nat.blt c0 (c + 1) <;> rfl
        rw [a1, a2] at w
        rw [← w]; rfl
      rw [← w']
      rfl
    · have e : c = c0 := LibMod.beq_true q
      have z0 : Nat.blt c0 c0 = false := blt_ge c0 0
      rw [e, blt_lt hbc, z0, blt_lt (Nat.lt_succ_self c0)]
      cases ipB y z m <;> rfl

theorem fk_embM (m : Nat) (k b0 c0 : Nat) (hbc : b0 < c0) (hc : c0 < k) (y z : Nat → Bool) :
    fkM m (embM m b0 c0 y z) k = ipB y z m := by
  rw [fk_valM m b0 c0 hbc y z k, blt_lt hc]
  cases ipB y z m <;> rfl

theorem emb_diffA (m b c : Nat) (w z z' : Nat → Bool) (j : Nat) (h : embM m b c w z j ≠ embM m b c w z' j) :
    blkM m c j = true := by
  have hv : ∀ t : Nat → Bool, embM m b c w t j = cond (blkM m b j) (w (md m j)) (blkM m c j && t (md m j)) := fun _ => rfl
  rw [hv, hv] at h
  cases hb : blkM m b j
  · cases hc : blkM m c j
    · rw [hb, hc] at h; exact absurd rfl h
    · rfl
  · rw [hb] at h; exact absurd rfl h

theorem emb_diffB (m b c : Nat) (w w' z : Nat → Bool) (j : Nat) (h : embM m b c w z j ≠ embM m b c w' z j) :
    blkM m b j = true := by
  have hv : ∀ t : Nat → Bool, embM m b c t z j = cond (blkM m b j) (t (md m j)) (blkM m c j && z (md m j)) := fun _ => rfl
  rw [hv, hv] at h
  cases hb : blkM m b j
  · rw [hb] at h; exact absurd rfl h
  · rfl

/-- **No one-sided top layer computes an inner product of length L ≥ m, for any embedding E.** -/
theorem pair_absG (m L : Nat) (hpos : 0 < m) (hmL : m ≤ L) (E : (Nat → Bool) → (Nat → Bool) → Nat → Bool) (r : Nat) (G : Nat → (Nat → Bool) → Nat) (h : Nat → Nat → Nat)
    (T : Nat → Bool) (isA : Nat → Bool)
    (hA : ∀ g, g < r → isA g = true → ∀ w z z' : Nat → Bool,
      md m (G g (E w z)) = md m (G g (E w z')))
    (hB : ∀ g, g < r → isA g = false → ∀ w w' z : Nat → Bool,
      md m (G g (E w z)) = md m (G g (E w' z)))
    (hc : ∀ y z : Nat → Bool, T (md m (gsum (fun g => h g (md m (G g (E y z)))) r)) = ipB y z L) : False := by
  let Z0 : Nat → Bool := fun _ => false
  let As : (Nat → Bool) → Nat := fun w => gsum (fun g => cond (isA g) (h g (md m (G g (E w Z0)))) 0) r
  let Rs : (Nat → Bool) → (Nat → Bool) → Nat := fun w z =>
    gsum (fun g => cond (isA g) 0 (h g (md m (G g (E w z))))) r
  have key : ∀ w z : Nat → Bool, gsum (fun g => h g (md m (G g (E w z)))) r = As w + Rs w z := by
    intro w z
    show _ = gsum _ r + gsum _ r
    rw [← gsum_add]
    apply gsum_congr
    intro g hg
    rw [← cond_split]
    cases ha : isA g
    · rfl
    · show h g (md m (G g (E w z))) = h g (md m (G g (E w Z0)))
      rw [hA g hg ha w z Z0]
  have rest : ∀ y y' z : Nat → Bool, Rs y z = Rs y' z := by
    intro y y' z
    apply gsum_congr
    intro g hg
    cases ha : isA g
    · show h g (md m (G g (E y z))) = h g (md m (G g (E y' z)))
      rw [hB g hg ha y y' z]
    · rfl
  have rows : ∀ y y' z : Nat → Bool, md m (As y) = md m (As y') → ipB y z L = ipB y' z L := by
    intro y y' z he
    rw [← hc y z, ← hc y' z, key y z, key y' z, rest y y' z, md_add hpos, he, ← md_add hpos]
  obtain ⟨i, j, hij, hjm, heq⟩ := php_eq m (fun i => md m (As (uv i))) (fun i _ => md_lt hpos _)
  match j, hij, hjm with
  | 0, h0, _ => exact absurd h0 (Nat.not_lt_zero i)
  | j' + 1, hij', hjm' =>
    have r1 := rows (uv i) (uv (j' + 1)) (fun s => Nat.beq s j') heq
    have v2 : ipB (uv (j' + 1)) (fun s => Nat.beq s j') L = true := by
      show ipB (fun s => Nat.beq s j') (fun s => Nat.beq s j') L = true
      rw [ip_ev, blt_lt (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hjm') hmL), LibMod.beq_self]; rfl
    have v1 : ipB (uv i) (fun s => Nat.beq s j') L = false := by
      match i, hij' with
      | 0, _ => exact ip_zero _ L
      | i' + 1, hi =>
        show ipB (fun s => Nat.beq s i') (fun s => Nat.beq s j') L = false
        rw [ip_ev, beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ hi)), Bool.and_false]
    rw [v1, v2] at r1
    exact Bool.noConfusion r1

theorem ind_and (p q : Bool) : ind (p && q) = ind p * ind q := by
  cases p <;> cases q <;> rfl

theorem sum_diag0 (b : Nat) : ∀ m, m ≤ b → gsum (fun c => ind (Nat.beq b c)) m = 0
  | 0, _ => rfl
  | m + 1, h => by
    show gsum (fun c => ind (Nat.beq b c)) m + ind (Nat.beq b m) = 0
    rw [sum_diag0 b m (Nat.le_of_succ_le h), beq_ne (Nat.ne_of_gt (Nat.lt_of_succ_le h))]
    rfl

theorem sum_diag (b : Nat) : ∀ m, gsum (fun c => ind (Nat.beq b c)) m ≤ 1
  | 0 => Nat.zero_le 1
  | m + 1 => by
    show gsum (fun c => ind (Nat.beq b c)) m + ind (Nat.beq b m) ≤ 1
    cases q : Nat.beq b m
    · exact sum_diag b m
    · have e : b = m := LibMod.beq_true q
      rw [sum_diag0 b m (Nat.le_of_eq e.symm)]
      exact Nat.le_refl 1

theorem one_le_pair (k r : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → ∃ g, g < r ∧ T g b = true ∧ T g c = true) (b c : Nat) (hb : b < k) (hc : c < k) :
    1 ≤ ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r := by
  cases q : Nat.beq b c
  · obtain ⟨g, hg, h1, h2⟩ := h b c hb hc (fun e => by rw [e, LibMod.beq_self] at q; exact Bool.noConfusion q)
    have p := gsum_pos (fun g => ind (T g b && T g c)) g r hg
    have v : ind (T g b && T g c) = 1 := by rw [h1, h2]; rfl
    rw [v] at p
    exact Nat.le_trans p (Nat.le_add_left _ _)
  · exact Nat.le_add_right 1 _

theorem sq_sum (k : Nat) (t : Nat → Bool) :
    gsum (fun b => gsum (fun c => ind (t b && t c)) k) k
      = gsum (fun b => ind (t b)) k * gsum (fun b => ind (t b)) k := by
  have e1 : gsum (fun b => gsum (fun c => ind (t b && t c)) k) k
      = gsum (fun b => gsum (fun c => ind (t c)) k * ind (t b)) k := by
    apply gsum_congr
    intro b _
    rw [Nat.mul_comm, ← gsum_mul]
    apply gsum_congr
    intro c _
    exact ind_and (t b) (t c)
  rw [e1, Nat.mul_comm, ← gsum_mul]

/-- **Pair counting.** -/
theorem pair_count (k r : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → ∃ g, g < r ∧ T g b = true ∧ T g c = true) :
    k * k ≤ k + gsum (fun g => gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k) r := by
  have s1 : gsum (fun _ => gsum (fun _ => 1) k) k ≤
      gsum (fun b => gsum (fun c => ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r) k) k :=
    gsum_le _ _ k (fun b hb => gsum_le _ _ k (fun c hc => one_le_pair k r T h b c hb hc))
  have c1 : gsum (fun _ => gsum (fun _ => 1) k) k = k * k := by
    rw [gsum_const 1 k]
    show gsum (fun _ => k * 1) k = k * k
    rw [gsum_const, Nat.mul_one]
  have s2 : gsum (fun b => gsum (fun c => ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r) k) k
      = gsum (fun b => gsum (fun c => ind (Nat.beq b c)) k) k
        + gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k := by
    rw [← gsum_add]
    apply gsum_congr
    intro b _
    exact gsum_add _ _ k
  have s3 : gsum (fun b => gsum (fun c => ind (Nat.beq b c)) k) k ≤ k := by
    have w := gsum_le (fun b => gsum (fun c => ind (Nat.beq b c)) k) (fun _ => 1) k (fun b _ => sum_diag b k)
    rw [gsum_const, Nat.mul_one] at w
    exact w
  have s4 : gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k
      = gsum (fun g => gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k) r := by
    have i1 : gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k
        = gsum (fun b => gsum (fun g => gsum (fun c => ind (T g b && T g c)) k) r) k := by
      apply gsum_congr
      intro b _
      exact gsum_swap (fun c g => ind (T g b && T g c)) r k
    rw [i1, gsum_swap (fun b g => gsum (fun c => ind (T g b && T g c)) k) r k]
    apply gsum_congr
    intro g _
    exact sq_sum k (T g)
  rw [c1, s2, s4] at s1
  exact Nat.le_trans s1 (Nat.add_le_add_right s3 _)

/-- AND of the literals: x j for P j, not x j for Q j (j < n). -/
def andL (P Q : Nat → Bool) (x : Nat → Bool) : Nat → Bool
  | 0 => true
  | j + 1 => andL P Q x j && (!P j || x j) && (!Q j || !x j)

def touchL (m n : Nat) (P Q : Nat → Bool) (c : Nat) : Bool := anyT (fun j => (P j || Q j) && blkM m c j) n

def CSA (m n U : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat) (T : Nat → Bool) (x : Nat → Bool) : Bool :=
  T (md m (gsum (fun u => cf u * md m (ind (andL (P u) (Q u) x n))) U))

theorem andL_agree (P Q : Nat → Bool) (x x' : Nat → Bool) :
    ∀ n, (∀ j, j < n → x j ≠ x' j → (P j || Q j) = false) → andL P Q x n = andL P Q x' n
  | 0, _ => rfl
  | n + 1, h => by
    show (andL P Q x n && (!P n || x n) && (!Q n || !x n)) = (andL P Q x' n && (!P n || x' n) && (!Q n || !x' n))
    rw [andL_agree P Q x x' n (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    cases hx : x n <;> cases hx' : x' n
    · rfl
    · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
      cases hp : P n <;> cases hq : Q n <;> rw [hp, hq] at z <;> first | rfl | exact Bool.noConfusion z
    · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
      cases hp : P n <;> cases hq : Q n <;> rw [hp, hq] at z <;> first | rfl | exact Bool.noConfusion z
    · rfl

theorem touchL_off (m n : Nat) (P Q : Nat → Bool) (c : Nat) (ht : touchL m n P Q c = false) (j : Nat) (hj : j < n)
    (hb : blkM m c j = true) : (P j || Q j) = false := by
  have p := anyT_false _ n ht j hj
  cases hs : (P j || Q j)
  · rfl
  · rw [hs, hb] at p; exact Bool.noConfusion p

/-- **SYM_m o AND with blocks of B >= m bits: each block pair needs an AND touching both blocks.** -/
theorem pair_symandB (m B : Nat) (hpos : 0 < m) (hmB : m ≤ B) (n U : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat)
    (T : Nat → Bool) (b c : Nat)
    (hc : ∀ y z : Nat → Bool, CSA m n U P Q cf T (embM B b c y z) = ipB y z B) :
    ∃ u, u < U ∧ touchL B n (P u) (Q u) b = true ∧ touchL B n (P u) (Q u) c = true := by
  cases hk : anyT (fun u => touchL B n (P u) (Q u) b && touchL B n (P u) (Q u) c) U
  · exfalso
    have no2 := anyT_false _ U hk
    exact pair_absG m B hpos hmB (embM B b c) U (fun u x => ind (andL (P u) (Q u) x n)) (fun u v => cf u * v) T
      (fun u => !touchL B n (P u) (Q u) c)
      (fun u _ ha w z z' => by
        cases e : touchL B n (P u) (Q u) c
        · rw [andL_agree (P u) (Q u) _ _ n (fun j hj hne => touchL_off B n (P u) (Q u) c e j hj (emb_diffA B b c w z z' j hne))]
        · rw [e] at ha; exact Bool.noConfusion ha)
      (fun u hu ha w w' z => by
        have hcu : touchL B n (P u) (Q u) c = true := by
          cases e : touchL B n (P u) (Q u) c
          · rw [e] at ha; exact Bool.noConfusion ha
          · rfl
        have w2 := no2 u hu
        rw [hcu, Bool.and_true] at w2
        rw [andL_agree (P u) (Q u) _ _ n (fun j hj hne => touchL_off B n (P u) (Q u) b w2 j hj (emb_diffB B b c w w' z j hne))])
      hc
  · obtain ⟨u, hu, hb2⟩ := anyT_true _ U hk
    refine ⟨u, hu, ?_, ?_⟩
    · cases e : touchL B n (P u) (Q u) b
      · rw [e] at hb2; exact Bool.noConfusion hb2
      · rfl
    · cases e : touchL B n (P u) (Q u) c
      · rw [e, Bool.and_false] at hb2; exact Bool.noConfusion hb2
      · rfl

/-- **SYM_m o AND circuits for fkM with blocks of B >= m bits.** -/
theorem dep_symandB_fk (m B : Nat) (hpos : 0 < m) (hmB : m ≤ B) (n U k : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, CSA m n U P Q cf T x = fkM B x k) :
    k * k ≤ k + gsum (fun u => gsum (fun b => ind (touchL B n (P u) (Q u) b)) k
      * gsum (fun b => ind (touchL B n (P u) (Q u) b)) k) U := by
  apply pair_count k U (fun u b => touchL B n (P u) (Q u) b)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_symandB m B hpos hmB n U P Q cf T b c (fun y z => (hC _).trans (fk_embM B k b c l hck y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨u0, hu, h1, h2⟩ := pair_symandB m B hpos hmB n U P Q cf T c b (fun y z => (hC _).trans (fk_embM B k c b l hbk y z))
    exact ⟨u0, hu, h2, h1⟩

end LibAccSymAndLite

#print axioms LibAccSymAndLite.beq_ne
#print axioms LibAccSymAndLite.blt_lt
#print axioms LibAccSymAndLite.blt_ge
#print axioms LibAccSymAndLite.gsum_congr
#print axioms LibAccSymAndLite.gsum_add
#print axioms LibAccSymAndLite.gsum_swap
#print axioms LibAccSymAndLite.gsum_const
#print axioms LibAccSymAndLite.gsum_le
#print axioms LibAccSymAndLite.gsum_mul
#print axioms LibAccSymAndLite.gsum_pos
#print axioms LibAccSymAndLite.find_eq
#print axioms LibAccSymAndLite.php_eq
#print axioms LibAccSymAndLite.cond_split
#print axioms LibAccSymAndLite.anyT_true
#print axioms LibAccSymAndLite.anyT_false
#print axioms LibAccSymAndLite.ip_ev
#print axioms LibAccSymAndLite.ip_zero
#print axioms LibAccSymAndLite.ip_congr
#print axioms LibAccSymAndLite.step_val
#print axioms LibAccSymAndLite.ip_zero_r
#print axioms LibAccSymAndLite.bv_embM
#print axioms LibAccSymAndLite.term_valM
#print axioms LibAccSymAndLite.row_valM
#print axioms LibAccSymAndLite.fk_valM
#print axioms LibAccSymAndLite.fk_embM
#print axioms LibAccSymAndLite.emb_diffA
#print axioms LibAccSymAndLite.emb_diffB
#print axioms LibAccSymAndLite.pair_absG
#print axioms LibAccSymAndLite.ind_and
#print axioms LibAccSymAndLite.sum_diag0
#print axioms LibAccSymAndLite.sum_diag
#print axioms LibAccSymAndLite.one_le_pair
#print axioms LibAccSymAndLite.sq_sum
#print axioms LibAccSymAndLite.pair_count
#print axioms LibAccSymAndLite.andL_agree
#print axioms LibAccSymAndLite.touchL_off
#print axioms LibAccSymAndLite.pair_symandB
#print axioms LibAccSymAndLite.dep_symandB_fk
