/-
  lib/acc/AccPairSymAndUpper.lean — T46 shared library, P vs NP cell 5' (round 522). Matching upper bound for the
  SYM_m o AND block-pair bound: fkM B on k blocks of B bits is computed by a MOD_2 top over B*k*k literal ANDs, each
  of two variables (fk_upper): u = B*(k*c+b)+s gives the AND x_(Bb+s) x_(Bc+s) with coefficient [b < c]. Against
  AccPairManyCount.dep_symand_many (m = 2, D = B - 1, t_u <= 2) this is tight up to a factor about 4.
    xor_f, xor_assoc', xs_congr, xs_shift, xs_blocks, md2_par, tm2, beq_ind, blt_succ_ne, andL_two, xs_and, xs_tail, row_xs, fk_xs,
    lt_blk, sI, bI, cI, PU, cfU, dec_u, fk_upper
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairManyCount
import lib.acc.AccPairColE
namespace LibAccPairSymAndUpper
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccPairTouch (ipB)
open LibAccPairModM (bvM rowM fkM)
open LibAccPairCol (xs ip_xs)
open LibAccPairSymAnd (andL CSA)

theorem xor_f (a : Bool) : xor a false = a := by cases a <;> rfl

theorem xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xs_congr (f g : Nat → Bool) : ∀ N, (∀ i, i < N → f i = g i) → xs f N = xs g N
  | 0, _ => rfl
  | N + 1, h => by
    show xor (xs f N) (f N) = xor (xs g N) (g N)
    rw [xs_congr f g N (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self N))), h N (Nat.lt_succ_self N)]

theorem xs_shift (f : Nat → Bool) (a : Nat) : ∀ N, xs f (a + N) = xor (xs f a) (xs (fun t => f (a + t)) N)
  | 0 => (xor_f _).symm
  | N + 1 => by
    show xor (xs f (a + N)) (f (a + N)) = xor (xs f a) (xor (xs (fun t => f (a + t)) N) (f (a + N)))
    rw [xs_shift f a N, xor_assoc']

theorem xs_blocks (f : Nat → Bool) (m : Nat) : ∀ k, xs f (m * k) = xs (fun b => xs (fun t => f (m * b + t)) m) k
  | 0 => rfl
  | k + 1 => by
    show xs f (m * k + m) = xor (xs (fun b => xs (fun t => f (m * b + t)) m) k) (xs (fun t => f (m * k + t)) m)
    rw [xs_shift, xs_blocks f m k]

theorem md2_par (G : Nat → Bool) : ∀ N, md 2 (gsum (fun u => ind (G u)) N) = ind (xs G N)
  | 0 => rfl
  | N + 1 => by
    show md 2 (gsum (fun u => ind (G u)) N + ind (G N)) = ind (xor (xs G N) (G N))
    rw [← md_add_l (by decide : 0 < 2), md2_par G N]
    cases xs G N <;> cases G N <;> rfl

theorem tm2 (p a : Bool) : ind p * md 2 (ind a) = ind (p && a) := by
  cases p <;> cases a <;> rfl

theorem beq_ind (b : Bool) : Nat.beq (ind b) 1 = b := by cases b <;> rfl

theorem blt_succ_ne (i n : Nat) (h : i ≠ n) : Nat.blt i (n + 1) = Nat.blt i n := by
  match Nat.lt_or_ge i n with
  | .inl l => rw [LibAccSignQ.blt_lt l, LibAccSignQ.blt_lt (Nat.lt_succ_of_lt l)]
  | .inr g =>
    have l : n < i := Nat.lt_of_le_of_ne g (fun e => h e.symm)
    rw [LibAccPairAbsC.blt_f g, LibAccPairAbsC.blt_f (Nat.succ_le_of_lt l)]

/-- a literal AND of two positive variables i1 < i2. -/
theorem andL_two (x : Nat → Bool) (i1 i2 : Nat) (h12 : i1 < i2) : ∀ n,
    andL (fun j => Nat.beq j i1 || Nat.beq j i2) (fun _ => false) x n
      = (cond (Nat.blt i1 n) (x i1) true && cond (Nat.blt i2 n) (x i2) true)
  | 0 => rfl
  | n + 1 => by
    show (andL (fun j => Nat.beq j i1 || Nat.beq j i2) (fun _ => false) x n
        && (!(Nat.beq n i1 || Nat.beq n i2) || x n) && (!false || !x n)) = _
    rw [andL_two x i1 i2 h12 n]
    have tt : ∀ v : Bool, (!false || !v) = true := fun v => rfl
    rw [tt, Bool.and_true]
    match Nat.lt_or_ge n i1 with
    | .inl l1 =>
      have n1 : n ≠ i1 := Nat.ne_of_lt l1
      have n2 : n ≠ i2 := Nat.ne_of_lt (Nat.lt_trans l1 h12)
      rw [LibAccMod2Affine.beq_ne n1, LibAccMod2Affine.beq_ne n2, blt_succ_ne i1 n (fun e => n1 e.symm),
        blt_succ_ne i2 n (fun e => n2 e.symm)]
      show _ = (_ && _)
      rw [show (!(false || false) || x n) = true from rfl, Bool.and_true]
    | .inr g1 =>
      match Nat.lt_or_ge i1 n with
      | .inl l1 =>
        have n1 : n ≠ i1 := fun e => Nat.lt_irrefl n (e ▸ l1)
        rw [LibAccMod2Affine.beq_ne n1, blt_succ_ne i1 n (fun e => n1 e.symm), Bool.false_or]
        match Nat.lt_or_ge i2 n with
        | .inl l2 =>
          have n2 : n ≠ i2 := fun e => Nat.lt_irrefl n (e ▸ l2)
          rw [LibAccMod2Affine.beq_ne n2, blt_succ_ne i2 n (fun e => n2 e.symm)]
          show _ = _; rw [show (!false || x n) = true from rfl, Bool.and_true]
        | .inr g2 =>
          match Nat.lt_or_ge n i2 with
          | .inl l3 =>
            have n2 : n ≠ i2 := Nat.ne_of_lt l3
            rw [LibAccMod2Affine.beq_ne n2, blt_succ_ne i2 n (fun e => n2 e.symm)]
            show _ = _; rw [show (!false || x n) = true from rfl, Bool.and_true]
          | .inr g3 =>
            have e2 : n = i2 := Nat.le_antisymm g2 g3
            subst e2
            rw [LibMod.beq_self, LibAccPairAbsC.blt_f (Nat.le_refl n), LibAccSignQ.blt_lt (Nat.lt_succ_self n), LibAccSignQ.blt_lt l1]
            cases x i1 <;> cases x n <;> rfl
      | .inr g4 =>
        have e1 : n = i1 := Nat.le_antisymm g4 g1
        subst e1
        have n2 : n ≠ i2 := Nat.ne_of_lt h12
        rw [LibMod.beq_self, LibAccPairAbsC.blt_f (Nat.le_refl n), LibAccSignQ.blt_lt (Nat.lt_succ_self n),
          blt_succ_ne i2 n (fun e => n2 e.symm), LibAccPairAbsC.blt_f (Nat.le_of_lt h12)]
        cases x n <;> rfl

theorem xs_and (p : Bool) (f : Nat → Bool) : ∀ N, xs (fun s => p && f s) N = (p && xs f N)
  | 0 => by cases p <;> rfl
  | N + 1 => by
    show xor (xs (fun s => p && f s) N) (p && f N) = (p && xor (xs f N) (f N))
    rw [xs_and p f N]
    cases p <;> rfl

theorem xs_tail (f : Nat → Bool) (c : Nat) (hz : ∀ b, c ≤ b → f b = false) : ∀ d, xs f (c + d) = xs f c
  | 0 => rfl
  | d + 1 => by
    show xor (xs f (c + d)) (f (c + d)) = xs f c
    rw [hz (c + d) (Nat.le_add_right c d), xor_f, xs_tail f c hz d]

theorem row_xs (B : Nat) (x : Nat → Bool) (c : Nat) : ∀ N, N ≤ c →
    xs (fun b => Nat.blt b c && ipB (bvM B x b) (bvM B x c) B) N = rowM B x c N
  | 0, _ => rfl
  | N + 1, h => by
    show xor (xs (fun b => Nat.blt b c && ipB (bvM B x b) (bvM B x c) B) N) (Nat.blt N c && ipB (bvM B x N) (bvM B x c) B)
      = xor (rowM B x c N) (ipB (bvM B x N) (bvM B x c) B)
    rw [row_xs B x c N (Nat.le_of_succ_le h), LibAccSignQ.blt_lt (Nat.lt_of_succ_le h), Bool.true_and]

theorem fk_xs (B : Nat) (x : Nat → Bool) : ∀ k, fkM B x k = xs (fun c => rowM B x c c) k
  | 0 => rfl
  | k + 1 => by
    show xor (fkM B x k) (rowM B x k k) = xor (xs (fun c => rowM B x c c) k) (rowM B x k k)
    rw [fk_xs B x k]

theorem lt_blk (B k b s : Nat) (hs : s < B) (hb : b < k) : B * b + s < B * k :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hs _) (Nat.mul_le_mul_left B (Nat.succ_le_of_lt hb))

def sI (B u : Nat) : Nat := md B u
def bI (B k u : Nat) : Nat := md k (dv B u)
def cI (B k u : Nat) : Nat := dv k (dv B u)
def PU (B k : Nat) (u j : Nat) : Bool := Nat.beq j (B * bI B k u + sI B u) || Nat.beq j (B * cI B k u + sI B u)
def cfU (B k : Nat) (u : Nat) : Nat := ind (Nat.blt (bI B k u) (cI B k u))

theorem dec_u (B k b c s : Nat) (hs : s < B) (hb : b < k) :
    sI B (B * (k * c + b) + s) = s ∧ bI B k (B * (k * c + b) + s) = b ∧ cI B k (B * (k * c + b) + s) = c := by
  have u1 := md_unique (n := B) (a := B * (k * c + b) + s) hs rfl
  have u2 := md_unique (n := k) (a := k * c + b) hb rfl
  refine ⟨u1.1, ?_, ?_⟩
  · show md k (dv B _) = b; rw [u1.2]; exact u2.1
  · show dv k (dv B _) = c; rw [u1.2]; exact u2.2

/-- **Upper bound: a MOD_2 top over B*k*k two-variable ANDs computes fkM B on k blocks.** -/
theorem fk_upper (B k : Nat) (x : Nat → Bool) :
    CSA 2 (B * k) (B * (k * k)) (PU B k) (fun _ _ => false) (cfU B k) (fun v => Nat.beq v 1) x = fkM B x k := by
  let G : Nat → Bool := fun u => Nat.blt (bI B k u) (cI B k u) && andL (PU B k u) (fun _ => false) x (B * k)
  have e1 : gsum (fun u => cfU B k u * md 2 (ind (andL (PU B k u) (fun _ => false) x (B * k)))) (B * (k * k))
      = gsum (fun u => ind (G u)) (B * (k * k)) :=
    gsum_congr _ _ _ (fun u _ => tm2 _ _)
  show Nat.beq (md 2 (gsum (fun u => cfU B k u * md 2 (ind (andL (PU B k u) (fun _ => false) x (B * k))))
    (B * (k * k)))) 1 = fkM B x k
  rw [e1, md2_par, beq_ind, xs_blocks, xs_blocks, fk_xs]
  apply xs_congr
  intro c hc
  have e2 : xs (fun b => xs (fun t => G (B * (k * c + b) + t)) B) k
      = xs (fun b => Nat.blt b c && ipB (bvM B x b) (bvM B x c) B) k := by
    apply xs_congr
    intro b hb
    have e3 : xs (fun t => G (B * (k * c + b) + t)) B = xs (fun t => Nat.blt b c && (x (B * b + t) && x (B * c + t))) B := by
      apply xs_congr
      intro s hs
      have d := dec_u B k b c s hs hb
      show (Nat.blt (bI B k _) (cI B k _) && andL (PU B k _) (fun _ => false) x (B * k)) = _
      rw [d.2.1, d.2.2]
      cases eb : Nat.blt b c
      · rfl
      · have hbc : b < c := Nat.le_of_ble_eq_true eb
        have p : PU B k (B * (k * c + b) + s) = fun j => Nat.beq j (B * b + s) || Nat.beq j (B * c + s) := by
          show (fun j => Nat.beq j (B * bI B k _ + sI B _) || Nat.beq j (B * cI B k _ + sI B _)) = _
          rw [d.1, d.2.1, d.2.2]
        have i12 : B * b + s < B * c + s := Nat.lt_of_lt_of_le (lt_blk B c b s hs hbc) (Nat.le_add_right _ _)
        rw [p, andL_two x _ _ i12, LibAccSignQ.blt_lt (lt_blk B k b s hs hb), LibAccSignQ.blt_lt (lt_blk B k c s hs hc)]
        rfl
    rw [e3, xs_and, ← ip_xs]
    rfl
  rw [e2]
  obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt hc)
  rw [← hd, xs_tail _ c (fun b hb => by
    show (Nat.blt b c && _) = false
    rw [LibAccPairAbsC.blt_f hb]; rfl), row_xs B x c c (Nat.le_refl c)]

end LibAccPairSymAndUpper

#print axioms LibAccPairSymAndUpper.xor_f
#print axioms LibAccPairSymAndUpper.xor_assoc'
#print axioms LibAccPairSymAndUpper.xs_congr
#print axioms LibAccPairSymAndUpper.xs_shift
#print axioms LibAccPairSymAndUpper.xs_blocks
#print axioms LibAccPairSymAndUpper.md2_par
#print axioms LibAccPairSymAndUpper.tm2
#print axioms LibAccPairSymAndUpper.beq_ind
#print axioms LibAccPairSymAndUpper.blt_succ_ne
#print axioms LibAccPairSymAndUpper.andL_two
#print axioms LibAccPairSymAndUpper.xs_and
#print axioms LibAccPairSymAndUpper.xs_tail
#print axioms LibAccPairSymAndUpper.row_xs
#print axioms LibAccPairSymAndUpper.fk_xs
#print axioms LibAccPairSymAndUpper.lt_blk
#print axioms LibAccPairSymAndUpper.dec_u
#print axioms LibAccPairSymAndUpper.fk_upper
