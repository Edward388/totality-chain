/-
  lib/acc/AccPairFk.lean — T46 shared library, P vs NP cell 5' (round 475, wall W62a: the target of the pair count).
  fk x k = XOR over block pairs b < c < k of the inner product mod 2 of blocks b and c (blocks of 6 inputs, bv).
  On the input emb b0 c0 y z (blocks b0 = y, c0 = z, all else 0) with b0 < c0 < k it is the inner product of y and z
  (fk_emb). Hence every depth-2 MOD_6 circuit C2 computing fk on all inputs satisfies k*k <= k + sum_g t_g^2
  (dep2_fk), t_g the number of blocks on which gate g has a nonzero weight mod 6; with t_g <= F, k*k <= k + F*sum t_g.
    bv, row, fk, ip_congr, ip_zero_r, bv_emb, term_val, step_val, row_val, fk_val, fk_emb, dep2_fk, dep2_fkF
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairCount
namespace LibAccPairFk
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccRowSig (C2)
open LibAccPairTouch (emb blk tch ipB ip_zero pair_touch)
open LibAccPairCount (pair_count pair_countF)
open LibAccSignQ (blt_lt blt_ge)
open LibAccMod2Affine (beq_ne)

def bv (x : Nat → Bool) (b : Nat) : Nat → Bool := fun s => x (6 * b + s)

def row (x : Nat → Bool) (c : Nat) : Nat → Bool
  | 0 => false
  | b + 1 => xor (row x c b) (ipB (bv x b) (bv x c) 6)

def fk (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | c + 1 => xor (fk x c) (row x c c)

theorem ip_congr (y y' z z' : Nat → Bool) : ∀ N, (∀ s, s < N → y s = y' s) → (∀ s, s < N → z s = z' s) →
    ipB y z N = ipB y' z' N
  | 0, _, _ => rfl
  | N + 1, hy, hz => by
    show xor (ipB y z N) (y N && z N) = xor (ipB y' z' N) (y' N && z' N)
    rw [ip_congr y y' z z' N (fun s hs => hy s (Nat.lt_succ_of_lt hs)) (fun s hs => hz s (Nat.lt_succ_of_lt hs)),
      hy N (Nat.lt_succ_self N), hz N (Nat.lt_succ_self N)]

theorem ip_zero_r (y : Nat → Bool) : ∀ N, ipB y (fun _ => false) N = false
  | 0 => rfl
  | N + 1 => by
    show xor (ipB y (fun _ => false) N) (y N && false) = false
    rw [ip_zero_r y N, Bool.and_false]; rfl

theorem bv_emb (b0 c0 : Nat) (y z : Nat → Bool) (d s : Nat) (hs : s < 6) :
    bv (emb b0 c0 y z) d s = cond (Nat.beq d b0) (y s) (Nat.beq d c0 && z s) := by
  have u := md_unique (n := 6) (a := 6 * d + s) hs rfl
  show cond (Nat.beq (dv 6 (6 * d + s)) b0) (y (md 6 (6 * d + s))) (Nat.beq (dv 6 (6 * d + s)) c0 && z (md 6 (6 * d + s)))
    = cond (Nat.beq d b0) (y s) (Nat.beq d c0 && z s)
  rw [u.1, u.2]

theorem term_val (b0 c0 : Nat) (hbc : b0 < c0) (y z : Nat → Bool) (b c : Nat) (hb : b < c) :
    ipB (bv (emb b0 c0 y z) b) (bv (emb b0 c0 y z) c) 6 = (Nat.beq b b0 && Nat.beq c c0 && ipB y z 6) := by
  have E := bv_emb b0 c0 y z
  cases q1 : Nat.beq b b0
  · cases q2 : Nat.beq b c0
    · have zb : ∀ s, s < 6 → bv (emb b0 c0 y z) b s = (fun _ => false) s := fun s hs => by
        rw [E b s hs, q1, q2]; rfl
      rw [ip_congr _ (fun _ => false) _ (bv (emb b0 c0 y z) c) 6 zb (fun _ _ => rfl), ip_zero]; rfl
    · have e : b = c0 := LibMod.beq_true q2
      have n1 : Nat.beq c b0 = false := beq_ne (Nat.ne_of_gt (Nat.lt_trans hbc (e ▸ hb)))
      have n2 : Nat.beq c c0 = false := beq_ne (Nat.ne_of_gt (e ▸ hb))
      have zc : ∀ s, s < 6 → bv (emb b0 c0 y z) c s = (fun _ => false) s := fun s hs => by
        rw [E c s hs, n1, n2]; rfl
      rw [ip_congr _ (bv (emb b0 c0 y z) b) _ (fun _ => false) 6 (fun _ _ => rfl) zc, ip_zero_r]; rfl
  · have e : b = b0 := LibMod.beq_true q1
    have n1 : Nat.beq c b0 = false := beq_ne (Nat.ne_of_gt (e ▸ hb))
    have yb : ∀ s, s < 6 → bv (emb b0 c0 y z) b s = y s := fun s hs => by rw [E b s hs, q1]; rfl
    cases q2 : Nat.beq c c0
    · have zc : ∀ s, s < 6 → bv (emb b0 c0 y z) c s = (fun _ => false) s := fun s hs => by
        rw [E c s hs, n1, q2]; rfl
      rw [ip_congr _ (bv (emb b0 c0 y z) b) _ (fun _ => false) 6 (fun _ _ => rfl) zc, ip_zero_r]; rfl
    · have zc : ∀ s, s < 6 → bv (emb b0 c0 y z) c s = z s := fun s hs => by
        rw [E c s hs, n1, q2]; rfl
      rw [ip_congr _ y _ z 6 yb zc]; rfl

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

theorem row_val (b0 c0 : Nat) (hbc : b0 < c0) (y z : Nat → Bool) (c : Nat) :
    ∀ b, b ≤ c → row (emb b0 c0 y z) c b = (Nat.beq c c0 && Nat.blt b0 b && ipB y z 6)
  | 0, _ => by
    show false = (Nat.beq c c0 && Nat.blt b0 0 && ipB y z 6)
    rw [show Nat.blt b0 0 = false from blt_ge 0 b0 ▸ (by rw [Nat.zero_add])]
    cases Nat.beq c c0 <;> rfl
  | b + 1, h => by
    show xor (row (emb b0 c0 y z) c b) (ipB (bv (emb b0 c0 y z) b) (bv (emb b0 c0 y z) c) 6) = _
    rw [row_val b0 c0 hbc y z c b (Nat.le_of_succ_le h), term_val b0 c0 hbc y z b c (Nat.lt_of_succ_le h)]
    have w := step_val b b0 (Nat.beq c c0) (ipB y z 6)
    rw [← w]

theorem fk_val (b0 c0 : Nat) (hbc : b0 < c0) (y z : Nat → Bool) :
    ∀ c, fk (emb b0 c0 y z) c = (Nat.blt c0 c && ipB y z 6)
  | 0 => by
    show false = (Nat.blt c0 0 && ipB y z 6)
    rw [show Nat.blt c0 0 = false from blt_ge 0 c0 ▸ (by rw [Nat.zero_add])]; rfl
  | c + 1 => by
    show xor (fk (emb b0 c0 y z) c) (row (emb b0 c0 y z) c c) = _
    rw [fk_val b0 c0 hbc y z c, row_val b0 c0 hbc y z c c (Nat.le_refl c)]
    have w := step_val c c0 true (ipB y z 6)
    cases q : Nat.beq c c0
    · have w' : xor (Nat.blt c0 c && ipB y z 6) false = (Nat.blt c0 (c + 1) && ipB y z 6) := by
        rw [q] at w
        have a1 : (true && Nat.blt c0 c && ipB y z 6) = (Nat.blt c0 c && ipB y z 6) := by cases Nat.blt c0 c <;> rfl
        have a2 : (true && Nat.blt c0 (c + 1) && ipB y z 6) = (Nat.blt c0 (c + 1) && ipB y z 6) := by
          cases Nat.blt c0 (c + 1) <;> rfl
        rw [a1, a2] at w
        rw [← w]; rfl
      rw [← w']
      rfl
    · have e : c = c0 := LibMod.beq_true q
      have z0 : Nat.blt c0 c0 = false := blt_ge c0 0
      rw [e, blt_lt hbc, z0, blt_lt (Nat.lt_succ_self c0)]
      cases ipB y z 6 <;> rfl

theorem fk_emb (k b0 c0 : Nat) (hbc : b0 < c0) (hc : c0 < k) (y z : Nat → Bool) :
    fk (emb b0 c0 y z) k = ipB y z 6 := by
  rw [fk_val b0 c0 hbc y z k, blt_lt hc]
  cases ipB y z 6 <;> rfl

/-- **Depth-2 MOD_6 circuits for fk.** -/
theorem dep2_fk (n r k : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C2 n r a h T x = fk x k) :
    k * k ≤ k + gsum (fun g => gsum (fun b => ind (tch (a g) b)) k * gsum (fun b => ind (tch (a g) b)) k) r := by
  apply pair_count k r (fun g b => tch (a g) b)
  intro b c hb hc hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_touch n r a h T b c (fun y z => (hC _).trans (fk_emb k b c l hc y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨g0, hg, h1, h2⟩ := pair_touch n r a h T c b (fun y z => (hC _).trans (fk_emb k c b l hb y z))
    exact ⟨g0, hg, h2, h1⟩

theorem dep2_fkF (n r k F : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C2 n r a h T x = fk x k)
    (hF : ∀ g, g < r → gsum (fun b => ind (tch (a g) b)) k ≤ F) :
    k * k ≤ k + F * gsum (fun g => gsum (fun b => ind (tch (a g) b)) k) r := by
  apply pair_countF k r F (fun g b => tch (a g) b) _ hF
  intro b c hb hc hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_touch n r a h T b c (fun y z => (hC _).trans (fk_emb k b c l hc y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨g0, hg, h1, h2⟩ := pair_touch n r a h T c b (fun y z => (hC _).trans (fk_emb k c b l hb y z))
    exact ⟨g0, hg, h2, h1⟩

end LibAccPairFk

#print axioms LibAccPairFk.ip_congr
#print axioms LibAccPairFk.ip_zero_r
#print axioms LibAccPairFk.bv_emb
#print axioms LibAccPairFk.term_val
#print axioms LibAccPairFk.step_val
#print axioms LibAccPairFk.row_val
#print axioms LibAccPairFk.fk_val
#print axioms LibAccPairFk.fk_emb
#print axioms LibAccPairFk.dep2_fk
#print axioms LibAccPairFk.dep2_fkF
