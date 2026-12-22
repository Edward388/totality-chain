/-
  lib/acc/AccPairPrefix.lean — T46 shared library, P vs NP cell 5' (round 526). fkM B on k blocks of B bits has a
  depth-2 MOD_6 circuit with only B*k gates (fk_prefix): gate u = B*c + s puts weight 3 on bit s of each block b < c
  and weight 1 on x_u, so its sum mod 6 is 3*(prefix count mod 2) + x_u and it accepts the value 4, giving
  x_(Bc+s) and (XOR_(b<c) x_(Bb+s)); the top reads the sum mod 6 mod 2. Since sum_(b<c) x_bs x_cs = x_cs * parity,
  the XOR of all gates is fkM. So the gate count of f_k in depth-2 MOD_6 is at most n (wires about B*k^2/2).
    tsplit, aP, sw_aP, md6_3, g4, xs_false, xs_swap, xs_blt_le, xs_blt, rowM_eq, row_pref, fk_prefix
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairModUpper
import lib.acc.AccPairColR
namespace LibAccPairPrefix
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_mul)
open LibAccPairTouch (ipB)
open LibAccPairModM (bvM rowM fkM C2m)
open LibAccPairCol (xs ip_xs xs_xor)
open LibAccPairColR (gsum_single sw_gs gsum_blocks)
open LibAccPairSymAndUpper (xs_congr xs_blocks md2_par beq_ind xs_and xs_tail fk_xs lt_blk)
open LibAccPairModUpper (md2_md6)

theorem tsplit (v a b : Bool) : cond v (3 * ind a + ind b) 0 = 3 * ind (a && v) + ind (b && v) := by
  cases v <;> cases a <;> cases b <;> rfl

/-- weights of gate u = B*c + s. -/
def aP (B u j : Nat) : Nat := 3 * ind (Nat.beq (md B j) (md B u) && Nat.blt (dv B j) (dv B u)) + ind (Nat.beq j u)

theorem sw_aP (B k c s : Nat) (hs : s < B) (hc : c < k) (x : Nat → Bool) :
    sw (aP B (B * c + s)) x (B * k) = 3 * gsum (fun b => ind (Nat.blt b c && x (B * b + s))) k + ind (x (B * c + s)) := by
  have du := md_unique (n := B) (a := B * c + s) hs rfl
  rw [sw_gs]
  have e1 : gsum (fun j => cond (x j) (aP B (B * c + s) j) 0) (B * k)
      = gsum (fun j => 3 * ind ((Nat.beq (md B j) (md B (B * c + s)) && Nat.blt (dv B j) (dv B (B * c + s))) && x j)
        + ind (Nat.beq j (B * c + s) && x j)) (B * k) :=
    gsum_congr _ _ _ (fun j _ => tsplit _ _ _)
  rw [e1, gsum_add, gsum_mul]
  have eA : gsum (fun j => ind ((Nat.beq (md B j) (md B (B * c + s)) && Nat.blt (dv B j) (dv B (B * c + s))) && x j)) (B * k)
      = gsum (fun b => ind (Nat.blt b c && x (B * b + s))) k := by
    rw [gsum_blocks]
    apply gsum_congr
    intro b _
    refine Eq.trans (gsum_single _ s B ?_ hs) ?_
    · intro t ht hne
      have dt := md_unique (n := B) (a := B * b + t) ht rfl
      show ind ((Nat.beq (md B (B * b + t)) (md B (B * c + s)) && _) && _) = 0
      rw [dt.1, du.1, LibAccMod2Affine.beq_ne hne]
      rfl
    · show ind ((Nat.beq (md B (B * b + s)) (md B (B * c + s)) && Nat.blt (dv B (B * b + s)) (dv B (B * c + s))) && x (B * b + s))
        = ind (Nat.blt b c && x (B * b + s))
      have db := md_unique (n := B) (a := B * b + s) hs rfl
      rw [db.1, db.2, du.1, du.2, LibMod.beq_self, Bool.true_and]
  have eB : gsum (fun j => ind (Nat.beq j (B * c + s) && x j)) (B * k) = ind (x (B * c + s)) := by
    apply Eq.trans (gsum_single _ (B * c + s) (B * k) _ (lt_blk B k c s hs hc))
    · show ind (Nat.beq (B * c + s) (B * c + s) && x (B * c + s)) = _
      rw [LibMod.beq_self, Bool.true_and]
    · intro j _ hne
      show ind (Nat.beq j (B * c + s) && x j) = 0
      rw [LibAccMod2Affine.beq_ne hne]
      rfl
  rw [eA, eB]

theorem md6_3 (C : Nat) (e : Bool) : md 6 (3 * C + ind e) = 3 * md 2 C + ind e := by
  have hr := md_lt (by decide : 0 < 2) C
  apply (md_unique (n := 6) (q := dv 2 C) _ _).1
  · generalize md 2 C = r at hr ⊢
    match r, hr with
    | 0, _ => cases e <;> decide
    | 1, _ => cases e <;> decide
    | r + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 r))
  · have h := spec 2 C
    generalize dv 2 C = q at h ⊢
    generalize md 2 C = r at h ⊢
    generalize ind e = E
    rw [h]
    lib_nat

theorem g4 (r : Nat) (hr : r < 2) (e : Bool) : Nat.beq (3 * r + ind e) 4 = (Nat.beq r 1 && e) := by
  match r, hr with
  | 0, _ => cases e <;> rfl
  | 1, _ => cases e <;> rfl
  | r + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 r))

theorem xs_false : ∀ S, xs (fun _ => false) S = false
  | 0 => rfl
  | S + 1 => by
    show xor (xs (fun _ => false) S) false = false
    rw [xs_false S]; rfl

theorem xs_swap (F : Nat → Nat → Bool) (S : Nat) : ∀ N,
    xs (fun b => xs (fun s => F b s) S) N = xs (fun s => xs (fun b => F b s) N) S
  | 0 => (xs_false S).symm
  | N + 1 => by
    show xor (xs (fun b => xs (fun s => F b s) S) N) (xs (fun s => F N s) S)
      = xs (fun s => xor (xs (fun b => F b s) N) (F N s)) S
    rw [xs_xor, xs_swap F S N]

theorem xs_blt_le (f : Nat → Bool) (c : Nat) : ∀ N, N ≤ c → xs (fun b => Nat.blt b c && f b) N = xs f N
  | 0, _ => rfl
  | N + 1, h => by
    show xor (xs (fun b => Nat.blt b c && f b) N) (Nat.blt N c && f N) = xor (xs f N) (f N)
    rw [xs_blt_le f c N (Nat.le_of_succ_le h), LibAccSignQ.blt_lt (Nat.lt_of_succ_le h), Bool.true_and]

theorem xs_blt (f : Nat → Bool) (c k : Nat) (hc : c ≤ k) : xs (fun b => Nat.blt b c && f b) k = xs f c := by
  obtain ⟨d, hd⟩ := Nat.le.dest hc
  rw [← hd, xs_tail _ c (fun b hb => by
    show (Nat.blt b c && f b) = false
    rw [LibAccPairAbsC.blt_f hb]; rfl), xs_blt_le f c c (Nat.le_refl c)]

theorem rowM_eq (B : Nat) (x : Nat → Bool) (c : Nat) : ∀ N,
    rowM B x c N = xs (fun b => ipB (bvM B x b) (bvM B x c) B) N
  | 0 => rfl
  | N + 1 => by
    show xor (rowM B x c N) _ = xor (xs _ N) _
    rw [rowM_eq B x c N]

theorem and_comm' (a b : Bool) : (a && b) = (b && a) := by cases a <;> cases b <;> rfl

theorem row_pref (B : Nat) (x : Nat → Bool) (c : Nat) :
    rowM B x c c = xs (fun s => x (B * c + s) && xs (fun b => x (B * b + s)) c) B := by
  rw [rowM_eq]
  have e1 : xs (fun b => ipB (bvM B x b) (bvM B x c) B) c
      = xs (fun b => xs (fun s => x (B * b + s) && x (B * c + s)) B) c :=
    xs_congr _ _ c (fun b _ => ip_xs _ _ B)
  rw [e1, xs_swap (fun b s => x (B * b + s) && x (B * c + s)) B c]
  apply xs_congr
  intro s _
  show xs (fun b => x (B * b + s) && x (B * c + s)) c = (x (B * c + s) && xs (fun b => x (B * b + s)) c)
  rw [← xs_and]
  exact xs_congr _ _ c (fun b _ => and_comm' _ _)

/-- **f_k has a depth-2 MOD_6 circuit with B*k gates.** -/
theorem fk_prefix (B k : Nat) (x : Nat → Bool) :
    C2m 6 (B * k) (B * k) (aP B) (fun _ v => ind (Nat.beq v 4)) (fun v => Nat.beq (md 2 v) 1) x = fkM B x k := by
  show Nat.beq (md 2 (md 6 (gsum (fun u => ind (Nat.beq (md 6 (sw (aP B u) x (B * k))) 4)) (B * k)))) 1 = fkM B x k
  rw [md2_md6, md2_par, beq_ind, xs_blocks, fk_xs]
  apply xs_congr
  intro c hc
  rw [row_pref]
  apply xs_congr
  intro s hs
  show Nat.beq (md 6 (sw (aP B (B * c + s)) x (B * k))) 4 = _
  rw [sw_aP B k c s hs hc, md6_3, g4 _ (md_lt (by decide : 0 < 2) _), md2_par, beq_ind,
    xs_blt _ c k (Nat.le_of_lt hc), and_comm']

end LibAccPairPrefix

#print axioms LibAccPairPrefix.tsplit
#print axioms LibAccPairPrefix.sw_aP
#print axioms LibAccPairPrefix.md6_3
#print axioms LibAccPairPrefix.g4
#print axioms LibAccPairPrefix.xs_false
#print axioms LibAccPairPrefix.xs_swap
#print axioms LibAccPairPrefix.xs_blt_le
#print axioms LibAccPairPrefix.xs_blt
#print axioms LibAccPairPrefix.rowM_eq
#print axioms LibAccPairPrefix.and_comm'
#print axioms LibAccPairPrefix.row_pref
#print axioms LibAccPairPrefix.fk_prefix
