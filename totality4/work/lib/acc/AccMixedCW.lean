import lib.acc.AccCompress
import lib.acc.AccCW3
/-
  lib/acc/AccMixedCW.lean — T46 shared library, P vs NP cell 5' (round 316, walls W50 / W50a). Chevalley–Warning
  blocks for mixed depth-2 MOD_6 formulas (ComputesM, gates (w, k, S), k ∈ {2, 3, 6}) computing MOD_5 on L·W bits,
  L = 2s + 1, s = number of gates. In each window w (elements L·w + t, t < L) the search of AccCW3 gives x^w ∈ {0,1,2}^L,
  nonzero, with Σ_t [t ∈ S_i] (x^w_t)^2 ≡ 0 (mod 3) for every gate set S_i (cw_fn); the block of window w is
  B_w = {t : x^w_t ≠ 0}, so every gate set meets B_w in a multiple of 3 (win_md3). A window is alive when
  |B_w| ≡ c (mod 5). If c ∈ {1,..,4} and the number of alive windows is a + b + 6, the block restriction gives
  mixed_cw: C(a + b + 6, b + i) ≤ (s + 1)^2 + 1 for some i ∈ {1..4}.
    gS, okK, oX, cwX, cw_fn, sq_md3, cong2, lin_sw, vw, Xw, EE, EE_at, win_md3, alv, okB_of, mixed_cw
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccMixedCW
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (ind ch5)
open LibAccTriple (ComputesM)
open LibAccBlocks (fibN okB blocks_lb)
open LibAccCompress (cntA winS fib_md3 fib_md5 beta_lt)
open LibAccCW1 (sumAll sumAll_congr)
open LibAccCW2 (linV cw_sum)
open LibAccCW3 (srchNZ ind1 allB nz_some nz_none sumAll_md poly_md allB_zero allB_spec polyI_ext Box)

/-- the gate set of gate i. -/
def gS : List (Prod Nat (Prod Nat (Nat → Bool))) → Nat → Nat → Bool
  | [] => fun _ _ => false
  | g :: Gs => fun i => match i with
    | 0 => g.2.2
    | i + 1 => gS Gs i

def okK : List (Prod Nat (Prod Nat (Nat → Bool))) → Prop
  | [] => True
  | g :: Gs => (g.2.1 = 2 ∨ g.2.1 = 3 ∨ g.2.1 = 6) ∧ okK Gs

def oX : Option (Nat → Nat) → Nat → Nat
  | some x => x
  | none => fun _ => 0

/-- the Chevalley–Warning point found by search. -/
def cwX (v : Nat → Nat → Nat) (N r : Nat) : Nat → Nat := oX (srchNZ N (ind1 v N r))

theorem cw_fn (v : Nat → Nat → Nat) (N r : Nat) (h : 2 * r < N) :
    Box (cwX v N r) ∧ (∃ j, j < N ∧ cwX v N r j ≠ 0) ∧ ∀ i, i < r → md 3 (linV (v i) (cwX v N r) N) = 0 := by
  have key : ∀ o, srchNZ N (ind1 v N r) = o →
      Box (oX o) ∧ (∃ j, j < N ∧ oX o j ≠ 0) ∧ ∀ i, i < r → md 3 (linV (v i) (oX o) N) = 0 := by
    intro o ho
    cases o with
    | some x =>
      match nz_some N _ x ho with
      | ⟨r1, r2, r3⟩ =>
        refine ⟨r2, r3, allB_spec v N x r ?_⟩
        cases ha : allB v N x r
        · exact absurd (show ind1 v N r x = 0 by show cond (allB v N x r) 1 0 = 0; rw [ha]; rfl) r1
        · rfl
    | none =>
      have e := nz_none N (ind1 v N r) (fun x y e => by show cond _ 1 0 = cond _ 1 0; rw [polyI_ext v N x y e r]) ho
      have c := cw_sum v N r h
      rw [sumAll_md, sumAll_congr N (fun x => md 3 (LibAccCW2.polyV v N x r)) (ind1 v N r) (fun x => poly_md v N x r), e] at c
      have z : ind1 v N r (fun _ => 0) = 1 := by show cond (allB v N (fun _ => 0) r) 1 0 = 1; rw [allB_zero]; rfl
      rw [z] at c
      exact absurd c (by decide)
  exact key _ rfl

theorem sq_md3 (c u : Nat) (hu : u ≤ 2) : md 3 (c * (u * u)) = md 3 (cond (!Nat.beq u 0) c 0) := by
  match u, hu with
  | 0, _ => rfl
  | 1, _ => rw [Nat.mul_one]; rfl
  | 2, _ =>
    show md 3 (c * (2 * 2)) = md 3 c
    rw [show c * (2 * 2) = c + 3 * c by lib_nat, md_add_mul (by decide : 0 < 3)]
  | k + 3, h => exact absurd (Nat.lt_succ_of_le h) (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 3 < 0 + 3 from e)))

theorem cong2 (a b a' b' : Nat) (ha : md 3 a = md 3 a') (hb : md 3 b = md 3 b') : md 3 (a + b) = md 3 (a' + b') := by
  rw [md_add (by decide : 0 < 3) a b, ha, hb, ← md_add (by decide : 0 < 3) a' b']

theorem lin_sw (c : Nat → Nat) (x : Nat → Nat) (hx : Box x) :
    ∀ N, md 3 (linV c x N) = md 3 (sw c (fun t => !Nat.beq (x t) 0) N)
  | 0 => rfl
  | N + 1 => by
    show md 3 (c N * (x N * x N) + linV c x N) = md 3 (sw c (fun t => !Nat.beq (x t) 0) N + cond (!Nat.beq (x N) 0) (c N) 0)
    rw [Nat.add_comm (sw c _ N)]
    exact cong2 _ _ _ _ (sq_md3 (c N) (x N) (hx N)) (lin_sw c x hx N)

/-- the vectors of window w: v i t = [L·w + t ∈ S_i]. -/
def vw (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (L w : Nat) (i t : Nat) : Nat := ind (gS Gs i) (L * w + t)

def Xw (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (w : Nat) : Nat → Nat :=
  cwX (vw Gs (2 * Gs.length + 1) w) (2 * Gs.length + 1) Gs.length

/-- the selected elements: E (L·w + t) = [x^w_t ≠ 0]. -/
def EE (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (j : Nat) : Bool :=
  !Nat.beq (Xw Gs (dv (2 * Gs.length + 1) j) (md (2 * Gs.length + 1) j)) 0

theorem EE_at (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (w t : Nat) (ht : t < 2 * Gs.length + 1) :
    EE Gs ((2 * Gs.length + 1) * w + t) = !Nat.beq (Xw Gs w t) 0 := by
  show (!Nat.beq (Xw Gs (dv (2 * Gs.length + 1) ((2 * Gs.length + 1) * w + t)) (md (2 * Gs.length + 1) ((2 * Gs.length + 1) * w + t))) 0) = _
  rw [(md_unique ht rfl).1, (md_unique ht rfl).2]

/-- **Every gate set meets every window block in a multiple of 3.** -/
theorem win_md3 (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (w i : Nat) (hi : i < Gs.length) :
    md 3 (winS (2 * Gs.length + 1) (EE Gs) (ind (gS Gs i)) w) = 0 := by
  have r := cw_fn (vw Gs (2 * Gs.length + 1) w) (2 * Gs.length + 1) Gs.length (Nat.lt_succ_self _)
  have e := (r.2.2 i hi)
  rw [lin_sw _ _ r.1] at e
  show md 3 (sw (fun t => ind (gS Gs i) ((2 * Gs.length + 1) * w + t)) (fun t => EE Gs ((2 * Gs.length + 1) * w + t)) (2 * Gs.length + 1)) = 0
  rw [LibAccMod2Affine.sw_congr _ (fun t => EE Gs ((2 * Gs.length + 1) * w + t)) (fun t => !Nat.beq (Xw Gs w t) 0) _
    (fun t ht => EE_at Gs w t ht)]
  exact e

def alv (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (c w : Nat) : Bool :=
  Nat.beq (md 5 (winS (2 * Gs.length + 1) (EE Gs) (fun _ => 1) w)) c

theorem okB_of (D : Nat → Bool) (β : Nat → Nat) (n m : Nat) (Q : (Nat → Bool) → Prop)
    (hQ : ∀ S, Q S → ∀ k, k < m → md 3 (fibN D β (ind S) n k) = 0) :
    ∀ Gs, okK Gs → (∀ i, i < Gs.length → Q (gS Gs i)) → okB D β n m Gs
  | [], _, _ => trivial
  | g :: Gs, ⟨hk, hs⟩, hq => by
    refine ⟨?_, okB_of D β n m Q hQ Gs hs (fun i hi => hq (i + 1) (Nat.succ_lt_succ hi))⟩
    match hk with
    | Or.inl e => exact Or.inl e
    | Or.inr (Or.inl e) => exact Or.inr ⟨Or.inl e, hQ g.2.2 (hq 0 (Nat.succ_pos _))⟩
    | Or.inr (Or.inr e) => exact Or.inr ⟨Or.inr e, hQ g.2.2 (hq 0 (Nat.succ_pos _))⟩

/-- **Mixed lower bound from Chevalley–Warning blocks: if a + b + 6 windows have block size ≡ c ≢ 0 (mod 5),
  then C(a + b + 6, b + i) ≤ (s + 1)^2 + 1 for some i ∈ {1..4}.** -/
theorem mixed_cw (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (W w0 a b c : Nat) (hc1 : 0 < c) (hc2 : c < 5)
    (hk : okK Gs) (hm : cntA (alv Gs c) W = a + 2 + b + 4)
    (hf : ComputesM ((2 * Gs.length + 1) * W) w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) := by
  refine blocks_lb (fun j => alv Gs c (dv (2 * Gs.length + 1) j) && EE Gs j)
    (fun j => cntA (alv Gs c) (dv (2 * Gs.length + 1) j)) _ a b c w0 Gs ?_ ?_ hc1 hc2 ?_ hf
  · intro j hj hd
    rw [← hm]
    exact beta_lt (2 * Gs.length + 1) (Nat.succ_pos _) (alv Gs c) (EE Gs) W j hj hd
  · exact okB_of _ _ _ _ (fun S => ∀ w, md 3 (winS (2 * Gs.length + 1) (EE Gs) (ind S) w) = 0)
      (fun S hS k _ => fib_md3 _ _ _ _ W (fun w _ => hS w) k) Gs hk (fun i hi w => win_md3 Gs w i hi)
  · intro k hk'
    rw [← hm] at hk'
    exact fib_md5 _ _ _ _ W c hc2 (fun w hw => Nat.eq_of_beq_eq_true hw) k hk'

end LibAccMixedCW

#print axioms LibAccMixedCW.cw_fn
#print axioms LibAccMixedCW.sq_md3
#print axioms LibAccMixedCW.cong2
#print axioms LibAccMixedCW.lin_sw
#print axioms LibAccMixedCW.EE_at
#print axioms LibAccMixedCW.win_md3
#print axioms LibAccMixedCW.okB_of
#print axioms LibAccMixedCW.mixed_cw
