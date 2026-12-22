import lib.acc.AccGenBlocks
import lib.acc.AccMixedWin
/-
  lib/acc/AccGenWin.lean — T46 shared library, P vs NP cell 5' (round 324, wall W55). Window blocks for general depth-2
  MOD_6 formulas (AccGenBlocks.ComputesG: bottom gates f(Σ a_j x_j mod 6), arbitrary weights a and gate functions f).
  Truncation (computes_restrictG), the weight vector of gate i (gA), and mixed_winG: if every gate's weights sum to
  ≡ 0 (mod 3) on every window block (h3) and no window block has size ≡ 0 (mod 5) (h0), then 4 (a + b + 6) windows
  give C(a + b + 6, b + i) ≤ (s + 1)^2 + 1.
    gsG_trunc, computes_restrictG, gA, okG3_of, mixed_EG, mixed_winG
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccGenWin
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (ind ch5)
open LibAccBlocks (fibN)
open LibAccCompress (cntA winS fib_md3 fib_md5 beta_lt)
open LibAccMixedWin (trc sw_trunc pfx alvE cls_pig)
open LibAccGenBlocks (gvG gsG ComputesG okG3 blocks_lbG)

theorem gsG_trunc (x : Nat → Bool) (n' n : Nat) (h : n' ≤ n) :
    ∀ Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))), gsG n (trc n' x) Gs = gsG n' x Gs
  | [] => rfl
  | g :: Gs => by
    show g.1 * g.2.2 (md 6 (sw g.2.1 (trc n' x) n)) + gsG n (trc n' x) Gs = g.1 * g.2.2 (md 6 (sw g.2.1 x n')) + gsG n' x Gs
    rw [sw_trunc _ x n' n h, gsG_trunc x n' n h Gs]

/-- **A general formula computing MOD_5 on n bits computes MOD_5 on any n' ≤ n bits.** -/
theorem computes_restrictG (n n' w0 : Nat) (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (h : n' ≤ n)
    (hf : ComputesG n w0 Gs) : ComputesG n' w0 Gs := by
  intro x
  have r := hf (trc n' x)
  show Nat.beq (md 6 (w0 + gsG n' x Gs)) 0 = Nat.beq (md 5 (sw (fun _ => 1) x n')) 0
  rw [← gsG_trunc x n' n h, ← sw_trunc (fun _ => 1) x n' n h]
  exact r

/-- the weight vector of gate i. -/
def gA : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))) → Nat → Nat → Nat
  | [] => fun _ _ => 0
  | g :: Gs => fun i => match i with
    | 0 => g.2.1
    | i + 1 => gA Gs i

theorem okG3_of (D : Nat → Bool) (bm : Nat → Nat) (n m : Nat) :
    ∀ Gs, (∀ i, i < Gs.length → ∀ k, k < m → md 3 (fibN D bm (gA Gs i) n k) = 0) → okG3 D bm n m Gs
  | [], _ => trivial
  | _ :: Gs, h => ⟨h 0 (Nat.succ_pos _), okG3_of D bm n m Gs (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))⟩

theorem mixed_EG (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (L W w0 a b c : Nat) (E : Nat → Bool) (hL : 0 < L)
    (hc1 : 0 < c) (hc2 : c < 5)
    (h3 : ∀ w i, i < Gs.length → md 3 (winS L E (gA Gs i) w) = 0)
    (hm : cntA (alvE L E c) W = a + 2 + b + 4) (hf : ComputesG (L * W) w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) := by
  refine blocks_lbG (fun j => alvE L E c (dv L j) && E j) (fun j => cntA (alvE L E c) (dv L j)) _ a b c w0 Gs ?_ ?_ hc1 hc2 ?_ hf
  · intro j hj hd
    rw [← hm]
    exact beta_lt L hL (alvE L E c) E W j hj hd
  · exact okG3_of _ _ _ _ Gs (fun i hi k _ => fib_md3 _ _ _ _ W (fun w _ => h3 w i hi) k)
  · intro k hk'
    rw [← hm] at hk'
    exact fib_md5 _ _ _ _ W c hc2 (fun w hw => Nat.eq_of_beq_eq_true hw) k hk'

/-- **Window blocks of nonzero size class for general depth-2 MOD_6 formulas.** -/
theorem mixed_winG (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (L W w0 a b : Nat) (E : Nat → Bool) (hL : 0 < L)
    (h3 : ∀ w i, i < Gs.length → md 3 (winS L E (gA Gs i) w) = 0)
    (h0 : ∀ w, md 5 (winS L E (fun _ => 1) w) ≠ 0) (hW : 4 * (a + 2 + b + 4) ≤ W)
    (hf : ComputesG (L * W) w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) :=
  match cls_pig L E h0 W _ hW with
  | ⟨c, hc1, hc2, hT⟩ =>
    match pfx (alvE L E c) W _ hT with
    | ⟨W', hW', hc⟩ =>
      mixed_EG Gs L W' w0 a b c E hL hc1 hc2 h3 hc
        (computes_restrictG (L * W) (L * W') w0 Gs (Nat.mul_le_mul_left L hW') hf)

end LibAccGenWin

#print axioms LibAccGenWin.gsG_trunc
#print axioms LibAccGenWin.computes_restrictG
#print axioms LibAccGenWin.okG3_of
#print axioms LibAccGenWin.mixed_EG
#print axioms LibAccGenWin.mixed_winG
