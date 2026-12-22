import lib.acc.AccSignBlk
import lib.acc.AccTopGen
/-
  lib/acc/AccSignMod5.lean — T46 shared library, P vs NP cell 5' (round 347, wall W58: signed blocks, target MOD_5).
  Conditional depth-2 lower bound through signed blocks. Let (D, β, p) be a signed block restriction (AccSignBlk) on n
  bits with G ≥ 4 blocks such that (a) every bottom form gA Gs i is balanced mod 6 on every block (P_g ≡ N_g) and
  (b) the first four blocks have signed size N_g − P_g ≢ 0 (mod 5). Then no general depth-2 MOD_6 formula
  (ComputesGT: bottom gates w · f(Σ a_j x_j mod 6), any top function F) computes MOD_5 on n bits (sign_mod5):
  all gates are constant on the cube (gs_const, sign_kill) while |x| mod 5 takes both a zero and a nonzero value
  (cnt_md; cov_z, cov_nz: the subset sums of four nonzero residues mod 5 cover Z_5, a finite check).
  So the size of such formulas is bounded below by the block budget: every block length L with D5-type blocks
  gives s-gate formulas need n < 4 L (blocks of D5(s) bits; D5(1) = 6, D5(2) = 11 by computation).
    gs_const, sw_lin4, md5_sw_congr, cnt_md, bitm, uM, sw4, S4, findB, findB_spec, cov_z, cov_nz, covZ, covN,
    sign_mod5
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSignMod5
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (embB fibN)
open LibAccGenBlocks (gvG gsG)
open LibAccGenWin (gA)
open LibAccTopGen (ComputesGT)
open LibAccSignBlk (aP aN sign_kill sign_cnt)

abbrev BG := Prod Nat (Prod (Nat → Nat) (Nat → Nat))

theorem gs_const (n : Nat) (x y : Nat → Bool) : ∀ Gs : List BG,
    (∀ i, i < Gs.length → md 6 (sw (gA Gs i) x n) = md 6 (sw (gA Gs i) y n)) → gsG n x Gs = gsG n y Gs
  | [], _ => rfl
  | g :: Gs, h => by
    have h0 : md 6 (sw g.2.1 x n) = md 6 (sw g.2.1 y n) := h 0 (Nat.succ_pos _)
    show g.1 * g.2.2 (md 6 (sw g.2.1 x n)) + gsG n x Gs = g.1 * g.2.2 (md 6 (sw g.2.1 y n)) + gsG n y Gs
    rw [h0, gs_const n x y Gs (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem sw_lin4 (f h : Nat → Nat) (u : Nat → Bool) : ∀ G,
    sw (fun g => f g + 4 * h g) u G = sw f u G + 4 * sw h u G
  | 0 => rfl
  | G + 1 => by
    show sw (fun g => f g + 4 * h g) u G + cond (u G) (f G + 4 * h G) 0
      = sw f u G + cond (u G) (f G) 0 + 4 * (sw h u G + cond (u G) (h G) 0)
    rw [sw_lin4 f h u G]
    generalize sw f u G = A
    generalize sw h u G = C
    cases u G
    · show A + 4 * C + 0 = A + 0 + 4 * (C + 0)
      lib_nat
    · show A + 4 * C + (f G + 4 * h G) = A + f G + 4 * (C + h G)
      lib_nat

theorem md5_sw_congr (f f' : Nat → Nat) (u : Nat → Bool) : ∀ G, (∀ g, g < G → md 5 (f g) = md 5 (f' g)) →
    md 5 (sw f u G) = md 5 (sw f' u G)
  | 0, _ => rfl
  | G + 1, h => by
    show md 5 (sw f u G + cond (u G) (f G) 0) = md 5 (sw f' u G + cond (u G) (f' G) 0)
    rw [md_add (by decide : 0 < 5) (sw f u G), md_add (by decide : 0 < 5) (sw f' u G),
      md5_sw_congr f f' u G (fun g hg => h g (Nat.lt_succ_of_lt hg))]
    cases u G
    · rfl
    · show md 5 (md 5 (sw f' u G) + md 5 (f G)) = md 5 (md 5 (sw f' u G) + md 5 (f' G))
      rw [h G (Nat.lt_succ_self G)]

/-- **The count mod 5 on the signed cube.** -/
theorem cnt_md (D : Nat → Bool) (β : Nat → Nat) (p : Nat → Bool) (n G : Nat)
    (hb : ∀ j, j < n → D j = true → β j < G) (u : Nat → Bool) :
    md 5 (sw (fun _ => 1) (fun j => xor (p j) (embB D β u j)) n)
      = md 5 (md 5 (sw (fun _ => 1) p n) + sw (fun g => md 5 (fibN D β (aN p (fun _ => 1)) n g
          + 4 * fibN D β (aP p (fun _ => 1)) n g)) u G) := by
  have e := sign_cnt D β p n G hb u
  have l := sw_lin4 (fibN D β (aN p (fun _ => 1)) n) (fibN D β (aP p (fun _ => 1)) n) u G
  have c := md5_sw_congr (fun g => fibN D β (aN p (fun _ => 1)) n g + 4 * fibN D β (aP p (fun _ => 1)) n g)
    (fun g => md 5 (fibN D β (aN p (fun _ => 1)) n g + 4 * fibN D β (aP p (fun _ => 1)) n g)) u G
    (fun g _ => (md_md (by decide : 0 < 5) _).symm)
  rw [md_add_l (by decide : 0 < 5), ← md_add_r (by decide : 0 < 5) (sw (fun _ => 1) p n), ← c,
    md_add_r (by decide : 0 < 5), l]
  generalize sw (fun _ => 1) (fun j => xor (p j) (embB D β u j)) n = X at e ⊢
  generalize sw (fibN D β (aP p (fun _ => 1)) n) u G = SP at e ⊢
  generalize sw (fibN D β (aN p (fun _ => 1)) n) u G = SN at e ⊢
  generalize sw (fun _ => 1) p n = Q at e ⊢
  rw [← md_add_mul (by decide : 0 < 5) X SP]
  rw [show Q + (SN + 4 * SP) = X + SP + 4 * SP by rw [e]; lib_nat]
  rw [show X + SP + 4 * SP = X + 5 * SP by lib_nat]

/-- bit i of m. -/
def bitm (m : Nat) : Nat → Bool
  | 0 => Nat.beq (md 2 m) 1
  | i + 1 => bitm (dv 2 m) i

/-- the input on the first four blocks given by the bits of m. -/
def uM (m g : Nat) : Bool := cond (Nat.blt g 4) (bitm m g) false

theorem sw4 (c : Nat → Nat) (m : Nat) : ∀ e, sw c (uM m) (e + 4)
    = cond (bitm m 0) (c 0) 0 + cond (bitm m 1) (c 1) 0 + cond (bitm m 2) (c 2) 0 + cond (bitm m 3) (c 3) 0
  | 0 => by
    show 0 + cond (bitm m 0) (c 0) 0 + cond (bitm m 1) (c 1) 0 + cond (bitm m 2) (c 2) 0 + cond (bitm m 3) (c 3) 0 = _
    rw [Nat.zero_add]
  | e + 1 => by
    show sw c (uM m) (e + 4) + cond false (c (e + 4)) 0 = _
    rw [sw4 c m e]
    rfl

def S4 (m r d0 d1 d2 d3 : Nat) : Nat :=
  r + (cond (bitm m 0) d0 0 + cond (bitm m 1) d1 0 + cond (bitm m 2) d2 0 + cond (bitm m 3) d3 0)

def findB (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | m + 1 => findB f m || f m

theorem findB_spec (f : Nat → Bool) : ∀ n, findB f n = true → ∃ m, m < n ∧ f m = true
  | 0, h => nomatch h
  | n + 1, h => by
    cases q : findB f n
    · have hf : f n = true := by
        have h' : (findB f n || f n) = true := h
        rw [q] at h'
        exact h'
      exact ⟨n, Nat.lt_succ_self n, hf⟩
    · match findB_spec f n q with
      | ⟨m, hm, hfm⟩ => exact ⟨m, Nat.lt_succ_of_lt hm, hfm⟩

theorem cov_z : ∀ r, r < 5 → ∀ a0, a0 < 4 → ∀ a1, a1 < 4 → ∀ a2, a2 < 4 → ∀ a3, a3 < 4 →
    findB (fun m => Nat.beq (md 5 (S4 m r (a0 + 1) (a1 + 1) (a2 + 1) (a3 + 1))) 0) 16 = true := by
  decide

theorem cov_nz : ∀ r, r < 5 → ∀ a0, a0 < 4 → ∀ a1, a1 < 4 → ∀ a2, a2 < 4 → ∀ a3, a3 < 4 →
    findB (fun m => !Nat.beq (md 5 (S4 m r (a0 + 1) (a1 + 1) (a2 + 1) (a3 + 1))) 0) 16 = true := by
  decide

theorem pos_form (d : Nat) (h1 : d ≠ 0) (h2 : d < 5) : ∃ a, a < 4 ∧ d = a + 1 :=
  match d, h1, h2 with
  | 0, h, _ => absurd rfl h
  | a + 1, _, h => ⟨a, Nat.lt_of_succ_lt_succ h, rfl⟩

theorem covZ (r d0 d1 d2 d3 : Nat) (hr : r < 5) (h0 : d0 ≠ 0) (h0' : d0 < 5) (h1 : d1 ≠ 0) (h1' : d1 < 5)
    (h2 : d2 ≠ 0) (h2' : d2 < 5) (h3 : d3 ≠ 0) (h3' : d3 < 5) (b : Bool) :
    ∃ m, m < 16 ∧ (cond b (fun z => !z) (fun z => z)) (Nat.beq (md 5 (S4 m r d0 d1 d2 d3)) 0) = true := by
  match pos_form d0 h0 h0', pos_form d1 h1 h1', pos_form d2 h2 h2', pos_form d3 h3 h3' with
  | ⟨a0, l0, e0⟩, ⟨a1, l1, e1⟩, ⟨a2, l2, e2⟩, ⟨a3, l3, e3⟩ =>
    rw [e0, e1, e2, e3]
    cases b
    · exact findB_spec _ 16 (cov_z r hr a0 l0 a1 l1 a2 l2 a3 l3)
    · exact findB_spec _ 16 (cov_nz r hr a0 l0 a1 l1 a2 l2 a3 l3)

/-- **Signed blocks balanced for every bottom form and of signed size ≢ 0 (mod 5) on four blocks rule out every
  general depth-2 MOD_6 formula for MOD_5.** -/
theorem sign_mod5 (D : Nat → Bool) (β : Nat → Nat) (p : Nat → Bool) (n G : Nat) (hG : 4 ≤ G)
    (hb : ∀ j, j < n → D j = true → β j < G) (Gs : List BG) (F : Nat → Bool) (w0 : Nat) (hc : ComputesGT n F w0 Gs)
    (hk : ∀ i, i < Gs.length → ∀ g, g < G →
      md 6 (fibN D β (aP p (gA Gs i)) n g) = md 6 (fibN D β (aN p (gA Gs i)) n g))
    (hd : ∀ g, g < 4 → md 5 (fibN D β (aN p (fun _ => 1)) n g + 4 * fibN D β (aP p (fun _ => 1)) n g) ≠ 0) :
    False := by
  have hgs : ∀ u, gsG n (fun j => xor (p j) (embB D β u j)) Gs = gsG n p Gs := fun u =>
    gs_const n _ p Gs (fun i hi => sign_kill D β (gA Gs i) p n G hb (hk i hi) u)
  match Nat.le.dest hG with
  | ⟨e, he⟩ =>
    have hG' : G = e + 4 := he.symm.trans (Nat.add_comm 4 e)
    have key : ∀ m, md 5 (sw (fun _ => 1) (fun j => xor (p j) (embB D β (uM m) j)) n)
        = md 5 (S4 m (md 5 (sw (fun _ => 1) p n))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 0 + 4 * fibN D β (aP p (fun _ => 1)) n 0))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 1 + 4 * fibN D β (aP p (fun _ => 1)) n 1))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 2 + 4 * fibN D β (aP p (fun _ => 1)) n 2))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 3 + 4 * fibN D β (aP p (fun _ => 1)) n 3))) := by
      intro m
      rw [cnt_md D β p n G hb (uM m), hG', sw4]
      rfl
    have val : ∀ m, F (md 6 (w0 + gsG n p Gs))
        = Nat.beq (md 5 (S4 m (md 5 (sw (fun _ => 1) p n))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 0 + 4 * fibN D β (aP p (fun _ => 1)) n 0))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 1 + 4 * fibN D β (aP p (fun _ => 1)) n 1))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 2 + 4 * fibN D β (aP p (fun _ => 1)) n 2))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 3 + 4 * fibN D β (aP p (fun _ => 1)) n 3)))) 0 := by
      intro m
      have t := hc (fun j => xor (p j) (embB D β (uM m) j))
      rw [hgs (uM m), key m] at t
      exact t
    have hr := md_lt (by decide : 0 < 5) (sw (fun _ => 1) p n)
    have q0 := hd 0 (by decide)
    have q1 := hd 1 (by decide)
    have q2 := hd 2 (by decide)
    have q3 := hd 3 (by decide)
    have l0 := md_lt (by decide : 0 < 5) (fibN D β (aN p (fun _ => 1)) n 0 + 4 * fibN D β (aP p (fun _ => 1)) n 0)
    have l1 := md_lt (by decide : 0 < 5) (fibN D β (aN p (fun _ => 1)) n 1 + 4 * fibN D β (aP p (fun _ => 1)) n 1)
    have l2 := md_lt (by decide : 0 < 5) (fibN D β (aN p (fun _ => 1)) n 2 + 4 * fibN D β (aP p (fun _ => 1)) n 2)
    have l3 := md_lt (by decide : 0 < 5) (fibN D β (aN p (fun _ => 1)) n 3 + 4 * fibN D β (aP p (fun _ => 1)) n 3)
    generalize md 5 (sw (fun _ => 1) p n) = r at val hr
    generalize md 5 (fibN D β (aN p (fun _ => 1)) n 0 + 4 * fibN D β (aP p (fun _ => 1)) n 0) = d0 at val q0 l0
    generalize md 5 (fibN D β (aN p (fun _ => 1)) n 1 + 4 * fibN D β (aP p (fun _ => 1)) n 1) = d1 at val q1 l1
    generalize md 5 (fibN D β (aN p (fun _ => 1)) n 2 + 4 * fibN D β (aP p (fun _ => 1)) n 2) = d2 at val q2 l2
    generalize md 5 (fibN D β (aN p (fun _ => 1)) n 3 + 4 * fibN D β (aP p (fun _ => 1)) n 3) = d3 at val q3 l3
    match covZ r d0 d1 d2 d3 hr q0 l0 q1 l1 q2 l2 q3 l3 false, covZ r d0 d1 d2 d3 hr q0 l0 q1 l1 q2 l2 q3 l3 true with
    | ⟨m1, _, h1⟩, ⟨m2, _, h2⟩ =>
      have a : Nat.beq (md 5 (S4 m1 r d0 d1 d2 d3)) 0 = true := h1
      have b : (!Nat.beq (md 5 (S4 m2 r d0 d1 d2 d3)) 0) = true := h2
      rw [← val m2, val m1, a] at b
      exact absurd b (by decide)

end LibAccSignMod5

#print axioms LibAccSignMod5.gs_const
#print axioms LibAccSignMod5.sw_lin4
#print axioms LibAccSignMod5.md5_sw_congr
#print axioms LibAccSignMod5.cnt_md
#print axioms LibAccSignMod5.sw4
#print axioms LibAccSignMod5.findB_spec
#print axioms LibAccSignMod5.cov_z
#print axioms LibAccSignMod5.cov_nz
#print axioms LibAccSignMod5.pos_form
#print axioms LibAccSignMod5.covZ
#print axioms LibAccSignMod5.sign_mod5
