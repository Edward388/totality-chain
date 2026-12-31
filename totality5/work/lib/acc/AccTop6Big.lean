/-
  lib/acc/AccTop6Big.lean — T46 shared library, P vs NP cell 5' (round 677). **Absorbing large gates into the parity.**
  In a depth-2 MOD_6 circuit Cs ++ Cb under a MOD_6 top table computing bit 1 of the count, restrict to labelled
  blocks of three inputs (AccTop6Tri.fill3). If every gate of Cs meets at most one block and every gate of Cb has the
  same weight w_g mod 6 at every labelled position (omega), then Cb contributes a function of the parity of the number
  of blocks switched on (big_sum), and there are fewer than 11 blocks (big_tri). Tools: the position form of the
  gate sum (fm_psum) and its congruence w * count (psum_cong6).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6Tri
namespace LibAccTop6Big
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6G (getB gval tsum)
open LibAccTop6C (fm topsum Gate)
open LibAccTop6OddL (gates_odd)
open LibAccTop6Tri (getN fill3 fill3_len gf0 tl restrict3)
open LibMod (md)

/-- Sum over positions of a 0/1 list of the selected values of f. -/
def psum : List Bool → (Nat → Nat) → Nat
  | [], _ => 0
  | b :: x, f => cond b (f 0) 0 + psum x (fun p => f (p + 1))

theorem psum_congr : ∀ (x : List Bool) (f g : Nat → Nat), (∀ p, f p = g p) → psum x f = psum x g
  | [], _, _, _ => rfl
  | b :: x, f, g, h => by
    show cond b (f 0) 0 + psum x (fun p => f (p + 1)) = cond b (g 0) 0 + psum x (fun p => g (p + 1))
    rw [h 0, psum_congr x _ _ (fun p => h (p + 1))]

theorem psum_zero : ∀ x : List Bool, psum x (fun _ => 0) = 0
  | [] => rfl
  | b :: x => by
    show cond b 0 0 + psum x (fun _ => 0) = 0
    rw [psum_zero x]; cases b <;> rfl

theorem psum_add : ∀ (x : List Bool) (f g : Nat → Nat), psum x (fun p => f p + g p) = psum x f + psum x g
  | [], _, _ => rfl
  | b :: x, f, g => by
    show cond b (f 0 + g 0) 0 + psum x (fun p => f (p + 1) + g (p + 1))
      = cond b (f 0) 0 + psum x (fun p => f (p + 1)) + (cond b (g 0) 0 + psum x (fun p => g (p + 1)))
    rw [psum_add x (fun p => f (p + 1)) (fun p => g (p + 1))]
    cases b
    · show 0 + _ = 0 + _ + (0 + _); lib_nat
    · show f 0 + g 0 + _ = f 0 + _ + (g 0 + _); lib_nat

theorem psum_ind : ∀ (x : List Bool) (q w : Nat), psum x (fun p => cond (Nat.beq q p) w 0) = cond (getB x q) w 0
  | [], _, w => rfl
  | b :: x, 0, w => by
    show cond b (cond (Nat.beq 0 0) w 0) 0 + psum x (fun p => cond (Nat.beq 0 (p + 1)) w 0) = cond b w 0
    rw [psum_congr x (fun p => cond (Nat.beq 0 (p + 1)) w 0) (fun _ => 0) (fun _ => rfl), psum_zero]
    cases b <;> rfl
  | b :: x, q + 1, w => by
    show cond b (cond (Nat.beq (q + 1) 0) w 0) 0 + psum x (fun p => cond (Nat.beq (q + 1) (p + 1)) w 0)
      = cond (getB x q) w 0
    rw [psum_congr x (fun p => cond (Nat.beq (q + 1) (p + 1)) w 0) (fun p => cond (Nat.beq q p) w 0) (fun _ => rfl),
      psum_ind x q w]
    show cond b 0 0 + cond (getB x q) w 0 = cond (getB x q) w 0
    cases b <;> exact Nat.zero_add _

/-- Total weight of position p in the support S. -/
def omega : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | e :: S, p => cond (Nat.beq e.1 p) e.2 0 + omega S p

theorem fm_psum (x : List Bool) : ∀ S : List (Nat × Nat), fm x S = psum x (omega S)
  | [] => (psum_zero x).symm
  | e :: S => by
    show cond (getB x e.1) e.2 0 + fm x S = psum x (fun p => cond (Nat.beq e.1 p) e.2 0 + omega S p)
    rw [psum_add, psum_ind, fm_psum x S]

theorem psum_cong6 (w : Nat) : ∀ (x : List Bool) (f : Nat → Nat), (∀ p, getB x p = true → md 6 (f p) = md 6 w) →
    md 6 (psum x f) = md 6 (w * cnt x)
  | [], _, _ => by show md 6 0 = md 6 (w * 0); rw [Nat.mul_zero]
  | b :: x, f, h => by
    have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
    have ih := psum_cong6 w x (fun p => f (p + 1)) (fun p hp => h (p + 1) hp)
    show md 6 (cond b (f 0) 0 + psum x (fun p => f (p + 1))) = md 6 (w * (cond b 1 0 + cnt x))
    cases hb : b with
    | false =>
      show md 6 (0 + psum x (fun p => f (p + 1))) = md 6 (w * (0 + cnt x))
      rw [Nat.zero_add, Nat.zero_add]; exact ih
    | true =>
      have h0 : md 6 (f 0) = md 6 w := h 0 (by rw [hb]; rfl)
      show md 6 (f 0 + psum x (fun p => f (p + 1))) = md 6 (w * (1 + cnt x))
      rw [← LibMod.md_add_l h6, h0, LibMod.md_add_l h6, ← LibMod.md_add_r h6, ih, LibMod.md_add_r h6]
      rw [show w * (1 + cnt x) = w + w * cnt x by lib_nat]

theorem par3 (w c : Nat) : md 6 (w * (3 * c)) = md 6 (w * (3 * md 2 c)) := by
  have hs := LibMod.spec 2 c
  generalize LibMod.dv 2 c = q at hs
  generalize md 2 c = r at hs ⊢
  rw [hs, show w * (3 * (2 * q + r)) = w * (3 * r) + 6 * (w * q) by lib_nat, LibMod.md_add_mul (Nat.succ_pos 5)]

theorem par3c (c : Nat) : md 2 (3 * c) = md 2 c := by
  rw [show 3 * c = c + 2 * c by lib_nat, LibMod.md_add_mul (Nat.succ_pos 1)]

theorem topsum_app (x : List Bool) : ∀ (A B : List Gate), topsum x (A ++ B) = topsum x A + topsum x B
  | [], B => (Nat.zero_add _).symm
  | g :: A, B => by
    show g.2 (md 6 (fm x g.1)) + topsum x (A ++ B) = g.2 (md 6 (fm x g.1)) + topsum x A + topsum x B
    rw [topsum_app x A B, Nat.add_assoc]

/-- **Large gates of equal weight on the labelled positions add a function of the block parity.** -/
theorem big_sum (L : List Nat) (t : Nat) (hcnt : ∀ z : List Bool, z.length = t → cnt (fill3 L z) = 3 * cnt z) :
    ∀ Cb : List Gate, (∀ g, g ∈ Cb → ∃ w, ∀ p, getN L p ≠ 0 → md 6 (omega g.1 p) = md 6 w) →
    ∃ F : Nat → Nat, ∀ z : List Bool, z.length = t → topsum (fill3 L z) Cb = F (md 2 (cnt z))
  | [], _ => ⟨fun _ => 0, fun _ _ => rfl⟩
  | g :: Cb, hb => by
    obtain ⟨F, hF⟩ := big_sum L t hcnt Cb (fun g' hg' => hb g' (List.Mem.tail _ hg'))
    obtain ⟨w, hw⟩ := hb g (List.Mem.head _)
    refine ⟨fun r => g.2 (md 6 (w * (3 * r))) + F r, fun z hz => ?_⟩
    show g.2 (md 6 (fm (fill3 L z) g.1)) + topsum (fill3 L z) Cb = g.2 (md 6 (w * (3 * md 2 (cnt z)))) + F (md 2 (cnt z))
    have hv : md 6 (fm (fill3 L z) g.1) = md 6 (w * (3 * md 2 (cnt z))) := by
      rw [fm_psum, psum_cong6 w _ _ (fun p hp => hw p (fun h0 => by
        rw [gf0 L z p h0] at hp; exact Bool.noConfusion hp)), hcnt z hz, par3]
    rw [hv, hF z hz]

/-- **Blocks of three inputs with equal large-gate weights: fewer than 11 blocks met by one small gate each.** -/
theorem big_tri (n t : Nat) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (L : List Nat) (hL : L.length = n) (htl : ∀ g, g ∈ Cs → ∃ i, tl L i g.1 = true)
    (hbig : ∀ g, g ∈ Cb → ∃ w, ∀ p, getN L p ≠ 0 → md 6 (omega g.1 p) = md 6 w)
    (hcnt : ∀ z : List Bool, z.length = t → cnt (fill3 L z) = 3 * cnt z) : t < 11 := by
  have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
  obtain ⟨G, hG⟩ := restrict3 L Cs htl
  obtain ⟨F, hF⟩ := big_sum L t hcnt Cb hbig
  apply gates_odd 1 t 0 G (fun a r => h (md 6 (a + F r)))
  intro z hz
  show h (md 6 (md 6 (tsum z G) + F (md 2 (0 + 3 * cnt z)))) = bit1 (0 + 3 * cnt z)
  rw [Nat.zero_add, par3c, LibMod.md_add_l h6, ← hG z, ← hF z hz, ← topsum_app, ← hcnt z hz]
  exact hC (fill3 L z) (by rw [fill3_len, hL])

end LibAccTop6Big

#print axioms LibAccTop6Big.psum
#print axioms LibAccTop6Big.psum_congr
#print axioms LibAccTop6Big.psum_zero
#print axioms LibAccTop6Big.psum_add
#print axioms LibAccTop6Big.psum_ind
#print axioms LibAccTop6Big.omega
#print axioms LibAccTop6Big.fm_psum
#print axioms LibAccTop6Big.psum_cong6
#print axioms LibAccTop6Big.par3
#print axioms LibAccTop6Big.par3c
#print axioms LibAccTop6Big.topsum_app
#print axioms LibAccTop6Big.big_sum
#print axioms LibAccTop6Big.big_tri
