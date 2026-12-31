/-
  lib/acc/AccFull1Circ.lean — T46 shared library, P vs NP cell 5' (round 1246, circuit link of the one-full-gate case).
  full1_circ: a depth-2 circuit of standard MOD_6 gates made of one weight-1 gate on all n inputs plus gates G, whose
  top reads the number of gates on modulo 6 and computes the second count bit, has no six positions pairwise read by
  no common gate of G (at an input that is 0 there). Pieces: gfull (a gate is on iff its sum is not 0 mod 6), key,
  cnt_full (the full gate adds gt cs (count)), pb (par (ch2 n) = b2t n), conv2, satX2_hc.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFull1Sem
import lib.acc.AccIndep6Circ
import lib.acc.AccSymFail
namespace LibAccFull1Circ
open LibMod (md md_add_mul md_add_l)
open LibAccXm6W (cntGW gW cntW)
open LibAccSqAdd (setB)
open LibAccB2Walsh (par cntB par_add)
open LibAccE2Polar (e2)
open LibAccFull1Chk (b2t gt)
open LibAccFull1Sem (Sat2 four_pos full1)
open LibAccIndep6Sem (six_pos)
open LibAccIndep6Circ (T F dp md_T PW Zs AI dsOf LtL zs_set ai_set len_dsOf lt_dsOf ai_refl)
open LibAccUncSens (len_setB cnt_set)

theorem t1 : ∀ r, r < 6 → ∀ a, a < 6 → ((r + a) % 6 == 0) = (r == (6 - a) % 6) := by decide

theorem t2 : ∀ t : Nat, t < 6 → (par t || LibAccXm3Par.triB false true true t) = !(t == 0) := by decide

theorem xor_f (b : Bool) : xor b false = b := by cases b <;> rfl

/-- A standard MOD_6 gate value as a function of its sum. -/
theorem gfull (t : Nat) : (par t || LibAccXm3Par.triB false true true t) = !(t % 6 == 0) := by
  have e := LibMod.spec 6 t
  have hr := LibMod.md_lt six_pos t
  rw [LibNatMod.mod_eq_md six_pos]
  generalize md 6 t = r at *
  generalize LibMod.dv 6 t = q at *
  rw [e, show 6 * q + r = r + 6 * q by lib_nat, par_add, LibAccSymFail.par6, xor_f, LibAccSymFail.tri6]
  exact t2 r hr

theorem key (t c0 : Nat) : ((t + c0) % 6 == 0) = (t % 6 == (6 - c0 % 6) % 6) := by
  have h := t1 (md 6 t) (LibMod.md_lt six_pos t) (md 6 c0) (LibMod.md_lt six_pos c0)
  rw [LibNatMod.mod_eq_md six_pos (md 6 t + md 6 c0), ← LibMod.md_add six_pos] at h
  rw [LibNatMod.mod_eq_md six_pos, LibNatMod.mod_eq_md six_pos t, LibNatMod.mod_eq_md six_pos c0]
  exact h

/-- The threshold of the full weight-1 gate (rep n 1, c0) in the form of gt. -/
def csOf (c0 : Nat) : Nat := (6 - c0 % 6) % 6

theorem cs_lt (c0 : Nat) : csOf c0 < 6 := by
  unfold csOf; rw [LibNatMod.mod_eq_md six_pos]; exact LibMod.md_lt six_pos _

theorem cnt_full (n c0 : Nat) (G : List (List Nat × Nat)) (x : List Bool) (hx : x.length = n) :
    cntGW ((List.replicate n 1, c0) :: G) x = cntGW G x + gt (csOf c0) (cntB x) := by
  show cond (gW (List.replicate n 1) c0 x) (cntGW G x + 1) (cntGW G x) = _
  have g : gW (List.replicate n 1) c0 x = !(cntB x % 6 == csOf c0) := by
    unfold gW
    rw [LibAccSymFail.cntW_rep 1 n x hx, Nat.one_mul, gfull, key]
    rfl
  rw [g]
  unfold gt
  cases hb : (cntB x % 6 == csOf c0)
  · rfl
  · rfl

theorem b2t4 (n : Nat) : b2t (n + 4) = b2t n := by
  unfold b2t
  rw [LibNatMod.mod_eq_md four_pos, LibNatMod.mod_eq_md four_pos, show n + 4 = n + 4 * 1 from rfl, md_add_mul four_pos]

theorem pb : ∀ n : Nat, par (LibAccXm6Sep.ch2 n) = b2t n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => by
    rw [b2t4, ← pb n, show n + 4 = n + 2 + 2 from rfl, LibAccTwoStep.par_ch2_two, LibAccTwoStep.par_ch2_two,
      Bool.not_not]

/-- All subsets of ps from y with count c, with the full gate added. -/
def SatX2 (G : List (List Nat × Nat)) (cs : Nat) (ψ : Nat → Bool) : List Nat → List Bool → Nat → Prop
  | [], y, c => ψ (md 6 (cntGW G y + gt cs c)) = b2t c
  | p :: ps, y, c => SatX2 G cs ψ ps (setB y p false) c ∧ SatX2 G cs ψ ps (setB y p true) (c + 1)

theorem conv2 (G : List (List Nat × Nat)) (cs : Nat) (ψ : Nat → Bool) (x0 : List Bool) :
    ∀ (ps : List Nat) (y : List Bool) (v c : Nat), PW G ps → Zs y ps → AI G x0 y ps →
      md 6 v = md 6 (cntGW G y) → SatX2 G cs ψ ps y c → Sat2 cs ψ (dsOf G x0 ps) v c
  | [], y, v, c, _, _, _, hv, h => by
    show ψ (md 6 (v + gt cs c)) = b2t c
    rw [← md_add_l six_pos, hv, md_add_l six_pos]; exact h
  | p :: ps, y, v, c, hp, hz, ha, hv, h => by
    have h0 := h.1
    rw [hz.1] at h0
    refine ⟨conv2 G cs ψ x0 ps y v c hp.2 hz.2 ha.2 hv h0, ?_⟩
    refine conv2 G cs ψ x0 ps (setB y p true) (v + dp G x0 p) (c + 1) hp.2 (zs_set G p true ps y hp.1 hz.2)
      (ai_set G x0 p true y hz.1 ps hp.1 ha.2) ?_ h.2
    have m := md_T G p x0 y ha.1
    unfold T F at m
    rw [hz.1] at m
    rw [m, ← md_add_l six_pos, hv, md_add_l six_pos]

theorem satX2_hc (G : List (List Nat × Nat)) (cs : Nat) (ψ : Nat → Bool) (n : Nat)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW G x + gt cs (cntB x))) = b2t (cntB x)) :
    ∀ (ps : List Nat) (y : List Bool), PW G ps → y.length = n → Zs y ps → LtL n ps → SatX2 G cs ψ ps y (cntB y)
  | [], y, _, hy, _, _ => hc y hy
  | p :: ps, y, hp, hy, hz, hl => by
    refine ⟨?_, ?_⟩
    · rw [hz.1]; exact satX2_hc G cs ψ n hc ps y hp.2 hy hz.2 hl.2
    · have e := cnt_set y p (by rw [hy]; exact hl.1)
      rw [hz.1] at e
      rw [← e]
      exact satX2_hc G cs ψ n hc ps (setB y p true) hp.2 (by rw [len_setB]; exact hy)
        (zs_set G p true ps y hp.1 hz.2) hl.2

/-- **full1_circ.** A depth-2 circuit of standard MOD_6 gates: one weight-1 gate on all n inputs (constant c0)
    plus gates G, with a top reading the number of gates on modulo 6 and computing the second count bit, has no six
    positions below n, pairwise distinct and pairwise read by no common gate of G, at which some input x0 is 0. -/
theorem full1_circ (n c0 : Nat) (G : List (List Nat × Nat)) (ψ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW ((List.replicate n 1, c0) :: G) x)) = e2 x)
    (x0 : List Bool) (hx : x0.length = n) (ps : List Nat) (hl : ps.length = 6) (hp : PW G ps) (hz : Zs x0 ps)
    (hlt : LtL n ps) : False := by
  have hc' : ∀ x : List Bool, x.length = n →
      ψ (md 6 (cntGW G x + gt (csOf c0) (cntB x))) = b2t (cntB x) := fun x h => by
    rw [← cnt_full n c0 G x h, hc x h]; exact pb (cntB x)
  exact full1 (csOf c0) (cs_lt c0) ψ (dsOf G x0 ps) (by rw [len_dsOf]; exact hl) (lt_dsOf G x0 ps) (cntGW G x0)
    (cntB x0) (conv2 G (csOf c0) ψ x0 ps x0 (cntGW G x0) (cntB x0) hp hz (ai_refl G x0 ps) rfl
      (satX2_hc G (csOf c0) ψ n hc' ps x0 hp hx hz hlt))

end LibAccFull1Circ

#print axioms LibAccFull1Circ.t1
#print axioms LibAccFull1Circ.t2
#print axioms LibAccFull1Circ.xor_f
#print axioms LibAccFull1Circ.gfull
#print axioms LibAccFull1Circ.key
#print axioms LibAccFull1Circ.cs_lt
#print axioms LibAccFull1Circ.cnt_full
#print axioms LibAccFull1Circ.b2t4
#print axioms LibAccFull1Circ.pb
#print axioms LibAccFull1Circ.conv2
#print axioms LibAccFull1Circ.satX2_hc
#print axioms LibAccFull1Circ.full1_circ
