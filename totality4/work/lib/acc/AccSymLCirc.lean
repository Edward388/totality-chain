/-
  lib/acc/AccSymLCirc.lean — T46 shared library, P vs NP cell 5' (round 1249, circuit link of the symmetric-large-gate case).
  symL_circ: a depth-2 circuit of standard MOD_6 gates made of any number of symmetric large gates (withL: each
  reads all n inputs with one weight) plus gates G, whose top reads the number of gates on modulo 6 and computes the
  second count bit, has no eleven positions pairwise read by no common gate of G (at an input that is 0 there).
  Pieces: HL (large gates on as a function of the count), HL6 (6-periodic), cnt_withL, conv3, satX3_hc.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymLSem
import lib.acc.AccFull1Circ
namespace LibAccSymLCirc
open LibMod (md md_add_mul md_add_l)
open LibAccXm6W (cntGW gW cntW)
open LibAccSqAdd (setB)
open LibAccB2Walsh (par cntB par_add)
open LibAccE2Polar (e2)
open LibAccFull1Chk (b2t)
open LibAccSymLSem (Sat3 symL)
open LibAccIndep6Sem (six_pos)
open LibAccIndep6Circ (T F dp md_T PW Zs AI dsOf LtL zs_set ai_set len_dsOf lt_dsOf ai_refl)
open LibAccUncSens (len_setB cnt_set)
open LibAccFull1Circ (xor_f pb)

/-- Value of a standard MOD_6 gate with sum t. -/
def gval (t : Nat) : Bool := par t || LibAccXm3Par.triB false true true t

/-- Number of large gates on, for symmetric large gates (weight v on every input, constant c0), at count c. -/
def HL : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (v, c0) :: L, c => HL L c + cond (gval (v * c + c0)) 1 0

/-- The circuit: symmetric large gates on n inputs in front of the gates G. -/
def withL (n : Nat) (G : List (List Nat × Nat)) : List (Nat × Nat) → List (List Nat × Nat)
  | [] => G
  | (v, c0) :: L => (List.replicate n v, c0) :: withL n G L

theorem gval6 (t v : Nat) : gval (t + 6 * v) = gval t := by
  unfold gval; rw [par_add, LibAccSymFail.par6, xor_f, LibAccSymFail.tri6]

theorem HL6 : ∀ (L : List (Nat × Nat)) (c : Nat), HL L (c + 6) = HL L c
  | [], _ => rfl
  | (v, c0) :: L, c => by
    show HL L (c + 6) + cond (gval (v * (c + 6) + c0)) 1 0 = HL L c + cond (gval (v * c + c0)) 1 0
    rw [HL6 L c, show v * (c + 6) + c0 = (v * c + c0) + 6 * v by lib_nat, gval6]

theorem cnt_withL (n : Nat) (G : List (List Nat × Nat)) (x : List Bool) (hx : x.length = n) :
    ∀ L : List (Nat × Nat), cntGW (withL n G L) x = cntGW G x + HL L (cntB x)
  | [] => rfl
  | (v, c0) :: L => by
    show cond (gW (List.replicate n v) c0 x) (cntGW (withL n G L) x + 1) (cntGW (withL n G L) x) =
      cntGW G x + (HL L (cntB x) + cond (gval (v * cntB x + c0)) 1 0)
    have g : gW (List.replicate n v) c0 x = gval (v * cntB x + c0) := by
      unfold gW gval; rw [LibAccSymFail.cntW_rep v n x hx]
    rw [g, cnt_withL n G x hx L]
    cases gval (v * cntB x + c0)
    · show cntGW G x + HL L (cntB x) = cntGW G x + (HL L (cntB x) + 0); rfl
    · show cntGW G x + HL L (cntB x) + 1 = cntGW G x + (HL L (cntB x) + 1); lib_nat

/-- All subsets of ps from y with count c, with the symmetric large gates added. -/
def SatX3 (G : List (List Nat × Nat)) (Lg : List (Nat × Nat)) (ψ : Nat → Bool) : List Nat → List Bool → Nat → Prop
  | [], y, c => ψ (md 6 (cntGW G y + HL Lg c)) = b2t c
  | p :: ps, y, c => SatX3 G Lg ψ ps (setB y p false) c ∧ SatX3 G Lg ψ ps (setB y p true) (c + 1)

theorem conv3 (G : List (List Nat × Nat)) (Lg : List (Nat × Nat)) (ψ : Nat → Bool) (x0 : List Bool) :
    ∀ (ps : List Nat) (y : List Bool) (v c : Nat), PW G ps → Zs y ps → AI G x0 y ps →
      md 6 v = md 6 (cntGW G y) → SatX3 G Lg ψ ps y c → Sat3 (HL Lg) ψ (dsOf G x0 ps) v c
  | [], y, v, c, _, _, _, hv, h => by
    show ψ (md 6 (v + HL Lg c)) = b2t c
    rw [← md_add_l six_pos, hv, md_add_l six_pos]; exact h
  | p :: ps, y, v, c, hp, hz, ha, hv, h => by
    have h0 := h.1
    rw [hz.1] at h0
    refine ⟨conv3 G Lg ψ x0 ps y v c hp.2 hz.2 ha.2 hv h0, ?_⟩
    refine conv3 G Lg ψ x0 ps (setB y p true) (v + dp G x0 p) (c + 1) hp.2 (zs_set G p true ps y hp.1 hz.2)
      (ai_set G x0 p true y hz.1 ps hp.1 ha.2) ?_ h.2
    have m := md_T G p x0 y ha.1
    unfold T F at m
    rw [hz.1] at m
    rw [m, ← md_add_l six_pos, hv, md_add_l six_pos]

theorem satX3_hc (G : List (List Nat × Nat)) (Lg : List (Nat × Nat)) (ψ : Nat → Bool) (n : Nat)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW G x + HL Lg (cntB x))) = b2t (cntB x)) :
    ∀ (ps : List Nat) (y : List Bool), PW G ps → y.length = n → Zs y ps → LtL n ps → SatX3 G Lg ψ ps y (cntB y)
  | [], y, _, hy, _, _ => hc y hy
  | p :: ps, y, hp, hy, hz, hl => by
    refine ⟨?_, ?_⟩
    · rw [hz.1]; exact satX3_hc G Lg ψ n hc ps y hp.2 hy hz.2 hl.2
    · have e := cnt_set y p (by rw [hy]; exact hl.1)
      rw [hz.1] at e
      rw [← e]
      exact satX3_hc G Lg ψ n hc ps (setB y p true) hp.2 (by rw [len_setB]; exact hy)
        (zs_set G p true ps y hp.1 hz.2) hl.2


/-- **symL_circ.** A depth-2 circuit of standard MOD_6 gates made of any number of symmetric large gates (each reads
    all n inputs with one weight) plus gates G, with a top reading the number of gates on modulo 6 and computing the
    second count bit, has no eleven positions below n, pairwise distinct and pairwise read by no common gate of G, at
    which some input x0 is 0. -/
theorem symL_circ (n : Nat) (Lg : List (Nat × Nat)) (G : List (List Nat × Nat)) (ψ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW (withL n G Lg) x)) = e2 x)
    (x0 : List Bool) (hx : x0.length = n) (ps : List Nat) (hl : ps.length = 11) (hp : PW G ps) (hz : Zs x0 ps)
    (hlt : LtL n ps) : False := by
  have hc' : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW G x + HL Lg (cntB x))) = b2t (cntB x) := fun x h => by
    rw [← cnt_withL n G x h, hc x h]; exact pb (cntB x)
  exact symL (HL Lg) (HL6 Lg) ψ (dsOf G x0 ps) (by rw [len_dsOf]; exact hl) (lt_dsOf G x0 ps) (cntGW G x0)
    (cntB x0) (conv3 G Lg ψ x0 ps x0 (cntGW G x0) (cntB x0) hp hz (ai_refl G x0 ps) rfl
      (satX3_hc G Lg ψ n hc' ps x0 hp hx hz hlt))

end LibAccSymLCirc

#print axioms LibAccSymLCirc.gval6
#print axioms LibAccSymLCirc.HL6
#print axioms LibAccSymLCirc.cnt_withL
#print axioms LibAccSymLCirc.conv3
#print axioms LibAccSymLCirc.satX3_hc
#print axioms LibAccSymLCirc.symL_circ
