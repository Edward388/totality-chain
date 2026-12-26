/-
  lib/acc/AccF3Gate.lean — T46 shared library, P vs NP cell 5' (round 231, route (ii): Razborov–Smolensky over F_3):
  the gates. A MOD 3 gate of window 5's AF formulas is exact: its residue counter is the number of true children
  modulo 3 (cnt3), so i3 (MOD_3) = i3 (nz3 Σ) and i3 (MOD_3) ≡ (Σ i3 children)² (ev_mod3, mod3_sq). The t-round OR
  approximation orR3 τ v (true iff some round a ∈ τ has Σ_j a_j v_j ≢ 0 mod 3) satisfies
  i3 (orR3 τ v) ≡ 1 − Π_{a ∈ τ} (1 − (a·v)²) (ind_or), never errs on an all-false v and only says true when OR is true
  (orR3_sound); if every child is DegT d, then i3 ∘ orR3 τ is DegT ((d + d)·|τ|) (degT_orR).
    sumI, cnt3, ev_mod3, mod3_sq, dot3, orR3, prodR, ind_or, orR3_sound, AllDegT, degT_eqd, degT_dot, degT_prodR,
    degT_orR, degT_sumV, degT_mod3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF3Deg
import lib.acc.AccEwAF1

namespace LibAccF3Gate
open Found.Pnp815 LibAccModOrQ LibAccYBasis LibAccResid3 LibAccYCoef LibAccSmolCount LibAccF3Deg LibAccEwParity
  LibAccEwOrT

/-- the number of true children as an integer. -/
def sumI (x : Nat → Bool) : AFL → Int
  | .nil => 0
  | .cons f l => i3 (evA x f) + sumI x l

/-- **The MOD 3 counter is the number of true children modulo 3.** -/
theorem cnt3 (x : Nat → Bool) : ∀ l : AFL, cntM x 3 l < 3 ∧ Cong ((cntM x 3 l : Nat) : Int) (sumI x l)
  | .nil => ⟨show 0 < 3 from Nat.zero_lt_succ 2, cong_refl 0⟩
  | .cons f l => by
    have ih := cnt3 x l
    show (match evA x f with | true => wrapM 3 (cntM x 3 l + 1) | false => cntM x 3 l) < 3 ∧
      Cong (((match evA x f with | true => wrapM 3 (cntM x 3 l + 1) | false => cntM x 3 l) : Nat) : Int)
        (i3 (evA x f) + sumI x l)
    generalize evA x f = b
    have ⟨hl, ⟨t, ht⟩⟩ := ih
    generalize cntM x 3 l = c at hl ht
    match b, c, hl with
    | false, c, hl => exact ⟨hl, ⟨t, by rw [← ht]; show (c : Int) - (0 + sumI x l) = (c : Int) - sumI x l; lib_int⟩⟩
    | true, 0, _ => exact ⟨by decide, ⟨t, by rw [← ht]; show ((1 : Nat) : Int) - (1 + sumI x l) = ((0 : Nat) : Int) - sumI x l; show (1 : Int) - (1 + sumI x l) = 0 - sumI x l; lib_int⟩⟩
    | true, 1, _ => exact ⟨by decide, ⟨t, by rw [← ht]; show (2 : Int) - (1 + sumI x l) = 1 - sumI x l; lib_int⟩⟩
    | true, 2, _ => exact ⟨by decide, ⟨t - 1, by
        show (0 : Int) - (1 + sumI x l) = 3 * (t - 1)
        have e : (2 : Int) - sumI x l = 3 * t := ht
        have e2 : (0 : Int) - (1 + sumI x l) = (2 - sumI x l) - 3 := by lib_int
        rw [e2, e]; lib_int⟩⟩
    | true, n + 3, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 n))

/-- **A MOD 3 gate is the nonzero test of the sum.** -/
theorem ev_mod3 (x : Nat → Bool) (l : AFL) : evA x (.modG 3 l) = nz3 (sumI x l) := by
  have ⟨hl, hc⟩ := cnt3 x l
  have hr : r3 (sumI x l) = cntM x 3 l := by
    rw [← r3_eq hc]; exact r3_nat hl
  show (match cntM x 3 l with | 0 => false | _ + 1 => true) = !(Nat.beq (r3 (sumI x l)) 0)
  rw [hr]
  generalize cntM x 3 l = c
  match c with
  | 0 => rfl
  | _ + 1 => rfl

theorem mod3_sq (x : Nat → Bool) (l : AFL) : Cong (sumI x l * sumI x l) (i3 (evA x (.modG 3 l))) := by
  rw [ev_mod3]; exact sq_nz _

/-- a round: Σ_j a_j · i3 (v_j). -/
def dot3 : List Nat → List Bool → Int
  | a :: as, b :: bs => Int.ofNat a * i3 b + dot3 as bs
  | [], _ => 0
  | _ :: _, [] => 0

/-- t rounds of the Razborov–Smolensky OR over F_3. -/
def orR3 : List (List Nat) → List Bool → Bool
  | [], _ => false
  | a :: τ, v => nz3 (dot3 a v) || orR3 τ v

def prodR : List (List Nat) → List Bool → Int
  | [], _ => 1
  | a :: τ, v => (1 - dot3 a v * dot3 a v) * prodR τ v

theorem i3_or (b c : Bool) : i3 (b || c) = 1 - (1 - i3 b) * (1 - i3 c) := by
  cases b <;> cases c <;> rfl

theorem ind_or (v : List Bool) : ∀ τ : List (List Nat), Cong (i3 (orR3 τ v)) (1 - prodR τ v)
  | [] => ⟨0, by show i3 false - (1 - 1) = 3 * 0; rfl⟩
  | a :: τ => by
    show Cong (i3 (nz3 (dot3 a v) || orR3 τ v)) (1 - (1 - dot3 a v * dot3 a v) * prodR τ v)
    rw [i3_or]
    have h1 := cong_symm (sq_nz (dot3 a v))
    have h2 := ind_or v τ
    obtain ⟨s, hs⟩ := h1
    obtain ⟨u, hu⟩ := h2
    generalize i3 (nz3 (dot3 a v)) = A at hs ⊢
    generalize i3 (orR3 τ v) = B at hu ⊢
    generalize dot3 a v * dot3 a v = D at hs ⊢
    generalize prodR τ v = R at hu ⊢
    have eA : A = D + 3 * s := by rw [← hs]; lib_int
    have eB : B = 1 - R + 3 * u := by rw [← hu]; lib_int
    rw [eA, eB]
    exact ⟨s * (R - 3 * u) + (1 - D) * u, by lib_int⟩

theorem dot3_false : ∀ (a : List Nat) (v : List Bool), orL v = false → dot3 a v = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, h => by
    match b, h with
    | false, h =>
      show Int.ofNat a * 0 + dot3 as bs = 0
      rw [dot3_false as bs h]; lib_int

theorem nz3_zero : nz3 0 = false := rfl

/-- **orR3 only says true when OR is true.** -/
theorem orR3_sound (v : List Bool) (h : orL v = false) : ∀ τ, orR3 τ v = false
  | [] => rfl
  | a :: τ => by
    show (nz3 (dot3 a v) || orR3 τ v) = false
    rw [dot3_false a v h, orR3_sound v h τ]; rfl

def AllDegT (ell d : Nat) : List (List Bool → Bool) → Prop
  | [] => True
  | g :: gs => DegT ell d (fun y => i3 (g y)) ∧ AllDegT ell d gs

theorem degT_eqd {ell d d' : Nat} {g : List Bool → Int} (e : d = d') (h : DegT ell d g) : DegT ell d' g := e ▸ h

theorem degT_dot (ell d : Nat) : ∀ (a : List Nat) (gs : List (List Bool → Bool)), AllDegT ell d gs →
    DegT ell d (fun y => dot3 a (vals gs y))
  | [], _, _ => degT_eqd (Nat.zero_add d) (degT_mono (degT_const ell 0) d)
  | _ :: _, [], _ => degT_eqd (Nat.zero_add d) (degT_mono (degT_const ell 0) d)
  | a :: as, g :: gs, h => by
    have h1 := degT_eqd (Nat.zero_add d) (degT_mul (degT_const ell (Int.ofNat a)) h.1)
    exact degT_add h1 (degT_dot ell d as gs h.2)

theorem degT_prodR (ell d : Nat) (gs : List (List Bool → Bool)) (h : AllDegT ell d gs) :
    ∀ τ : List (List Nat), DegT ell ((d + d) * τ.length) (fun y => prodR τ (vals gs y))
  | [] => degT_const ell 1
  | a :: τ => by
    have hd := degT_dot ell d a gs h
    have hsq := degT_mul hd hd
    have h1 : DegT ell (d + d) (fun y => 1 - dot3 a (vals gs y) * dot3 a (vals gs y)) := by
      have hn := degT_eqd (Nat.zero_add (d + d)) (degT_mul (degT_const ell (-1)) hsq)
      have hc := degT_eqd (Nat.zero_add (d + d)) (degT_mono (degT_const ell 1) (d + d))
      exact degT_ext (fun y _ => ⟨0, by
        show 1 + -1 * (dot3 a (vals gs y) * dot3 a (vals gs y)) - (1 - dot3 a (vals gs y) * dot3 a (vals gs y)) = 3 * 0
        generalize dot3 a (vals gs y) = u; lib_int⟩) (degT_add hc hn)
    have hm := degT_mul h1 (degT_prodR ell d gs h τ)
    exact degT_eqd (Nat.add_comm _ _) hm

/-- **The OR approximation has degree (d + d)·t.** -/
theorem degT_orR (ell d : Nat) (gs : List (List Bool → Bool)) (h : AllDegT ell d gs) (τ : List (List Nat)) :
    DegT ell ((d + d) * τ.length) (fun y => i3 (orR3 τ (vals gs y))) := by
  have hp := degT_prodR ell d gs h τ
  have hn := degT_eqd (Nat.zero_add _) (degT_mul (degT_const ell (-1)) hp)
  have hc := degT_eqd (Nat.zero_add _) (degT_mono (degT_const ell 1) ((d + d) * τ.length))
  exact degT_ext (fun y _ => cong_trans ⟨0, by
      show 1 + -1 * prodR τ (vals gs y) - (1 - prodR τ (vals gs y)) = 3 * 0
      generalize prodR τ (vals gs y) = u; lib_int⟩ (cong_symm (ind_or (vals gs y) τ))) (degT_add hc hn)

def sumV : List Bool → Int
  | [] => 0
  | b :: v => i3 b + sumV v

theorem degT_sumV (ell d : Nat) : ∀ gs : List (List Bool → Bool), AllDegT ell d gs →
    DegT ell d (fun y => sumV (vals gs y))
  | [], _ => degT_eqd (Nat.zero_add d) (degT_mono (degT_const ell 0) d)
  | _ :: gs, h => degT_add h.1 (degT_sumV ell d gs h.2)

/-- **The exact MOD 3 gate has degree d + d.** -/
theorem degT_mod3 (ell d : Nat) (gs : List (List Bool → Bool)) (h : AllDegT ell d gs) :
    DegT ell (d + d) (fun y => i3 (nz3 (sumV (vals gs y)))) := by
  have hs := degT_sumV ell d gs h
  exact degT_ext (fun y _ => sq_nz _) (degT_mul hs hs)

end LibAccF3Gate

#print axioms LibAccF3Gate.cnt3
#print axioms LibAccF3Gate.ev_mod3
#print axioms LibAccF3Gate.mod3_sq
#print axioms LibAccF3Gate.i3_or
#print axioms LibAccF3Gate.ind_or
#print axioms LibAccF3Gate.dot3_false
#print axioms LibAccF3Gate.nz3_zero
#print axioms LibAccF3Gate.orR3_sound
#print axioms LibAccF3Gate.degT_eqd
#print axioms LibAccF3Gate.degT_dot
#print axioms LibAccF3Gate.degT_prodR
#print axioms LibAccF3Gate.degT_orR
#print axioms LibAccF3Gate.degT_sumV
#print axioms LibAccF3Gate.degT_mod3
