/-
  lib/acc/AccLowDeg3.lean — T46 shared library, P vs NP cell 5' (round 291, W37 tool (j): low-degree view of the
  mod-3 component). Designed to avoid W44 (no pointwise forcing: the component is described as a polynomial) and
  W39 (no symmetrization). For a bottom gate on the index list S with true count c = Σ_{i∈S} x_i:
  [c ≢ 0 mod 3] ≡ c² (mod 3) (gate3_cong; degree 2), [c odd] ≡ 2·(1 − Π_{i∈S}(1 − 2x_i)) (mod 3) (gate2_cong; degree
  |S|), [c ≢ 0 mod 6] = a + b − ab of the two (gate6_cong; degree |S| + 2). Hence the mod-3 component of a depth-2
  MOD_6 ∘ MOD_{2,3,6} formula with bottom fan-in ≤ K is a ±1-multilinear polynomial of degree ≤ K + 2 modulo 3
  (comp3_deg), the input to degree lower bounds over F_3 (AccFpDeg / smol_lowerFp).
    cntS, sumI, sum_cast, AllLt, dc, cmq, deg_sum, gate3_cong, deg_gate3, prodS, prod_sign, deg_prod, gate2_cong,
    deg_gate2, i3_or, deg_gate6, gval, comp3, GOK, deg_gval, comp3_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpDeg
import lib.acc.AccMod9
import lib.acc.AccMod6Split

namespace LibAccLowDeg3
open LibMod LibAccF3Deg LibAccFpDeg LibAccEwDegOps LibAccMod9

def cntS : List Nat → List Bool → Nat
  | [], _ => 0
  | i :: S, y => cond (projB i y) (cntS S y + 1) (cntS S y)

def sumI : List Nat → List Bool → Int
  | [], _ => 0
  | i :: S, y => sumI S y + i3 (projB i y)

theorem sum_cast (y : List Bool) : ∀ S, sumI S y = ((cntS S y : Nat) : Int)
  | [] => rfl
  | i :: S => by
    show sumI S y + i3 (projB i y) = ((cond (projB i y) (cntS S y + 1) (cntS S y) : Nat) : Int)
    rw [sum_cast y S]
    cases projB i y
    · show ((cntS S y : Nat) : Int) + 0 = ((cntS S y : Nat) : Int); generalize ((cntS S y : Nat) : Int) = a; lib_int
    · rfl

def AllLt (n : Nat) : List Nat → Prop
  | [] => True
  | i :: S => i < n ∧ AllLt n S

theorem dc {p : Int} {ell d e : Nat} {g : List Bool → Int} (h : d = e) (hg : DegTp p ell d g) : DegTp p ell e g :=
  h ▸ hg

theorem cmq {a b : Int} (h : a = b) : CongM (2 * 2 - 1) a b := h ▸ cm_refl _ a

theorem deg_sum (n : Nat) : ∀ S, AllLt n S → DegTp (2 * 2 - 1) n 1 (fun y => sumI S y)
  | [], _ => dc (Nat.zero_add 1) (degTp_mono (degTp_const _ n 0) 1)
  | i :: S, ⟨hi, hS⟩ => degTp_add (deg_sum n S hS) (degTp_var 2 n i hi)

def gate3 (S : List Nat) (y : List Bool) : Int := i3 (nzN (md 3 (cntS S y)))
def gate2 (S : List Nat) (y : List Bool) : Int := i3 (nzN (md 2 (cntS S y)))
def gate6 (S : List Nat) (y : List Bool) : Int := i3 (nzN (md 6 (cntS S y)))

/-- **[c ≢ 0 mod 3] ≡ c² (mod 3).** -/
theorem gate3_cong (S : List Nat) (y : List Bool) : CongM (2 * 2 - 1) (sumI S y * sumI S y) (gate3 S y) := by
  unfold gate3
  rw [sum_cast]
  have s := spec 3 (cntS S y)
  have hr := md_lt (by decide : 0 < 3) (cntS S y)
  generalize cntS S y = c at s hr ⊢
  generalize dv 3 c = a at s
  generalize md 3 c = r at s hr ⊢
  rw [s]
  have e : ((3 * a + r : Nat) : Int) = 3 * (a : Int) + (r : Int) := rfl
  rw [e]
  generalize (a : Int) = A
  match r, hr with
  | 0, _ => exact ⟨3 * A * A, by show (3 * A + 0) * (3 * A + 0) - 0 = (2 * 2 - 1) * (3 * A * A); lib_int⟩
  | 1, _ => exact ⟨3 * A * A + 2 * A, by show (3 * A + 1) * (3 * A + 1) - 1 = (2 * 2 - 1) * (3 * A * A + 2 * A); lib_int⟩
  | 2, _ => exact ⟨3 * A * A + 4 * A + 1, by
      show (3 * A + 2) * (3 * A + 2) - 1 = (2 * 2 - 1) * (3 * A * A + 4 * A + 1); lib_int⟩
  | r + 3, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero r)

theorem deg_gate3 (n : Nat) (S : List Nat) (hS : AllLt n S) : DegTp (2 * 2 - 1) n 2 (gate3 S) :=
  degTp_ext (fun y _ => gate3_cong S y) (degTp_mul (deg_sum n S hS) (deg_sum n S hS))

def prodS : List Nat → List Bool → Int
  | [], _ => 1
  | i :: S, y => prodS S y * (1 - 2 * i3 (projB i y))

/-- Π (1 − 2x_i) = 1 − 2·[c odd]. -/
theorem prod_sign (y : List Bool) : ∀ S, prodS S y = 1 - 2 * gate2 S y
  | [] => rfl
  | i :: S => by
    have ih := prod_sign y S
    show prodS S y * (1 - 2 * i3 (projB i y)) = 1 - 2 * i3 (nzN (md 2 (cond (projB i y) (cntS S y + 1) (cntS S y))))
    rw [ih]
    unfold gate2
    cases projB i y
    · show (1 - 2 * i3 (nzN (md 2 (cntS S y)))) * (1 - 2 * 0) = 1 - 2 * i3 (nzN (md 2 (cntS S y)))
      generalize i3 (nzN (md 2 (cntS S y))) = v; lib_int
    · show (1 - 2 * i3 (nzN (md 2 (cntS S y)))) * (1 - 2 * 1) = 1 - 2 * i3 (nzN (md 2 (cntS S y + 1)))
      have e : md 2 (cntS S y + 1) = md 2 (md 2 (cntS S y) + 1) := (md_add_l (by decide : 0 < 2) (cntS S y) 1).symm
      rw [e]
      have hr := md_lt (by decide : 0 < 2) (cntS S y)
      generalize md 2 (cntS S y) = r at hr
      match r, hr with
      | 0, _ => rfl
      | 1, _ => rfl
      | r + 2, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero r)

theorem deg_prod (n : Nat) : ∀ S, AllLt n S → DegTp (2 * 2 - 1) n S.length (prodS S)
  | [], _ => degTp_const _ n 1
  | i :: S, ⟨hi, hS⟩ => by
    have c1 : DegTp (2 * 2 - 1) n 1 (fun _ => (1 : Int)) := dc (Nat.zero_add 1) (degTp_mono (degTp_const _ n 1) 1)
    have v1 : DegTp (2 * 2 - 1) n 1 (fun y => (-2) * i3 (projB i y)) :=
      dc (Nat.zero_add 1) (degTp_mul (degTp_const _ n (-2)) (degTp_var 2 n i hi))
    have h1 : DegTp (2 * 2 - 1) n 1 (fun y => 1 - 2 * i3 (projB i y)) :=
      degTp_ext (fun y _ => cmq (by generalize i3 (projB i y) = v; lib_int)) (degTp_add c1 v1)
    exact degTp_mul (deg_prod n S hS) h1

/-- **[c odd] ≡ 2(1 − Π(1 − 2x_i)) (mod 3).** -/
theorem gate2_cong (S : List Nat) (y : List Bool) : CongM (2 * 2 - 1) (2 + (-2) * prodS S y) (gate2 S y) := by
  rw [prod_sign]
  generalize gate2 S y = v
  exact ⟨v, by show 2 + -2 * (1 - 2 * v) - v = (2 * 2 - 1) * v; lib_int⟩

theorem deg_gate2 (n : Nat) (S : List Nat) (hS : AllLt n S) : DegTp (2 * 2 - 1) n S.length (gate2 S) := by
  have c2 : DegTp (2 * 2 - 1) n S.length (fun _ => (2 : Int)) :=
    dc (Nat.zero_add _) (degTp_mono (degTp_const _ n 2) S.length)
  have p2 : DegTp (2 * 2 - 1) n S.length (fun y => (-2) * prodS S y) :=
    dc (Nat.zero_add _) (degTp_mul (degTp_const _ n (-2)) (deg_prod n S hS))
  exact degTp_ext (fun y _ => gate2_cong S y) (degTp_add c2 p2)

theorem i3_or (a b : Bool) : i3 (a || b) = i3 a + i3 b + (-1) * (i3 a * i3 b) := by
  cases a <;> cases b <;> rfl

theorem deg_gate6 (n : Nat) (S : List Nat) (hS : AllLt n S) : DegTp (2 * 2 - 1) n (S.length + 2) (gate6 S) := by
  have a : DegTp (2 * 2 - 1) n (S.length + 2) (gate2 S) := degTp_mono (deg_gate2 n S hS) 2
  have b : DegTp (2 * 2 - 1) n (S.length + 2) (gate3 S) :=
    dc (by lib_nat) (degTp_mono (deg_gate3 n S hS) S.length)
  have ab : DegTp (2 * 2 - 1) n (S.length + 2) (fun y => (-1) * (gate2 S y * gate3 S y)) :=
    dc (Nat.zero_add _) (degTp_mul (degTp_const _ n (-1)) (degTp_mul (deg_gate2 n S hS) (deg_gate3 n S hS)))
  refine degTp_ext (fun y _ => cmq ?_) (degTp_add (degTp_add a b) ab)
  show gate2 S y + gate3 S y + (-1) * (gate2 S y * gate3 S y) = i3 (nzN (md 6 (cntS S y)))
  rw [LibAccMod6Split.nz6, i3_or]; rfl

/-- bottom gate by modulus b ∈ {2, 3, 6}. -/
def gval : Nat → List Nat → List Bool → Int
  | 2, S, y => gate2 S y
  | 3, S, y => gate3 S y
  | _, S, y => gate6 S y

/-- the mod-3 component of a depth-2 MOD_6 formula: entries (S, b, c). -/
def comp3 : List (List Nat × Nat × Int) → List Bool → Int
  | [], _ => 0
  | (S, b, c) :: G, y => c * gval b S y + comp3 G y

def GOK (n K : Nat) : List (List Nat × Nat × Int) → Prop
  | [] => True
  | (S, _, _) :: G => AllLt n S ∧ S.length ≤ K ∧ GOK n K G

theorem deg_gval (n K : Nat) (S : List Nat) (hS : AllLt n S) (hK : S.length ≤ K) :
    ∀ b, DegTp (2 * 2 - 1) n (K + 2) (gval b S) := by
  have up : ∀ {d : Nat} {g : List Bool → Int}, d ≤ K + 2 → DegTp (2 * 2 - 1) n d g → DegTp (2 * 2 - 1) n (K + 2) g :=
    fun {d} {g} hd h => match Nat.le.dest hd with
      | ⟨m, hm⟩ => dc hm (degTp_mono h m)
  have h6 : DegTp (2 * 2 - 1) n (K + 2) (gate6 S) := up (Nat.add_le_add_right hK 2) (deg_gate6 n S hS)
  intro b
  match b with
  | 2 => exact up (Nat.le_trans hK (Nat.le_add_right K 2)) (deg_gate2 n S hS)
  | 3 => exact up (Nat.le_add_left 2 K) (deg_gate3 n S hS)
  | 0 => exact h6
  | 1 => exact h6
  | b + 4 => exact h6

/-- **The mod-3 component of a depth-2 MOD_6 ∘ MOD_{2,3,6} formula with bottom fan-in ≤ K has degree ≤ K + 2.** -/
theorem comp3_deg (n K : Nat) : ∀ G, GOK n K G → DegTp (2 * 2 - 1) n (K + 2) (comp3 G)
  | [], _ => dc (Nat.zero_add _) (degTp_mono (degTp_const _ n 0) (K + 2))
  | (S, b, c) :: G, ⟨hS, hK, hG⟩ =>
    degTp_add (dc (Nat.zero_add _) (degTp_mul (degTp_const _ n c) (deg_gval n K S hS hK b))) (comp3_deg n K G hG)

end LibAccLowDeg3

#print axioms LibAccLowDeg3.sum_cast
#print axioms LibAccLowDeg3.dc
#print axioms LibAccLowDeg3.cmq
#print axioms LibAccLowDeg3.deg_sum
#print axioms LibAccLowDeg3.gate3_cong
#print axioms LibAccLowDeg3.deg_gate3
#print axioms LibAccLowDeg3.prod_sign
#print axioms LibAccLowDeg3.deg_prod
#print axioms LibAccLowDeg3.gate2_cong
#print axioms LibAccLowDeg3.deg_gate2
#print axioms LibAccLowDeg3.i3_or
#print axioms LibAccLowDeg3.deg_gate6
#print axioms LibAccLowDeg3.deg_gval
#print axioms LibAccLowDeg3.comp3_deg
