/-
  lib/acc/AccF2Gates.lean — T46 shared library, P vs NP cell 5' (round 1623, piece (b) of mod3_lower2): the degree
  over F_4 of the Razborov–Smolensky approximation with MOD 2 gates (AccFpAp.apAp 2 τ). In characteristic 2 a
  Boolean value b is read as bf b ∈ {0, 1} ⊆ F_4; then NOT is 1 + b (bf_not), a parity of children is their sum
  (par_add, deg2_mod2), one random round Σ_i a_i v_i mod 2 is linear in the children (deg2_dot) and the OR of the t
  rounds is 1 + Π (1 + round) (bf_or, deg2_orp, degree t · d). By mutual induction the approximation of a formula has
  F_4-degree dg2 t f (deg_app2): 1 for a variable, the children's maximum for a MOD 2 gate, t times it for AND/OR.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpAp
import lib.acc.AccF2Deg

namespace LibAccF2Gates
open Found.Pnp815 LibMod LibAccF4 LibAccF2Deg LibAccRSCount LibAccMod9 LibAccFpOr LibAccFpGates LibAccEwOrT LibAccEwAF2
  LibAccEwDegOps LibAccFpAp LibAccFpGate LibAccEwAF4

/-- parity of a natural number. -/
def par (n : Nat) : Bool := nzN (md 2 n)

theorem md2_val (n : Nat) : md 2 n = 0 ∨ md 2 n = 1 := by
  have h := md_lt (Nat.succ_pos 1) n
  generalize md 2 n = r at h ⊢
  match r, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl
  | r + 2, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero r)

theorem md2_0 : md 2 0 = 0 := md_of_lt (Nat.succ_pos 1) (Nat.succ_pos 1)
theorem md2_1 : md 2 1 = 1 := md_of_lt (Nat.succ_pos 1) (Nat.lt_succ_self 1)
theorem md2_2 : md 2 2 = 0 := by
  have e : (2 : Nat) = 0 + 2 * 1 := rfl
  rw [e, md_add_mul (Nat.succ_pos 1) 0 1, md2_0]

/-- **parity is additive.** -/
theorem par_add (x y : Nat) : par (x + y) = xor (par x) (par y) := by
  have hp : 0 < 2 := Nat.succ_pos 1
  show nzN (md 2 (x + y)) = xor (nzN (md 2 x)) (nzN (md 2 y))
  rw [← md_add_l hp x y, ← md_add_r hp (md 2 x) y]
  match md2_val x, md2_val y with
  | Or.inl hx, Or.inl hy => rw [hx, hy, md2_0]; rfl
  | Or.inl hx, Or.inr hy => rw [hx, hy, md2_1]; rfl
  | Or.inr hx, Or.inl hy => rw [hx, hy, md2_1]; rfl
  | Or.inr hx, Or.inr hy => rw [hx, hy, md2_2]; rfl

theorem par_zero : par 0 = false := by show nzN (md 2 0) = false; rw [md2_0]; rfl

theorem par_cond (b : Bool) (c : Nat) : par (cond b c 0) = (b && par c) := by
  cases b with
  | false => exact par_zero
  | true => rfl

theorem par_b2n (b : Bool) : par (b2n b) = b := by
  cases b with
  | false => exact par_zero
  | true => show nzN (md 2 1) = true; rw [md2_1]; rfl

theorem bf_not (b : Bool) : bf (!b) = add .o (bf b) := by cases b <;> rfl
theorem bf_or (b c : Bool) : bf (b || c) = add .o (mul (add .o (bf b)) (add .o (bf c))) := by
  cases b <;> cases c <;> rfl
theorem bf_and (b c : Bool) : bf (b && c) = mul (bf b) (bf c) := by cases b <;> cases c <;> rfl

theorem projB_gb : ∀ (i : Nat) (y : List Bool), projB i y = gb y i
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i + 1, _ :: y => projB_gb i y

theorem deg2_le {ell d e : Nat} {g : List Bool → F4} (h : Deg2 ell d g) (hde : d ≤ e) : Deg2 ell e g := by
  obtain ⟨n, hn⟩ := Nat.le.dest hde
  rw [← hn]; exact deg2_mono h n

theorem deg2_const' (ell d : Nat) (c : F4) : Deg2 ell d (fun _ => c) := deg2_le (deg2_const ell c) (Nat.zero_le d)

theorem deg2_one_add {ell d : Nat} {f : List Bool → F4} (h : Deg2 ell d f) : Deg2 ell d (fun y => add .o (f y)) :=
  deg2_add (deg2_const' ell d .o) h

/-- every function of the list has F_4-degree at most d. -/
def AllDeg2 (ell d : Nat) : List (List Bool → Bool) → Prop
  | [] => True
  | g :: gs => Deg2 ell d (fun y => bf (g y)) ∧ AllDeg2 ell d gs

theorem all_le (ell d e : Nat) (hde : d ≤ e) : ∀ gs, AllDeg2 ell d gs → AllDeg2 ell e gs
  | [], _ => trivial
  | _ :: gs, h => ⟨deg2_le h.1 hde, all_le ell d e hde gs h.2⟩

/-- **one random round: Σ_i a_i · g_i mod 2 is linear in the children.** -/
theorem deg2_dot (ell d : Nat) : ∀ (gs : List (List Bool → Bool)) (a : List Nat), AllDeg2 ell d gs →
    Deg2 ell d (fun y => bf (par (dotB (vals gs y) a)))
  | [], a, _ => deg2_ext (fun y _ => by show LibAccF4.F4.z = bf (par 0); rw [par_zero]; rfl) (deg2_const' ell d .z)
  | g :: gs, a, h => by
    have h1 : Deg2 ell (d + 0) (fun y => mul (bf (g y)) (bf (par (hd a)))) := deg2_mul h.1 (deg2_const ell _)
    have h2 := deg2_add h1 (deg2_dot ell d gs (tl a) h.2)
    refine deg2_ext (fun y _ => ?_) h2
    show add (mul (bf (g y)) (bf (par (hd a)))) (bf (par (dotB (vals gs y) (tl a)))) =
      bf (par (cond (g y) (hd a) 0 + dotB (vals gs y) (tl a)))
    rw [par_add, bf_xor, par_cond, bf_and]

/-- **the OR of the t rounds has degree t · d.** -/
theorem deg2_orp (ell d : Nat) (gs : List (List Bool → Bool)) (h : AllDeg2 ell d gs) :
    ∀ τ : List (List Nat), Deg2 ell (d * τ.length) (fun y => bf (orRp 2 τ (vals gs y)))
  | [] => deg2_const' ell _ .z
  | a :: τ => by
    have hA := deg2_one_add (deg2_dot ell d gs a h)
    have hB := deg2_one_add (deg2_orp ell d gs h τ)
    have hM := deg2_one_add (deg2_mul hA hB)
    have e : d + d * τ.length = d * (τ.length + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    show Deg2 ell (d * (τ.length + 1)) _
    rw [← e]
    refine deg2_ext (fun y _ => ?_) hM
    show add .o (mul (add .o (bf (par (dotB (vals gs y) a)))) (add .o (bf (orRp 2 τ (vals gs y))))) =
      bf (nzN (md 2 (dotB (vals gs y) a)) || orRp 2 τ (vals gs y))
    rw [bf_or]; rfl

/-- **a MOD 2 gate is the sum of its children.** -/
theorem deg2_mod2 (ell d : Nat) : ∀ gs : List (List Bool → Bool), AllDeg2 ell d gs →
    Deg2 ell d (fun y => bf (par (nT (vals gs y))))
  | [], _ => deg2_ext (fun y _ => by show LibAccF4.F4.z = bf (par 0); rw [par_zero]; rfl) (deg2_const' ell d .z)
  | g :: gs, h => by
    refine deg2_ext (fun y _ => ?_) (deg2_add h.1 (deg2_mod2 ell d gs h.2))
    show add (bf (g y)) (bf (par (nT (vals gs y)))) = bf (par (b2n (g y) + nT (vals gs y)))
    rw [par_add, bf_xor, par_b2n]

/-- negating every child. -/
def notL (gs : List (List Bool → Bool)) : List (List Bool → Bool) := gs.map (fun g y => !(g y))

theorem negV_vals : ∀ (gs : List (List Bool → Bool)) (y : List Bool), negV (vals gs y) = vals (notL gs) y
  | [], _ => rfl
  | g :: gs, y => by
    show (!(g y)) :: negV (vals gs y) = (!(g y)) :: vals (notL gs) y
    rw [negV_vals gs y]

theorem all_not (ell d : Nat) : ∀ gs, AllDeg2 ell d gs → AllDeg2 ell d (notL gs)
  | [], _ => trivial
  | g :: gs, h => ⟨deg2_ext (fun y _ => (bf_not (g y)).symm) (deg2_one_add h.1), all_not ell d gs h.2⟩

mutual
def dg2 (t : Nat) : AF → Nat
  | .var _ => 1
  | .neg f => dg2 t f
  | .andG l => dgL2 t l * t
  | .orG l => dgL2 t l * t
  | .modG _ l => dgL2 t l
def dgL2 (t : Nat) : AFL → Nat
  | .nil => 0
  | .cons f l => Nat.max (dg2 t f) (dgL2 t l)
end


mutual
/-- **F_4-degree of the MOD 2 approximation.** -/
theorem deg_app2 (ell t : Nat) (τ : List (List Nat)) (ht : τ.length = t) : ∀ f : AF,
    Deg2 ell (dg2 t f) (fun y => bf (apAp 2 τ f y))
  | .var i => deg2_ext (fun y _ => by show bf (gb y i) = bf (projB i y); rw [projB_gb]) (deg2_var ell i)
  | .neg f => deg2_ext (fun y _ => (bf_not _).symm) (deg2_one_add (deg_app2 ell t τ ht f))
  | .andG l => by
    have h := deg2_orp ell (dgL2 t l) _ (all_not ell _ _ (deg_apL2 ell t τ ht l)) τ
    rw [ht] at h
    refine deg2_ext (fun y _ => ?_) (deg2_one_add h)
    show add .o (bf (orRp 2 τ (vals (notL (apLp 2 τ l)) y))) = bf (!(orRp 2 τ (negV (vals (apLp 2 τ l) y))))
    rw [bf_not, negV_vals]
  | .orG l => by
    have h := deg2_orp ell (dgL2 t l) _ (deg_apL2 ell t τ ht l) τ
    rw [ht] at h
    exact h
  | .modG _ l => deg2_mod2 ell _ _ (deg_apL2 ell t τ ht l)
theorem deg_apL2 (ell t : Nat) (τ : List (List Nat)) (ht : τ.length = t) : ∀ l : AFL,
    AllDeg2 ell (dgL2 t l) (apLp 2 τ l)
  | .nil => trivial
  | .cons f l => ⟨deg2_le (deg_app2 ell t τ ht f) (max_l _ _),
      all_le ell _ _ (max_r _ _) _ (deg_apL2 ell t τ ht l)⟩
end

end LibAccF2Gates

#print axioms LibAccF2Gates.md2_val
#print axioms LibAccF2Gates.md2_0
#print axioms LibAccF2Gates.md2_1
#print axioms LibAccF2Gates.md2_2
#print axioms LibAccF2Gates.par_add
#print axioms LibAccF2Gates.par_zero
#print axioms LibAccF2Gates.par_cond
#print axioms LibAccF2Gates.par_b2n
#print axioms LibAccF2Gates.bf_not
#print axioms LibAccF2Gates.bf_or
#print axioms LibAccF2Gates.bf_and
#print axioms LibAccF2Gates.projB_gb
#print axioms LibAccF2Gates.deg2_le
#print axioms LibAccF2Gates.deg2_const'
#print axioms LibAccF2Gates.deg2_one_add
#print axioms LibAccF2Gates.all_le
#print axioms LibAccF2Gates.deg2_dot
#print axioms LibAccF2Gates.deg2_orp
#print axioms LibAccF2Gates.deg2_mod2
#print axioms LibAccF2Gates.negV_vals
#print axioms LibAccF2Gates.all_not
#print axioms LibAccF2Gates.deg_app2
#print axioms LibAccF2Gates.deg_apL2
