/-
  T330 piece 2635. found/Pnp2635 -- W53s attack (a), step a4b: period-6 gates as BGF gates.
  A function of period 6 is determined by the residue md 6 (per6). The top test top6 of Pnp2540 and the BGF gate gvF
  of Pnp2497 are exactly md 6 = 0 and md 6 != 0 (top6_md, gv_md). A period-6 gate f applied to a value v is, as a
  count mod 6, the constant K = #{r < 6 : f r} plus 5 copies of the six BGF tests [v != r] for r with f r (gate_id:
  cond (f v) 1 0 + 6 H = K + 5 H, where H counts the r with f r and md 6 (o_r + v) != 0, o_r = 6 - r).
    * per_mul, per6, par6, m36, md6p, top6_md, gv_md, sel6, gate_id.
  CIC dependence: none.
-/
import found.Pnp2633
namespace Found.Pnp2635
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2496 (par m3)

theorem per_mul (h : Nat -> Bool) (hp : forall v, h (v + 6) = h v) : forall q r, h (6 * q + r) = h r
  | 0, r => by rw [Nat.mul_zero, Nat.zero_add]
  | q + 1, r => by
    have e : 6 * (q + 1) + r = (6 * q + r) + 6 := by lib_nat
    rw [e, hp, per_mul h hp q r]

/-- **A period-6 function is determined by the residue.** -/
theorem per6 (h : Nat -> Bool) (hp : forall v, h (v + 6) = h v) (N : Nat) : h N = h (md 6 N) :=
  (congrArg h (LibMod.spec 6 N)).trans (per_mul h hp _ _)

theorem par6 (v : Nat) : par (v + 6) = par v := by
  show (!(!(!(!(!(!(par v))))))) = par v
  cases par v <;> rfl

theorem m36 (v : Nat) : m3 (v + 6) = m3 v := by
  show Found.Pnp2493.addS (Found.Pnp2493.addS (Found.Pnp2493.addS (Found.Pnp2493.addS (Found.Pnp2493.addS
    (Found.Pnp2493.addS (m3 v) .s1) .s1) .s1) .s1) .s1) .s1 = m3 v
  cases m3 v <;> rfl

theorem md6p (v : Nat) : Nat.beq (md 6 (v + 6)) 0 = Nat.beq (md 6 v) 0 := by
  have e : v + 6 = v + 6 * 1 := rfl
  rw [e, LibMod.md_add_mul Found.Pnp2633.h6]

theorem small6 : forall r : Nat, r < 6 -> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | r + 6, h => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))))) (Nat.not_succ_le_zero r)

/-- **The top test is md 6 = 0.** -/
theorem top6_md (N : Nat) : Found.Pnp2540.top6 N = Nat.beq (md 6 N) 0 := by
  rw [per6 Found.Pnp2540.top6 (fun v => by unfold Found.Pnp2540.top6; rw [par6, m36]) N,
    per6 (fun v => Nat.beq (md 6 v) 0) md6p N]
  cases small6 (md 6 N) (LibMod.md_lt Found.Pnp2633.h6 N) with
  | inl e => rw [e]; rfl
  | inr h => cases h with
    | inl e => rw [e]; rfl
    | inr h => cases h with
      | inl e => rw [e]; rfl
      | inr h => cases h with
        | inl e => rw [e]; rfl
        | inr h => cases h with
          | inl e => rw [e]; rfl
          | inr e => rw [e]; rfl

/-- **The BGF gate is md 6 != 0.** -/
theorem gv_md (g : Found.Pnp2497.BGF) (y : Nat -> Bool) :
    Found.Pnp2497.gvF g y = !(Nat.beq (md 6 (g.2 + Found.Pnp2497.cntF y g.1)) 0) := by
  show (par (g.2 + Found.Pnp2497.cntF y g.1) || Found.Pnp2493.nzB (m3 (g.2 + Found.Pnp2497.cntF y g.1))) = _
  generalize g.2 + Found.Pnp2497.cntF y g.1 = N
  rw [per6 (fun v => par v || Found.Pnp2493.nzB (m3 v)) (fun v => by show (par (v + 6) || _) = _; rw [par6, m36]) N,
    per6 (fun v => !(Nat.beq (md 6 v) 0)) (fun v => by show (!(Nat.beq (md 6 (v + 6)) 0)) = _; rw [md6p]) N]
  cases small6 (md 6 N) (LibMod.md_lt Found.Pnp2633.h6 N) with
  | inl e => rw [e]; rfl
  | inr h => cases h with
    | inl e => rw [e]; rfl
    | inr h => cases h with
      | inl e => rw [e]; rfl
      | inr h => cases h with
        | inl e => rw [e]; rfl
        | inr h => cases h with
          | inl e => rw [e]; rfl
          | inr e => rw [e]; rfl

/-- The count of a period-6 gate set S = f restricted to 0..5, and its six tests. -/
def bt (v o : Nat) : Nat := cond (!(Nat.beq (md 6 (o + v)) 0)) 1 0

def Kf (f : Nat -> Bool) : Nat :=
  cond (f 0) 1 0 + cond (f 1) 1 0 + cond (f 2) 1 0 + cond (f 3) 1 0 + cond (f 4) 1 0 + cond (f 5) 1 0

def Hf (f : Nat -> Bool) (v : Nat) : Nat :=
  cond (f 0) (bt v 6) 0 + cond (f 1) (bt v 5) 0 + cond (f 2) (bt v 4) 0 + cond (f 3) (bt v 3) 0 +
    cond (f 4) (bt v 2) 0 + cond (f 5) (bt v 1) 0

theorem sel6 (f : Nat -> Bool) (b0 b1 b2 b3 b4 b5 : Bool) (h0 : f 0 = b0) (h1 : f 1 = b1) (h2 : f 2 = b2) (h3 : f 3 = b3)
    (h4 : f 4 = b4) (h5 : f 5 = b5) : forall v, v < 6 ->
    cond (f v) 1 0 + 6 * Hf f v = Kf f + 5 * Hf f v := by
  intro v hv
  unfold Hf Kf
  rw [h0, h1, h2, h3, h4, h5]
  cases small6 v hv with
  | inl e => rw [e, h0]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | inr h => cases h with
    | inl e => rw [e, h1]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
    | inr h => cases h with
      | inl e => rw [e, h2]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
      | inr h => cases h with
        | inl e => rw [e, h3]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
        | inr h => cases h with
          | inl e => rw [e, h4]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
          | inr e => rw [e, h5]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

/-- **One gate: cond (f v) 1 0 + 6 H = K + 5 H for the residue v.** -/
theorem gate_id (f : Nat -> Bool) (v : Nat) (hv : v < 6) : cond (f v) 1 0 + 6 * Hf f v = Kf f + 5 * Hf f v :=
  sel6 f _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl v hv

end Found.Pnp2635

#print axioms Found.Pnp2635.per_mul
#print axioms Found.Pnp2635.per6
#print axioms Found.Pnp2635.par6
#print axioms Found.Pnp2635.m36
#print axioms Found.Pnp2635.md6p
#print axioms Found.Pnp2635.small6
#print axioms Found.Pnp2635.top6_md
#print axioms Found.Pnp2635.gv_md
#print axioms Found.Pnp2635.sel6
#print axioms Found.Pnp2635.gate_id
