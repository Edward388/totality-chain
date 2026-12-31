/-
  lib/acc/AccTop6L.lean — T46 shared library, P vs NP cell 5' (round 655). **Free inputs with arbitrary weights.**
  For any list D of weights (one per free input), if a table h satisfies h((base + sum_v D_v z_v) mod 6) =
  bit1 (cnt0 + |z|) for every 0/1 vector z, then D has fewer than 10 entries (top6_list). Realizability of every
  residue-count choice by an actual 0/1 vector (real6) reduces this to AccTop6.top6_ten.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6
import lib.acc.AccZ3Orth
namespace LibAccTop6L
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccZ3Orth (upd bself bne)
open LibAccTop6 (tot ws top6_ten)
open LibMod (md)

def S6 (k : Nat → Nat) : Nat := k 0 + k 1 + k 2 + k 3 + k 4 + k 5
def W6 (k : Nat → Nat) : Nat := k 1 + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * k 5

/-- Number of weights in class i mod 6. -/
def cl : List Nat → Nat → Nat
  | [], _ => 0
  | d :: D, i => cond (Nat.beq (md 6 d) i) 1 0 + cl D i

/-- Weighted sum of the switched-on inputs. -/
def wz : List Nat → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | d :: D, b :: z => cond b d 0 + wz D z

theorem upd_ne (k : Nat → Nat) (j m i : Nat) (h : i ≠ j) : upd k j m i = k i := by
  show cond (Nat.beq i j) m (k i) = k i
  rw [bne i j h]; rfl

theorem upd_sums (k : Nat → Nat) (j m : Nat) (hj : j < 6) (h : k j = m + 1) :
    S6 k = S6 (upd k j m) + 1 ∧ W6 k = W6 (upd k j m) + j := by
  match j, hj with
  | 0, _ =>
    show k 0 + k 1 + k 2 + k 3 + k 4 + k 5 = (m + k 1 + k 2 + k 3 + k 4 + k 5) + 1 ∧
      k 1 + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * k 5 = (k 1 + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * k 5) + 0
    rw [h]; exact ⟨by lib_nat, rfl⟩
  | 1, _ =>
    show k 0 + k 1 + k 2 + k 3 + k 4 + k 5 = (k 0 + m + k 2 + k 3 + k 4 + k 5) + 1 ∧
      k 1 + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * k 5 = (m + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * k 5) + 1
    rw [h]; exact ⟨by lib_nat, by lib_nat⟩
  | 2, _ =>
    show k 0 + k 1 + k 2 + k 3 + k 4 + k 5 = (k 0 + k 1 + m + k 3 + k 4 + k 5) + 1 ∧
      k 1 + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * k 5 = (k 1 + 2 * m + 3 * k 3 + 4 * k 4 + 5 * k 5) + 2
    rw [h]; exact ⟨by lib_nat, by lib_nat⟩
  | 3, _ =>
    show k 0 + k 1 + k 2 + k 3 + k 4 + k 5 = (k 0 + k 1 + k 2 + m + k 4 + k 5) + 1 ∧
      k 1 + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * k 5 = (k 1 + 2 * k 2 + 3 * m + 4 * k 4 + 5 * k 5) + 3
    rw [h]; exact ⟨by lib_nat, by lib_nat⟩
  | 4, _ =>
    show k 0 + k 1 + k 2 + k 3 + k 4 + k 5 = (k 0 + k 1 + k 2 + k 3 + m + k 5) + 1 ∧
      k 1 + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * k 5 = (k 1 + 2 * k 2 + 3 * k 3 + 4 * m + 5 * k 5) + 4
    rw [h]; exact ⟨by lib_nat, by lib_nat⟩
  | 5, _ =>
    show k 0 + k 1 + k 2 + k 3 + k 4 + k 5 = (k 0 + k 1 + k 2 + k 3 + k 4 + m) + 1 ∧
      k 1 + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * k 5 = (k 1 + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * m) + 5
    rw [h]; exact ⟨by lib_nat, by lib_nat⟩
  | q + 6, h6 => exact absurd h6 (Nat.not_lt_of_le (Nat.le_add_left 6 q))

theorem zero_sums (k : Nat → Nat) (h : ∀ i, i < 6 → k i ≤ 0) : S6 k = 0 ∧ W6 k = 0 := by
  have z : ∀ i, i < 6 → k i = 0 := fun i hi => Nat.le_antisymm (h i hi) (Nat.zero_le _)
  show k 0 + k 1 + k 2 + k 3 + k 4 + k 5 = 0 ∧ k 1 + 2 * k 2 + 3 * k 3 + 4 * k 4 + 5 * k 5 = 0
  rw [z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide), z 4 (by decide), z 5 (by decide)]
  exact ⟨rfl, rfl⟩

/-- **Every residue-count choice is realized by a 0/1 vector.** -/
theorem real6 : ∀ (D : List Nat) (k : Nat → Nat), (∀ i, i < 6 → k i ≤ cl D i) →
    ∃ z : List Bool, z.length = D.length ∧ md 6 (wz D z) = md 6 (W6 k) ∧ cnt z = S6 k
  | [], k, hk => by
    obtain ⟨h1, h2⟩ := zero_sums k hk
    exact ⟨[], rfl, by rw [h2]; rfl, by rw [h1]; rfl⟩
  | d :: D, k, hk => by
    have hj : md 6 d < 6 := LibMod.md_lt (Nat.succ_pos 5) d
    have hcl : ∀ i, cl (d :: D) i = cond (Nat.beq (md 6 d) i) 1 0 + cl D i := fun i => rfl
    cases hkj : k (md 6 d) with
    | zero =>
      have hk' : ∀ i, i < 6 → k i ≤ cl D i := by
        intro i hi
        cases Nat.decEq i (md 6 d) with
        | isTrue e => rw [e, hkj]; exact Nat.zero_le _
        | isFalse ne =>
          have := hk i hi
          rw [hcl, bne (md 6 d) i (fun e => ne e.symm)] at this
          show k i ≤ cl D i
          have e0 : cond false 1 0 + cl D i = cl D i := Nat.zero_add _
          rw [e0] at this; exact this
      obtain ⟨z, hzl, hzw, hzc⟩ := real6 D k hk'
      refine ⟨false :: z, by rw [List.length_cons, List.length_cons, hzl], ?_, ?_⟩
      · show md 6 (0 + wz D z) = md 6 (W6 k); rw [Nat.zero_add]; exact hzw
      · show 0 + cnt z = S6 k; rw [Nat.zero_add]; exact hzc
    | succ m =>
      have hk' : ∀ i, i < 6 → upd k (md 6 d) m i ≤ cl D i := by
        intro i hi
        cases Nat.decEq i (md 6 d) with
        | isTrue e =>
          rw [e, LibAccZ3Orth.upd_self]
          have := hk (md 6 d) hj
          rw [hkj, hcl, bself] at this
          have e1 : cond true 1 0 + cl D (md 6 d) = cl D (md 6 d) + 1 := Nat.add_comm _ _
          rw [e1] at this
          exact Nat.le_of_succ_le_succ this
        | isFalse ne =>
          rw [upd_ne k (md 6 d) m i ne]
          have := hk i hi
          rw [hcl, bne (md 6 d) i (fun e => ne e.symm)] at this
          have e0 : cond false 1 0 + cl D i = cl D i := Nat.zero_add _
          rw [e0] at this; exact this
      obtain ⟨z, hzl, hzw, hzc⟩ := real6 D (upd k (md 6 d) m) hk'
      obtain ⟨hs, hw⟩ := upd_sums k (md 6 d) m hj hkj
      refine ⟨true :: z, by rw [List.length_cons, List.length_cons, hzl], ?_, ?_⟩
      · show md 6 (d + wz D z) = md 6 (W6 k)
        have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
        rw [hw, ← LibMod.md_add_l h6 d, ← LibMod.md_add_r h6 (md 6 d), hzw, LibMod.md_add_r h6, Nat.add_comm]
      · show 1 + cnt z = S6 k
        rw [hzc, hs, Nat.add_comm]

theorem cl_tot : ∀ D : List Nat, tot (cl D 0) (cl D 1) (cl D 2) (cl D 3) (cl D 4) (cl D 5) = D.length
  | [] => rfl
  | d :: D => by
    have ih := cl_tot D
    have hj : md 6 d < 6 := LibMod.md_lt (Nat.succ_pos 5) d
    show cond (Nat.beq (md 6 d) 0) 1 0 + cl D 0 + (cond (Nat.beq (md 6 d) 1) 1 0 + cl D 1)
      + (cond (Nat.beq (md 6 d) 2) 1 0 + cl D 2) + (cond (Nat.beq (md 6 d) 3) 1 0 + cl D 3)
      + (cond (Nat.beq (md 6 d) 4) 1 0 + cl D 4) + (cond (Nat.beq (md 6 d) 5) 1 0 + cl D 5) = D.length + 1
    rw [← ih]
    unfold tot
    generalize md 6 d = j at hj ⊢
    generalize cl D 0 = a0; generalize cl D 1 = a1; generalize cl D 2 = a2
    generalize cl D 3 = a3; generalize cl D 4 = a4; generalize cl D 5 = a5
    match j, hj with
    | 0, _ => show 1 + a0 + (0 + a1) + (0 + a2) + (0 + a3) + (0 + a4) + (0 + a5) = _; lib_nat
    | 1, _ => show 0 + a0 + (1 + a1) + (0 + a2) + (0 + a3) + (0 + a4) + (0 + a5) = _; lib_nat
    | 2, _ => show 0 + a0 + (0 + a1) + (1 + a2) + (0 + a3) + (0 + a4) + (0 + a5) = _; lib_nat
    | 3, _ => show 0 + a0 + (0 + a1) + (0 + a2) + (1 + a3) + (0 + a4) + (0 + a5) = _; lib_nat
    | 4, _ => show 0 + a0 + (0 + a1) + (0 + a2) + (0 + a3) + (1 + a4) + (0 + a5) = _; lib_nat
    | 5, _ => show 0 + a0 + (0 + a1) + (0 + a2) + (0 + a3) + (0 + a4) + (1 + a5) = _; lib_nat
    | q + 6, h6 => exact absurd h6 (Nat.not_lt_of_le (Nat.le_add_left 6 q))

def kf (k0 k1 k2 k3 k4 k5 : Nat) : Nat → Nat
  | 0 => k0
  | 1 => k1
  | 2 => k2
  | 3 => k3
  | 4 => k4
  | 5 => k5
  | _ + 6 => 0

/-- **Fewer than ten free inputs can feed a MOD_6 top table that follows the second count bit.** -/
theorem top6_list (D : List Nat) (base cnt0 : Nat) (h : Nat → Bool)
    (H : ∀ z : List Bool, z.length = D.length → h (md 6 (base + wz D z)) = bit1 (cnt0 + cnt z)) :
    D.length < 10 := by
  rw [← cl_tot D]
  apply top6_ten _ _ _ _ _ _ base cnt0 h
  intro k0 k1 k2 k3 k4 k5 h0 h1 h2 h3 h4 h5
  have hk : ∀ i, i < 6 → kf k0 k1 k2 k3 k4 k5 i ≤ cl D i := by
    intro i hi
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5
    | q + 6, h6 => exact absurd h6 (Nat.not_lt_of_le (Nat.le_add_left 6 q))
  obtain ⟨z, hzl, hzw, hzc⟩ := real6 D _ hk
  have e := H z hzl
  have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
  rw [← LibMod.md_add_r h6 base, hzw, LibMod.md_add_r h6, hzc] at e
  exact e

end LibAccTop6L

#print axioms LibAccTop6L.S6
#print axioms LibAccTop6L.W6
#print axioms LibAccTop6L.cl
#print axioms LibAccTop6L.wz
#print axioms LibAccTop6L.upd_ne
#print axioms LibAccTop6L.upd_sums
#print axioms LibAccTop6L.zero_sums
#print axioms LibAccTop6L.real6
#print axioms LibAccTop6L.cl_tot
#print axioms LibAccTop6L.kf
#print axioms LibAccTop6L.top6_list
