/-
  lib/acc/AccTop6G.lean — T46 shared library, P vs NP cell 5' (round 656). **Depth-2 MOD_6 circuits whose bottom
  gates each see at most one of the free inputs.** After fixing all other inputs, a bottom gate that reads at most
  one free input v (its pin) takes value b when z_v = 1 and a when z_v = 0 (a gate with pin outside the free inputs
  is constant a). If a MOD_6 top table of the sum of these gate values follows bit 1 of the input count on all
  0/1 settings of t free inputs, then t < 10 (top6_gates). The top sum is, mod 6, the constant sum of the a's plus
  a weighted sum of the free inputs (tsum_eq), so AccTop6L.top6_list applies. Consequence: in such a circuit no
  ten inputs are pairwise gate-disjoint.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6L
namespace LibAccTop6G
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6L (wz top6_list)
open LibMod (md)

def getB : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: z, v + 1 => getB z v

def addAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | d :: D, 0, e => (d + e) :: D
  | d :: D, v + 1, e => d :: addAt D v e

theorem addAt_len : ∀ (D : List Nat) (v e : Nat), (addAt D v e).length = D.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: D, v + 1, e => by
    show (addAt D v e).length + 1 = D.length + 1
    rw [addAt_len D v e]

theorem wz_add : ∀ (D : List Nat) (z : List Bool) (v e : Nat), z.length = D.length →
    wz (addAt D v e) z = wz D z + cond (getB z v) e 0
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | d :: D, b :: z, 0, e, _ => by
    show cond b (d + e) 0 + wz D z = cond b d 0 + wz D z + cond b e 0
    cases b
    · show 0 + wz D z = 0 + wz D z + 0; rfl
    · show d + e + wz D z = d + wz D z + e; lib_nat
  | d :: D, b :: z, v + 1, e, h => by
    show cond b d 0 + wz (addAt D v e) z = cond b d 0 + wz D z + cond (getB z v) e 0
    rw [wz_add D z v e (Nat.succ.inj h), Nat.add_assoc]

def rep0 : Nat → List Nat
  | 0 => []
  | t + 1 => 0 :: rep0 t

theorem rep0_len : ∀ t, (rep0 t).length = t
  | 0 => rfl
  | t + 1 => by show (rep0 t).length + 1 = t + 1; rw [rep0_len t]

theorem wz_rep0 : ∀ (t : Nat) (z : List Bool), wz (rep0 t) z = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | t + 1, b :: z => by
    show cond b 0 0 + wz (rep0 t) z = 0
    rw [wz_rep0 t z]; cases b <;> rfl

/-- A bottom gate after the restriction: (pin, value at 0, value at 1). -/
def gval (z : List Bool) (g : Nat × Nat × Nat) : Nat := cond (getB z g.1) g.2.2 g.2.1

def tsum (z : List Bool) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | g :: G => gval z g + tsum z G

def asum : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | g :: G => g.2.1 + asum G

/-- Weight of each free input: sum over the gates pinned to it of (b - a) mod 6, written b + 5 a. -/
def dl (t : Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => rep0 t
  | g :: G => addAt (dl t G) g.1 (g.2.2 + 5 * g.2.1)

theorem dl_len (t : Nat) : ∀ G, (dl t G).length = t
  | [] => rep0_len t
  | g :: G => by show (addAt (dl t G) g.1 (g.2.2 + 5 * g.2.1)).length = t; rw [addAt_len, dl_len t G]

theorem gval_md (z : List Bool) (g : Nat × Nat × Nat) :
    md 6 (gval z g) = md 6 (g.2.1 + cond (getB z g.1) (g.2.2 + 5 * g.2.1) 0) := by
  unfold gval
  cases getB z g.1
  · show md 6 g.2.1 = md 6 (g.2.1 + 0); rfl
  · show md 6 g.2.2 = md 6 (g.2.1 + (g.2.2 + 5 * g.2.1))
    rw [show g.2.1 + (g.2.2 + 5 * g.2.1) = g.2.2 + 6 * g.2.1 by lib_nat, LibMod.md_add_mul (Nat.succ_pos 5)]

/-- **The top sum is, mod 6, a constant plus a weighted sum of the free inputs.** -/
theorem tsum_eq (t : Nat) (z : List Bool) (hz : z.length = t) :
    ∀ G, md 6 (tsum z G) = md 6 (asum G + wz (dl t G) z)
  | [] => by
    show md 6 0 = md 6 (0 + wz (rep0 t) z)
    rw [wz_rep0]
  | g :: G => by
    have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
    have ih := tsum_eq t z hz G
    show md 6 (gval z g + tsum z G) = md 6 (g.2.1 + asum G + wz (addAt (dl t G) g.1 (g.2.2 + 5 * g.2.1)) z)
    rw [wz_add _ z _ _ (by rw [dl_len]; exact hz), ← LibMod.md_add_l h6, gval_md, LibMod.md_add_l h6,
      ← LibMod.md_add_r h6, ih, LibMod.md_add_r h6]
    generalize g.2.1 = a; generalize asum G = s; generalize wz (dl t G) z = w
    generalize cond (getB z g.1) (g.2.2 + 5 * a) 0 = c
    rw [show a + c + (s + w) = a + s + (w + c) by lib_nat]

/-- **Ten free inputs that pairwise share no bottom gate defeat a MOD_6 top table for the second count bit.** -/
theorem top6_gates (t cnt0 : Nat) (G : List (Nat × Nat × Nat)) (h : Nat → Bool)
    (H : ∀ z : List Bool, z.length = t → h (md 6 (tsum z G)) = bit1 (cnt0 + cnt z)) : t < 10 := by
  have hl := top6_list (dl t G) (asum G) cnt0 h (fun z hz => by
    rw [dl_len] at hz
    rw [← tsum_eq t z hz G]; exact H z hz)
  rw [dl_len] at hl; exact hl

end LibAccTop6G

#print axioms LibAccTop6G.getB
#print axioms LibAccTop6G.addAt
#print axioms LibAccTop6G.addAt_len
#print axioms LibAccTop6G.wz_add
#print axioms LibAccTop6G.rep0
#print axioms LibAccTop6G.rep0_len
#print axioms LibAccTop6G.wz_rep0
#print axioms LibAccTop6G.gval
#print axioms LibAccTop6G.tsum
#print axioms LibAccTop6G.asum
#print axioms LibAccTop6G.dl
#print axioms LibAccTop6G.dl_len
#print axioms LibAccTop6G.gval_md
#print axioms LibAccTop6G.tsum_eq
#print axioms LibAccTop6G.top6_gates
