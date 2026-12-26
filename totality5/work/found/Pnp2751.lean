/-
  T330 piece 2751. found/Pnp2751 -- W53s attack (a') symmetric depth 2, step S4a: the k-subset count mod 2 and mod 3
  is periodic in the weight. The Pascal parity cb and the Pascal residue c3 are the binomial C mod 2 and mod 3
  (cb_md, c3_md), so by Pnp2744/Pnp2746 C (w + 2^e) j = C w j mod 2 for j < 2^e and C (w + 3^f) j = C w j mod 3 for
  j < 3^f (C_per2, C_per3). A convolution's residue depends only on the residues of its factors (conv_md), so by
  Pnp2749.sk_conv the k-subset count SK of an input with w + P true and z false inputs and that of an input with w
  true and z + P false inputs agree mod 2 when P = 2^e > k (sk_per2) and mod 3 when P = 3^f > k (sk_per3).
    * e3, add_e3, cb_md, c3_md, C_per2, C_per3, conv_md, sk_per2, sk_per3.
  CIC dependence: none.
-/
import found.Pnp2749
import found.Pnp2746
import found.Pnp2744
import lib.ModN
namespace Found.Pnp2751
set_option autoImplicit false
open LibBinom (C)
open LibVandermonde (conv)
open LibMod (md)
open Found.Pnp2587 (F3 add)
open Found.Pnp2595 (cb)
open Found.Pnp2602 (c3)
open Found.Pnp2749 (bv SK wt zr)

def e3 : F3 -> Nat
  | .z => 0
  | .o => 1
  | .t => 2

theorem p2 : 0 < 2 := Nat.succ_pos 1
theorem p3 : 0 < 3 := Nat.succ_pos 2

theorem add_e3 (a b : F3) : md 3 (e3 a + e3 b) = e3 (add a b) := by
  cases a <;> cases b <;> rfl

theorem xor_bv (a b : Bool) : md 2 (bv a + bv b) = bv (xor a b) := by
  cases a <;> cases b <;> rfl

theorem cb_md : forall n k : Nat, md 2 (C n k) = bv (cb n k)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => by
    show md 2 (C n k + C n (k + 1)) = bv (xor (cb n k) (cb n (k + 1)))
    rw [LibMod.md_add p2, cb_md n k, cb_md n (k + 1), xor_bv]

theorem c3_md : forall n k : Nat, md 3 (C n k) = e3 (c3 n k)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => by
    show md 3 (C n k + C n (k + 1)) = e3 (add (c3 n k) (c3 n (k + 1)))
    rw [LibMod.md_add p3, c3_md n k, c3_md n (k + 1), add_e3]

theorem C_per2 (e w j : Nat) (h : j < 2 ^ e) : md 2 (C (w + 2 ^ e) j) = md 2 (C w j) := by
  rw [cb_md, cb_md, Found.Pnp2744.cb_per e w j h]

theorem C_per3 (f w j : Nat) (h : j < 3 ^ f) : md 3 (C (w + 3 ^ f) j) = md 3 (C w j) := by
  rw [c3_md, c3_md, Found.Pnp2746.c3_per f w j h]

/-- A convolution's residue depends only on the residues of its factors. -/
theorem conv_md (p : Nat) (hp : 0 < p) (g1 g2 : Nat -> Nat) : forall (k : Nat) (f1 f2 : Nat -> Nat),
    (forall i, i ≤ k -> md p (f1 i) = md p (f2 i)) -> (forall i, i ≤ k -> md p (g1 i) = md p (g2 i)) ->
    md p (conv f1 g1 k) = md p (conv f2 g2 k)
  | 0, f1, f2, hf, hg => by
    show md p (f1 0 * g1 0) = md p (f2 0 * g2 0)
    rw [LibMod.md_mul hp, hf 0 (Nat.le_refl 0), hg 0 (Nat.le_refl 0), <- LibMod.md_mul hp]
  | k + 1, f1, f2, hf, hg => by
    show md p (f1 0 * g1 (k + 1) + conv (fun i => f1 (i + 1)) g1 k) = md p (f2 0 * g2 (k + 1) + conv (fun i => f2 (i + 1)) g2 k)
    rw [LibMod.md_add hp, LibMod.md_mul hp, hf 0 (Nat.zero_le _), hg (k + 1) (Nat.le_refl _), <- LibMod.md_mul hp,
      conv_md p hp g1 g2 k (fun i => f1 (i + 1)) (fun i => f2 (i + 1)) (fun i hi => hf (i + 1) (Nat.succ_le_succ hi))
        (fun i hi => hg i (Nat.le_succ_of_le hi)), <- LibMod.md_add hp]

theorem mul_md (p : Nat) (hp : 0 < p) (a b c : Nat) (h : md p a = md p b) : md p (a * c) = md p (b * c) := by
  rw [LibMod.md_mul hp, h, <- LibMod.md_mul hp]

/-- **The k-subset count mod 2 is periodic in the weight (period 2^e > k).** -/
theorem sk_per2 (x x' : Nat -> Bool) (F : Nat -> Nat) (n k c e w z : Nat) (hk : k < 2 ^ e)
    (h1 : wt x n = w + 2 ^ e) (h2 : zr x n = z) (h3 : wt x' n = w) (h4 : zr x' n = z + 2 ^ e) :
    md 2 (SK x F n k c) = md 2 (SK x' F n k c) := by
  rw [Found.Pnp2749.sk_conv, Found.Pnp2749.sk_conv, h1, h2, h3, h4]
  apply conv_md 2 p2
  · intro i hi
    exact mul_md 2 p2 _ _ _ (C_per2 e w i (Nat.lt_of_le_of_lt hi hk))
  · intro i hi
    exact (C_per2 e z i (Nat.lt_of_le_of_lt hi hk)).symm

/-- **The k-subset count mod 3 is periodic in the weight (period 3^f > k).** -/
theorem sk_per3 (x x' : Nat -> Bool) (F : Nat -> Nat) (n k c f w z : Nat) (hk : k < 3 ^ f)
    (h1 : wt x n = w + 3 ^ f) (h2 : zr x n = z) (h3 : wt x' n = w) (h4 : zr x' n = z + 3 ^ f) :
    md 3 (SK x F n k c) = md 3 (SK x' F n k c) := by
  rw [Found.Pnp2749.sk_conv, Found.Pnp2749.sk_conv, h1, h2, h3, h4]
  apply conv_md 3 p3
  · intro i hi
    exact mul_md 3 p3 _ _ _ (C_per3 f w i (Nat.lt_of_le_of_lt hi hk))
  · intro i hi
    exact (C_per3 f z i (Nat.lt_of_le_of_lt hi hk)).symm

end Found.Pnp2751

#print axioms Found.Pnp2751.p2
#print axioms Found.Pnp2751.p3
#print axioms Found.Pnp2751.add_e3
#print axioms Found.Pnp2751.xor_bv
#print axioms Found.Pnp2751.cb_md
#print axioms Found.Pnp2751.c3_md
#print axioms Found.Pnp2751.C_per2
#print axioms Found.Pnp2751.C_per3
#print axioms Found.Pnp2751.conv_md
#print axioms Found.Pnp2751.mul_md
#print axioms Found.Pnp2751.sk_per2
#print axioms Found.Pnp2751.sk_per3
