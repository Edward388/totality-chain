/-
  lib/acc/AccMixCluAff.lean — T46 shared library, P vs NP cell 5' (round 809). **Cluster XORs are affine along joint
  zero-mod-3 blocks.** A list of gates, each with its own type counts t, b, c (the same inputs read with the gate's own
  weights), where every gate has Nof t >= 2 and both blocks have weighted sum 0 mod 3 in every gate: the XOR over the
  cluster of kap (t + b + c) equals the XOR of kap (t + b), kap (t + c) and kap t (clu_aff). Lean 4 core only, proofs
  by hand, no axioms.
-/
import lib.acc.AccMixKapAff
namespace LibAccMixCluAff
set_option autoImplicit false
open LibMod (md)
open LibAccMixDiff (Per6)
open LibAccMixWin (Nof)
open LibAccMixWindow (Off kap)
open LibAccMixKapAff (kap_aff)

structure Gb where
  g : Nat → Bool
  t0 : Nat
  t1 : Nat
  t2 : Nat
  t3 : Nat
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat

def okG (x : Gb) : Prop :=
  Per6 x.g ∧ 2 ≤ Nof x.t0 x.t1 x.t2 x.t3 ∧ md 3 (Off x.b2 x.b3 + 2 * Nof x.b0 x.b1 x.b2 x.b3) = 0 ∧
    md 3 (Off x.c2 x.c3 + 2 * Nof x.c0 x.c1 x.c2 x.c3) = 0

def k0 (x : Gb) : Bool := kap x.g x.t0 x.t1 x.t2 x.t3
def kb (x : Gb) : Bool := kap x.g (x.t0 + x.b0) (x.t1 + x.b1) (x.t2 + x.b2) (x.t3 + x.b3)
def kc (x : Gb) : Bool := kap x.g (x.t0 + x.c0) (x.t1 + x.c1) (x.t2 + x.c2) (x.t3 + x.c3)
def kbc (x : Gb) : Bool := kap x.g (x.t0 + x.b0 + x.c0) (x.t1 + x.b1 + x.c1) (x.t2 + x.b2 + x.c2) (x.t3 + x.b3 + x.c3)

def xs (f : Gb → Bool) : List Gb → Bool
  | [] => false
  | x :: l => xor (f x) (xs f l)

theorem one (x : Gb) (h : okG x) : kbc x = xor (xor (kb x) (kc x)) (k0 x) := by
  obtain ⟨hg, hN, zb, zc⟩ := h
  obtain ⟨M, hM⟩ := Nat.le.dest hN
  have hM' : Nof x.t0 x.t1 x.t2 x.t3 = M + 2 := by rw [← hM, Nat.add_comm]
  exact kap_aff x.g hg _ _ _ _ _ _ _ _ _ _ _ _ M hM' zb zc

theorem x4 (a b c d a' b' c' d' : Bool) (h : a = xor (xor b c) d) (h' : a' = xor (xor b' c') d') :
    xor a a' = xor (xor (xor b b') (xor c c')) (xor d d') := by
  rw [h, h']; cases b <;> cases c <;> cases d <;> cases b' <;> cases c' <;> cases d' <;> rfl

/-- **The cluster XOR is affine along joint zero-mod-3 blocks.** -/
theorem clu_aff : ∀ l : List Gb, (∀ x, x ∈ l → okG x) → xs kbc l = xor (xor (xs kb l) (xs kc l)) (xs k0 l)
  | [], _ => rfl
  | x :: l, h =>
    x4 _ _ _ _ _ _ _ _ (one x (h x (List.Mem.head l))) (clu_aff l (fun y hy => h y (List.Mem.tail x hy)))

end LibAccMixCluAff

#print axioms LibAccMixCluAff.okG
#print axioms LibAccMixCluAff.k0
#print axioms LibAccMixCluAff.kb
#print axioms LibAccMixCluAff.kc
#print axioms LibAccMixCluAff.kbc
#print axioms LibAccMixCluAff.xs
#print axioms LibAccMixCluAff.one
#print axioms LibAccMixCluAff.x4
#print axioms LibAccMixCluAff.clu_aff
