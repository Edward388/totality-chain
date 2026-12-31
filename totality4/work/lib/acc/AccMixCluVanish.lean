/-
  lib/acc/AccMixCluVanish.lean — T46 shared library, P vs NP cell 5' (round 811). **The cluster pair property from
  far points.** Points are maps from gate indices to type counts (C4), added pointwise. The cluster value xk G k x is
  the XOR over gates i < k of kap (G i) (x i). vanishP is AccAffVanish.vanish with associativity only up to Theta and
  affinity only on points satisfying a monotone predicate. clu_vanish: if the cluster value vanishes at
  x + (all blocks) and at x + (all blocks but one), for blocks whose weighted sums are 0 mod 3 in every gate and a base
  point with Nof >= 2 in every gate, then it vanishes at x. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAffVanish
namespace LibAccMixCluVanish
set_option autoImplicit false
open LibMod (md md_add_l md_add_r)
open LibAccMixDiff (Per6)
open LibAccMixWin (Nof)
open LibAccMixWindow (Off kap)
open LibAccMixKapAff (kap_aff nof_add off_add h3)
open LibAccMixCluAff (x4)
open LibAccAffineBlocks (sumL)
open LibAccAffVanish (drop1 xor_ff)

section gen
variable {α : Type} (add : α → α → α) (zero : α)

theorem sum_ZP (Z : α → Prop) (hz : Z zero) (hadd : ∀ b c, Z b → Z c → Z (add b c)) :
    ∀ bs : List α, (∀ b, b ∈ bs → Z b) → Z (sumL add zero bs)
  | [], _ => hz
  | b :: bs, h => hadd b _ (h b (List.Mem.head bs)) (sum_ZP Z hz hadd bs (fun d hd => h d (List.Mem.tail b hd)))

theorem vanishP (Z P : α → Prop) (hz : Z zero) (hadd : ∀ b c, Z b → Z c → Z (add b c))
    (hP : ∀ x b, P x → P (add x b))
    (Θ : α → Bool) (hx0 : ∀ x, Θ (add x zero) = Θ x)
    (haff : ∀ x b c, P x → Z b → Z c → Θ (add x (add b c)) = xor (xor (Θ (add x b)) (Θ (add x c))) (Θ x))
    (hassoc : ∀ x y z, Θ (add x (add y z)) = Θ (add (add x y) z)) :
    ∀ bs : List α, (∀ b, b ∈ bs → Z b) → ∀ x, P x → Θ (add x (sumL add zero bs)) = false →
      (∀ j, Θ (add x (sumL add zero (drop1 bs j))) = false) → Θ x = false
  | [], _, x, _, h0, _ => by
    have e : Θ (add x zero) = false := h0
    rw [hx0] at e; exact e
  | b :: rest, hb, x, px, h0, h1 => by
    have hb0 := hb b (List.Mem.head rest)
    have hr : ∀ d, d ∈ rest → Z d := fun d hd => hb d (List.Mem.tail b hd)
    have h0' : Θ (add x (add b (sumL add zero rest))) = false := h0
    have hxb : Θ (add x b) = false := by
      refine vanishP Z P hz hadd hP Θ hx0 haff hassoc rest hr (add x b) (hP x b px) ?_ ?_
      · rw [← hassoc]; exact h0'
      · intro j
        have e : Θ (add x (add b (sumL add zero (drop1 rest j)))) = false := h1 (j + 1)
        rw [← hassoc]; exact e
    have hrr : Θ (add x (sumL add zero rest)) = false := h1 0
    have a := haff x b (sumL add zero rest) px hb0 (sum_ZP add zero Z hz hadd rest hr)
    rw [h0', hxb, hrr] at a
    exact xor_ff (Θ x) a
end gen

structure C4 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat

def cadd (x y : C4) : C4 := ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩
def nq (x : C4) : Nat := Nof x.a0 x.a1 x.a2 x.a3
def oq (x : C4) : Nat := Off x.a2 x.a3
def kq (g : Nat → Bool) (x : C4) : Bool := kap g x.a0 x.a1 x.a2 x.a3
def zq (x : C4) : Prop := md 3 (oq x + 2 * nq x) = 0

def padd (x y : Nat → C4) : Nat → C4 := fun i => cadd (x i) (y i)
def pzero : Nat → C4 := fun _ => ⟨0, 0, 0, 0⟩

def xk (G : Nat → Nat → Bool) : Nat → (Nat → C4) → Bool
  | 0, _ => false
  | k + 1, x => xor (kq (G k) (x k)) (xk G k x)

theorem xk_congr (G : Nat → Nat → Bool) : ∀ k (x y : Nat → C4), (∀ i, i < k → x i = y i) → xk G k x = xk G k y
  | 0, _, _, _ => rfl
  | k + 1, x, y, h => by
    show xor (kq (G k) (x k)) (xk G k x) = xor (kq (G k) (y k)) (xk G k y)
    rw [h k (Nat.lt_succ_self k), xk_congr G k x y (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem cadd_assoc (x y z : C4) : cadd x (cadd y z) = cadd (cadd x y) z := by
  show C4.mk (x.a0 + (y.a0 + z.a0)) (x.a1 + (y.a1 + z.a1)) (x.a2 + (y.a2 + z.a2)) (x.a3 + (y.a3 + z.a3)) =
    C4.mk (x.a0 + y.a0 + z.a0) (x.a1 + y.a1 + z.a1) (x.a2 + y.a2 + z.a2) (x.a3 + y.a3 + z.a3)
  rw [Nat.add_assoc x.a0, Nat.add_assoc x.a1, Nat.add_assoc x.a2, Nat.add_assoc x.a3]

theorem cadd_zero (x : C4) : cadd x ⟨0, 0, 0, 0⟩ = x := rfl

theorem zq_add (b c : C4) (hb : zq b) (hc : zq c) : zq (cadd b c) := by
  have e : oq (cadd b c) + 2 * nq (cadd b c) = (oq b + 2 * nq b) + (oq c + 2 * nq c) := by
    show Off (b.a2 + c.a2) (b.a3 + c.a3) + 2 * Nof (b.a0 + c.a0) (b.a1 + c.a1) (b.a2 + c.a2) (b.a3 + c.a3) = _
    rw [off_add, nof_add]
    show _ = Off b.a2 b.a3 + 2 * Nof b.a0 b.a1 b.a2 b.a3 + (Off c.a2 c.a3 + 2 * Nof c.a0 c.a1 c.a2 c.a3)
    rw [Nat.mul_add]; lib_nat
  show md 3 (oq (cadd b c) + 2 * nq (cadd b c)) = 0
  rw [e, ← md_add_l h3, ← md_add_r h3]
  have hb' : md 3 (oq b + 2 * nq b) = 0 := hb
  have hc' : md 3 (oq c + 2 * nq c) = 0 := hc
  rw [hb', hc']; rfl

theorem nq_mono (x b : C4) (h : 2 ≤ nq x) : 2 ≤ nq (cadd x b) := by
  have e : nq (cadd x b) = nq b + nq x := nof_add _ _ _ _ _ _ _ _
  rw [e]; exact Nat.le_trans h (Nat.le_add_left _ _)

theorem kq_aff (g : Nat → Bool) (hg : Per6 g) (x b c : C4) (hx : 2 ≤ nq x) (hb : zq b) (hc : zq c) :
    kq g (cadd x (cadd b c)) = xor (xor (kq g (cadd x b)) (kq g (cadd x c))) (kq g x) := by
  obtain ⟨M, hM⟩ := Nat.le.dest hx
  have hM' : Nof x.a0 x.a1 x.a2 x.a3 = M + 2 := by
    show nq x = M + 2
    rw [← hM, Nat.add_comm]
  have a := kap_aff g hg x.a0 x.a1 x.a2 x.a3 b.a0 b.a1 b.a2 b.a3 c.a0 c.a1 c.a2 c.a3 M hM' hb hc
  show kap g (x.a0 + (b.a0 + c.a0)) (x.a1 + (b.a1 + c.a1)) (x.a2 + (b.a2 + c.a2)) (x.a3 + (b.a3 + c.a3)) = _
  rw [← Nat.add_assoc x.a0, ← Nat.add_assoc x.a1, ← Nat.add_assoc x.a2, ← Nat.add_assoc x.a3]
  exact a

theorem xk_aff (G : Nat → Nat → Bool) (hG : ∀ i, Per6 (G i)) : ∀ k (x b c : Nat → C4),
    (∀ i, i < k → 2 ≤ nq (x i)) → (∀ i, i < k → zq (b i)) → (∀ i, i < k → zq (c i)) →
    xk G k (padd x (padd b c)) = xor (xor (xk G k (padd x b)) (xk G k (padd x c))) (xk G k x)
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, x, b, c, hx, hb, hc => by
    have lt := Nat.lt_succ_self k
    have up : ∀ i, i < k → i < k + 1 := fun i hi => Nat.lt_succ_of_lt hi
    exact x4 _ _ _ _ _ _ _ _ (kq_aff (G k) (hG k) (x k) (b k) (c k) (hx k lt) (hb k lt) (hc k lt))
      (xk_aff G hG k x b c (fun i hi => hx i (up i hi)) (fun i hi => hb i (up i hi)) (fun i hi => hc i (up i hi)))

/-- **Cluster pair property from far points.** -/
theorem clu_vanish (G : Nat → Nat → Bool) (hG : ∀ i, Per6 (G i)) (k : Nat) (bs : List (Nat → C4))
    (hbs : ∀ b, b ∈ bs → ∀ i, i < k → zq (b i)) (x : Nat → C4) (hx : ∀ i, i < k → 2 ≤ nq (x i))
    (h0 : xk G k (padd x (sumL padd pzero bs)) = false)
    (h1 : ∀ j, xk G k (padd x (sumL padd pzero (drop1 bs j))) = false) : xk G k x = false :=
  vanishP padd pzero (fun b => ∀ i, i < k → zq (b i)) (fun x => ∀ i, i < k → 2 ≤ nq (x i))
    (fun _ _ => (rfl : md 3 0 = 0))
    (fun b c hb hc i hi => zq_add (b i) (c i) (hb i hi) (hc i hi))
    (fun x b hx i hi => nq_mono (x i) (b i) (hx i hi))
    (xk G k) (fun x => xk_congr G k _ x (fun i _ => cadd_zero (x i)))
    (fun x b c hx hb hc => xk_aff G hG k x b c hx hb hc)
    (fun x y z => xk_congr G k _ _ (fun i _ => cadd_assoc (x i) (y i) (z i)))
    bs hbs x hx h0 h1

end LibAccMixCluVanish

#print axioms LibAccMixCluVanish.sum_ZP
#print axioms LibAccMixCluVanish.vanishP
#print axioms LibAccMixCluVanish.cadd
#print axioms LibAccMixCluVanish.xk
#print axioms LibAccMixCluVanish.xk_congr
#print axioms LibAccMixCluVanish.cadd_assoc
#print axioms LibAccMixCluVanish.zq_add
#print axioms LibAccMixCluVanish.nq_mono
#print axioms LibAccMixCluVanish.kq_aff
#print axioms LibAccMixCluVanish.xk_aff
#print axioms LibAccMixCluVanish.clu_vanish

#print axioms LibAccMixCluVanish.cadd_zero
