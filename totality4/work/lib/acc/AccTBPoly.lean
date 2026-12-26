/-
  lib/acc/AccTBPoly.lean — T46 shared library, P vs NP cell 5' (round 1020).
  **Tardos-Barrington Theorem 6 for polynomials over Z_6** (Comput. Complexity 7 (1998), original checked; coarse
  constant). If P x = sum_i c_i * prod_{z in S_i} x_z, with every monomial of degree <= d in the first n variables,
  satisfies P x != P 0 (mod 6) for every nonzero x (a weak representation of OR), then
  n < (d+1) (2^(d+1) (2d) + 1) (poly_or); so d >= log_2 n - O(log log n). Via tb6V, Theorem 6 for Nat-valued gates
  (vs, ksum_mkV), and the monomial predicate allS. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBFan
namespace LibAccTBPoly
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md)
open LibAccSqZero (Sq sqR)
open LibAccCube1 (sq1R ev)
open LibAccTopDeg (degLe)

open LibAccWeakOr (allF allF_congr weak_or_f2)
open LibAccInterp (cntS ksum)
open LibAccInterpD (interpD interpD_ev interpD_deg)
open LibAccTBStep (K3)
open LibAccTBLadder (inBlk ptB inBlk_lo inBlk_hi inBlk_of off_lt sub_add_of ptB_out ptB_congr allF_wit ladder)
open LibAccTB6 (anyM anyM_of touch ptB_dep ptB_at ptB_zero sumK sumK_deg sumK_ev ksum_congrK)
open LibAccTBFan (blk_le touch_le)

/-- Sum of the gate values v i, i < r. -/
def vs (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => vs v r + v r

theorem vs_congr (v v' : Nat → Nat) (h : ∀ i, v i = v' i) : ∀ r, vs v r = vs v' r
  | 0 => rfl
  | r + 1 => by show vs v r + v r = vs v' r + v' r; rw [vs_congr v v' h r, h r]

theorem ksum_mkV (k : Nat) (g : Nat → (Nat → Bool) → Nat) (x : Nat → Bool) : ∀ r,
    ksum (znR k) (fun i x => LibMod.mk k (g i x)) x r = LibMod.mk k (vs (fun i => g i x) r)
  | 0 => rfl
  | r + 1 => by
    show (znR k).add (ksum (znR k) (fun i x => LibMod.mk k (g i x)) x r) (LibMod.mk k (g r x))
      = LibMod.mk k (vs (fun i => g i x) r + g r x)
    rw [ksum_mkV k g x r]
    apply LibMod.ext k
    exact (LibMod.md_add (LibMod.pos k) _ _).symm

/-- **Theorem 6 with Nat-valued gates.** As AccTB6.tb6, with gate values v i x in Nat (e.g. coefficient times
    monomial). -/
theorem tb6V (r m s : Nat) (g : Nat → (Nat → Bool) → Nat) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hS : ∀ i j, j < s + 1 → cntS (fun l => S i (j * m + l)) m ≤ s)
    (hT : ∀ i, cntS (fun j => touch (S i) m j) (s + 1) ≤ s)
    (hSep : ∀ x, (∃ z, z < (s + 1) * m ∧ x z = true) →
      md 6 (vs (fun i => g i x) r) ≠ md 6 (vs (fun i => g i (fun _ => false)) r)) :
    m ≤ 2 ^ (s + 1) * (s + s) := by
  match Nat.lt_or_ge (2 ^ (s + 1) * (s + s)) m with
  | .inr h => exact h
  | .inl hm =>
    exfalso
    let F : Nat → (Nat → Bool) → ZN 2 := fun i x => LibMod.mk 2 (g i x)
    have hF : ∀ i x y, (∀ z, S i z = true → x z = y z) → F i x = F i y := fun i x y h => by
      show LibMod.mk 2 (g i x) = LibMod.mk 2 (g i y); rw [hg i x y h]
    obtain ⟨qs, hne, hV⟩ := ladder r m s (s + 1) F S hF hS hm (s + 1) (Nat.le_refl _)
    let pt : (Nat → Bool) → Nat → Bool := fun ε => ptB m qs ε (s + 1)
    have m3 : ∀ ε, md 3 (vs (fun i => g i (pt ε)) r) = md 3 (vs (fun i => g i (fun _ => false)) r) := fun ε => by
      have h := hV ε
      have a := ksum_mkV 2 g (pt ε) r
      have b := ksum_mkV 2 g (fun _ => false) r
      have c : LibMod.mk 2 (vs (fun i => g i (pt ε)) r) = LibMod.mk 2 (vs (fun i => g i (fun _ => false)) r) :=
        a.symm.trans (Eq.trans h b)
      exact congrArg (fun v : ZN 2 => v.val) c
    let f : Nat → (Nat → Bool) → ZN 1 := fun i ε => LibMod.mk 1 (g i (pt ε))
    let Q : Sq (ZN 1) (s + 1) := sumK (znR 1) (s + 1) (fun i => interpD (znR 1) (s + 1) (f i)) r
    have fdep : ∀ i p q, (∀ j, j < s + 1 → p j = q j) → f i p = f i q := fun i p q h => by
      show LibMod.mk 1 (g i (pt p)) = LibMod.mk 1 (g i (pt q))
      rw [hg i (pt p) (pt q) (fun z _ => ptB_congr m qs qs p q (s + 1) h (fun _ _ _ => rfl) z)]
    have hQd : degLe (znR 1) (s + 1) Q s :=
      sumK_deg (znR 1) (s + 1) s _ (fun i => interpD_deg (znR 1) (fun j => touch (S i) m j) (s + 1) s (f i) (hT i)
        (fun p q h => by
          show LibMod.mk 1 (g i (pt p)) = LibMod.mk 1 (g i (pt q))
          rw [hg i (pt p) (pt q) (fun z hz => ptB_dep m qs (S i) p q (s + 1) h z hz)])) r
    have evQ : ∀ p, ev (znR 1) (s + 1) Q p = LibMod.mk 1 (vs (fun i => g i (pt p)) r) := fun p => by
      rw [sumK_ev]
      have kc := ksum_congrK (znR 1) (fun i q => ev (znR 1) (s + 1) (interpD (znR 1) (s + 1) (f i)) q) f p p r
        (fun i _ => interpD_ev (znR 1) (s + 1) (f i) (fdep i) p)
      rw [kc]
      exact ksum_mkV 1 (fun i ε => g i (pt ε)) p r
    have z0 : vs (fun i => g i (pt (fun _ => false))) r = vs (fun i => g i (fun _ => false)) r :=
      vs_congr _ _ (fun i => hg i _ _ (fun z _ => ptB_zero m qs (s + 1) z)) r
    have hw : ∀ p, allF p (s + 1) = false → ev (znR 1) (s + 1) Q p ≠ ev (znR 1) (s + 1) Q (fun _ => false) := fun p hp heq => by
      obtain ⟨j, hj, pj⟩ := allF_wit p (s + 1) hp
      obtain ⟨l, hl, ql⟩ := allF_wit (qs j) m (hne j hj)
      have hz : j * m + l < (s + 1) * m :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hj)
      have hx : pt p (j * m + l) = true := by
        show ptB m qs p (s + 1) (j * m + l) = true
        rw [ptB_at m qs p (s + 1) j l hj hl, pj, ql]; rfl
      have d6 := hSep (pt p) ⟨_, hz, hx⟩
      rw [evQ, evQ, z0] at heq
      have d2 : md 2 (vs (fun i => g i (pt p)) r) = md 2 (vs (fun i => g i (fun _ => false)) r) :=
        congrArg (fun v : ZN 1 => v.val) heq
      match LibAccMix2.split23 _ _ d6 with
      | .inl h2 => exact h2 d2
      | .inr h3 => exact h3 (m3 p)
    exact Nat.not_succ_le_self s (weak_or_f2 (s + 1) s Q hQd hw)

/-- All positions z < n of S are on in x. -/
def allS (S x : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allS S x n && (!S n || x n)

theorem allS_congr (S x y : Nat → Bool) (h : ∀ z, S z = true → x z = y z) : ∀ n, allS S x n = allS S y n
  | 0 => rfl
  | n + 1 => by
    show (allS S x n && (!S n || x n)) = (allS S y n && (!S n || y n))
    rw [allS_congr S x y h n]
    cases e : S n
    · rfl
    · rw [h n e]

/-- **Tardos-Barrington Theorem 6 for Z_6 polynomials.** P x = sum_i c i * (monomial of S i), each monomial of degree
    <= d in the first n variables. If P x mod 6 differs from P 0 mod 6 at every nonzero x (weak representation of OR),
    then n < (d+1) (2^(d+1) (2d) + 1). -/
theorem poly_or (r n d : Nat) (c : Nat → Nat) (S : Nat → Nat → Bool) (hdeg : ∀ i, cntS (S i) n ≤ d)
    (hSep : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (vs (fun i => c i * cond (allS (S i) x n) 1 0) r)
        ≠ md 6 (vs (fun i => c i * cond (allS (S i) (fun _ => false) n) 1 0) r)) :
    n < (d + 1) * (2 ^ (d + 1) * (d + d) + 1) := by
  match Nat.lt_or_ge n ((d + 1) * (2 ^ (d + 1) * (d + d) + 1)) with
  | .inl h => exact h
  | .inr hm =>
    exfalso
    let m := 2 ^ (d + 1) * (d + d) + 1
    have hmn : (d + 1) * m ≤ n := hm
    have := tb6V r m d (fun i x => c i * cond (allS (S i) x n) 1 0) S
      (fun i x y h => by show c i * cond (allS (S i) x n) 1 0 = c i * cond (allS (S i) y n) 1 0; rw [allS_congr _ x y h n])
      (fun i j hj => Nat.le_trans (blk_le (S i) m j n (Nat.le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hj) hmn)) (hdeg i))
      (fun i => Nat.le_trans (touch_le (S i) m (d + 1)) (Nat.le_trans (LibAccTBFan.cntS_mono (S i) _ _ hmn) (hdeg i)))
      (fun x ⟨z, hz, hx⟩ => hSep x ⟨z, Nat.lt_of_lt_of_le hz hmn, hx⟩)
    exact Nat.not_succ_le_self _ this

end LibAccTBPoly

#print axioms LibAccTBPoly.vs
#print axioms LibAccTBPoly.vs_congr
#print axioms LibAccTBPoly.ksum_mkV
#print axioms LibAccTBPoly.tb6V
#print axioms LibAccTBPoly.allS
#print axioms LibAccTBPoly.allS_congr
#print axioms LibAccTBPoly.poly_or
