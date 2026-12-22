import lib.acc.AccSignLinN
import lib.acc.AccDagFan
/-
  lib/acc/AccSignDag.lean — T46 shared library, P vs NP cell 5' (round 357, walls W57/W58: arbitrary MOD_6 circuits).
  Linear lower bound for MOD_6 circuits of any depth computing MOD_5. Generic forms: if an output function Out of
  the input is determined by s linear forms mod 6 (hinv) and Out computes [|x| ≡ 0 mod 5], then n < 4 L whenever
  6^L · 6^s < 7^L (lin_gen; signed blocks from two masks per segment, sign_gen = AccSignMod5.sign_mod5 for any Out).
  For DAG circuits (AccDagFan: gate k reads Σ a_j x_j and earlier gates, any gate functions, any depth) the gate values
  are determined by the s input forms mod 6 (vec_eq), so a MOD_6 circuit with s gates computing MOD_5 on n bits has
  n < 48 (s + 1) (dag_lin): s = Ω(n), up from Ω(√n) (AccDagFan.dag_fan).
    sign_gen, SegOKA, seg_okA, pick_okA, lin_gen, vec_eq, dag_lin
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSignDag
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (embB fibN)
open LibAccCompress (winS)
open LibAccKillT (dv_lt)
open LibAccSignBlk (aP aN sign_kill)
open LibAccSignMod5 (cnt_md uM S4 covZ)
open LibAccSumMask (sumM cntM two_masks)
open LibAccSegSum (vl len_vl nthB sumM_sw cntM_sw bal6 sz5 seg_fib)
open LibAccSignLin (Ek pk E_out win_P win_N pick)
open LibAccSignLinN (key12)
open LibAccDagFan (DG gk vecD ComputesDag)
open LibAccLayGen (lsum_congr)
open LibAccGenBlocks (add6)

/-- **AccSignMod5.sign_mod5 for any output function constant on the signed cube.** -/
theorem sign_gen (D : Nat → Bool) (β : Nat → Nat) (p : Nat → Bool) (n G : Nat) (hG : 4 ≤ G)
    (hb : ∀ j, j < n → D j = true → β j < G) (Out : (Nat → Bool) → Bool)
    (hcomp : ∀ x, Out x = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0)
    (hconst : ∀ u, Out (fun j => xor (p j) (embB D β u j)) = Out p)
    (hd : ∀ g, g < 4 → md 5 (fibN D β (aN p (fun _ => 1)) n g + 4 * fibN D β (aP p (fun _ => 1)) n g) ≠ 0) :
    False := by
  match Nat.le.dest hG with
  | ⟨e, he⟩ =>
    have hG' : G = e + 4 := he.symm.trans (Nat.add_comm 4 e)
    have key : ∀ m, md 5 (sw (fun _ => 1) (fun j => xor (p j) (embB D β (uM m) j)) n)
        = md 5 (S4 m (md 5 (sw (fun _ => 1) p n))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 0 + 4 * fibN D β (aP p (fun _ => 1)) n 0))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 1 + 4 * fibN D β (aP p (fun _ => 1)) n 1))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 2 + 4 * fibN D β (aP p (fun _ => 1)) n 2))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 3 + 4 * fibN D β (aP p (fun _ => 1)) n 3))) := by
      intro m
      rw [cnt_md D β p n G hb (uM m), hG', LibAccSignMod5.sw4]
      rfl
    have val : ∀ m, Out p
        = Nat.beq (md 5 (S4 m (md 5 (sw (fun _ => 1) p n))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 0 + 4 * fibN D β (aP p (fun _ => 1)) n 0))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 1 + 4 * fibN D β (aP p (fun _ => 1)) n 1))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 2 + 4 * fibN D β (aP p (fun _ => 1)) n 2))
            (md 5 (fibN D β (aN p (fun _ => 1)) n 3 + 4 * fibN D β (aP p (fun _ => 1)) n 3)))) 0 := by
      intro m
      have t := hcomp (fun j => xor (p j) (embB D β (uM m) j))
      rw [hconst (uM m), key m] at t
      exact t
    have hr := md_lt (by decide : 0 < 5) (sw (fun _ => 1) p n)
    have q0 := hd 0 (by decide)
    have q1 := hd 1 (by decide)
    have q2 := hd 2 (by decide)
    have q3 := hd 3 (by decide)
    have l0 := md_lt (by decide : 0 < 5) (fibN D β (aN p (fun _ => 1)) n 0 + 4 * fibN D β (aP p (fun _ => 1)) n 0)
    have l1 := md_lt (by decide : 0 < 5) (fibN D β (aN p (fun _ => 1)) n 1 + 4 * fibN D β (aP p (fun _ => 1)) n 1)
    have l2 := md_lt (by decide : 0 < 5) (fibN D β (aN p (fun _ => 1)) n 2 + 4 * fibN D β (aP p (fun _ => 1)) n 2)
    have l3 := md_lt (by decide : 0 < 5) (fibN D β (aN p (fun _ => 1)) n 3 + 4 * fibN D β (aP p (fun _ => 1)) n 3)
    generalize md 5 (sw (fun _ => 1) p n) = r at val hr
    generalize md 5 (fibN D β (aN p (fun _ => 1)) n 0 + 4 * fibN D β (aP p (fun _ => 1)) n 0) = d0 at val q0 l0
    generalize md 5 (fibN D β (aN p (fun _ => 1)) n 1 + 4 * fibN D β (aP p (fun _ => 1)) n 1) = d1 at val q1 l1
    generalize md 5 (fibN D β (aN p (fun _ => 1)) n 2 + 4 * fibN D β (aP p (fun _ => 1)) n 2) = d2 at val q2 l2
    generalize md 5 (fibN D β (aN p (fun _ => 1)) n 3 + 4 * fibN D β (aP p (fun _ => 1)) n 3) = d3 at val q3 l3
    match covZ r d0 d1 d2 d3 hr q0 l0 q1 l1 q2 l2 q3 l3 false, covZ r d0 d1 d2 d3 hr q0 l0 q1 l1 q2 l2 q3 l3 true with
    | ⟨m1, _, h1⟩, ⟨m2, _, h2⟩ =>
      have a : Nat.beq (md 5 (S4 m1 r d0 d1 d2 d3)) 0 = true := h1
      have b : (!Nat.beq (md 5 (S4 m2 r d0 d1 d2 d3)) 0) = true := h2
      rw [← val m2, val m1, a] at b
      exact absurd b (by decide)

/-- the two_masks facts for segment g of the forms A. -/
def SegOKA (s : Nat) (A : Nat → Nat → Nat) (L g : Nat) (m1 m2 : List Bool) : Prop :=
  m1.length = L ∧ m2.length = L ∧
    (∀ i, i < s → md 6 (sumM i (vl s A (L * g) L) m1) = md 6 (sumM i (vl s A (L * g) L) m2)) ∧
    md 5 (cntM m1) ≠ md 5 (cntM m2)

theorem seg_okA (s : Nat) (A : Nat → Nat → Nat) (L g : Nat) (hL : 6 ^ L * 6 ^ s < 7 ^ L) :
    ∃ m1 m2, SegOKA s A L g m1 m2 := by
  have h : 6 ^ (vl s A (L * g) L).length * 6 ^ s < 7 ^ (vl s A (L * g) L).length := by
    rw [len_vl]; exact hL
  match two_masks s _ h with
  | ⟨m1, m2, l1, l2, hs, hc⟩ => exact ⟨m1, m2, l1.trans (len_vl _ _ L _), l2.trans (len_vl _ _ L _), hs, hc⟩

theorem pick_okA (s : Nat) (A : Nat → Nat → Nat) (L : Nat) (a1 a2 b1 b2 c1 c2 d1 d2 : List Bool)
    (ha : SegOKA s A L 0 a1 a2) (hb : SegOKA s A L 1 b1 b2) (hc : SegOKA s A L 2 c1 c2) (hd : SegOKA s A L 3 d1 d2) :
    ∀ g, g < 4 → SegOKA s A L g (pick a1 b1 c1 d1 g) (pick a2 b2 c2 d2 g)
  | 0, _ => ha
  | 1, _ => hb
  | 2, _ => hc
  | 3, _ => hd
  | k + 4, h => absurd h (fun q => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 4 < 0 + 4 from q)))

/-- **Any output determined by s linear forms mod 6 cannot compute MOD_5 on n ≥ 4 L bits, 6^L 6^s < 7^L.** -/
theorem lin_gen (s : Nat) (A : Nat → Nat → Nat) (L n : Nat) (hL : 6 ^ L * 6 ^ s < 7 ^ L) (hn : L * 4 ≤ n)
    (Out : (Nat → Bool) → Bool) (hcomp : ∀ x, Out x = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0)
    (hinv : ∀ x y, (∀ i, i < s → md 6 (sw (A i) x n) = md 6 (sw (A i) y n)) → Out x = Out y) : False := by
  have Lpos : 0 < L := by
    cases L with
    | zero =>
      have h1 : 6 ^ s < 1 := by
        have t : 6 ^ 0 * 6 ^ s < 7 ^ 0 := hL
        rw [Nat.pow_zero, Nat.one_mul] at t; exact t
      exact absurd (Nat.lt_of_lt_of_le h1 (LibAccSignLin.pow6_pos s)) (Nat.lt_irrefl _)
    | succ k => exact Nat.succ_pos k
  match seg_okA s A L 0 hL, seg_okA s A L 1 hL, seg_okA s A L 2 hL, seg_okA s A L 3 hL, Nat.le.dest hn with
  | ⟨a1, a2, ha⟩, ⟨b1, b2, hb⟩, ⟨c1, c2, hcc⟩, ⟨d1, d2, hd⟩, ⟨e, he⟩ =>
    have ok := pick_okA s A L a1 a2 b1 b2 c1 c2 d1 d2 ha hb hcc hd
    have hbB : ∀ j, j < n → Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j = true → dv L j < 4 := by
      intro j _ hj
      apply dv_lt L Lpos j 4
      cases q : Nat.ble (L * 4) j
      · match Nat.lt_or_ge j (L * 4) with
        | .inl l => exact l
        | .inr l => rw [Nat.ble_eq_true_of_le l] at q; exact absurd q (by decide)
      · have z : Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j = false := by
          show cond (Nat.ble (L * 4) j) false _ = false; rw [q]; rfl
        rw [z] at hj; exact absurd hj (by decide)
    have hk : ∀ i, i < s → ∀ g, g < 4 →
        md 6 (fibN (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (fun j => dv L j)
          (aP (pk (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (A i)) n g)
        = md 6 (fibN (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (fun j => dv L j)
          (aN (pk (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (A i)) n g) := by
      intro i hi g hg
      rw [← he, seg_fib L 4 e _ (E_out _ _ L) _ g hg, seg_fib L 4 e _ (E_out _ _ L) _ g hg, win_P _ _ L g hg,
        win_N _ _ L g hg]
      have o := ok g hg
      have s6 := o.2.2.1 i hi
      rw [sumM_sw s A i hi L (L * g) _ o.1, sumM_sw s A i hi L (L * g) _ o.2.1] at s6
      exact bal6 _ _ _ L s6
    apply sign_gen (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (fun j => dv L j)
      (pk (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) n 4 (Nat.le_refl 4) hbB Out hcomp
      (fun u => hinv _ _ (fun i hi => sign_kill _ _ (A i) _ n 4 hbB (hk i hi) u))
    intro g hg
    rw [← he, seg_fib L 4 e _ (E_out _ _ L) _ g hg, seg_fib L 4 e _ (E_out _ _ L) _ g hg, win_P _ _ L g hg,
      win_N _ _ L g hg]
    have o := ok g hg
    have c5 := o.2.2.2
    rw [cntM_sw L _ o.1, cntM_sw L _ o.2.1] at c5
    exact sz5 _ _ L c5

/-- **DAG gate values are determined by the input forms mod 6.** -/
theorem vec_eq (n : Nat) (x y : Nat → Bool) (C : Nat → DG) (s : Nat)
    (hz : ∀ k, k < s → md 6 (sw (C k).1 x n) = md 6 (sw (C k).1 y n)) :
    ∀ k, k ≤ s → ∀ i, vecD n x C k i = vecD n y C k i
  | 0, _, _ => rfl
  | k + 1, hk, i => by
    have ih := vec_eq n x y C s hz k (Nat.le_of_succ_le hk)
    show cond (Nat.beq i k) (gk n x (C k) k (vecD n x C k)) (vecD n x C k i)
      = cond (Nat.beq i k) (gk n y (C k) k (vecD n y C k)) (vecD n y C k i)
    have eg : gk n x (C k) k (vecD n x C k) = gk n y (C k) k (vecD n y C k) := by
      show (C k).2.2 (md 6 (sw (C k).1 x n + LibAccLayer.lsum (C k).2.1 (vecD n x C k) k))
        = (C k).2.2 (md 6 (sw (C k).1 y n + LibAccLayer.lsum (C k).2.1 (vecD n y C k) k))
      rw [lsum_congr (C k).2.1 _ _ ih k]
      have e6 : md 6 (sw (C k).1 x n + LibAccLayer.lsum (C k).2.1 (vecD n y C k) k)
          = md 6 (sw (C k).1 y n + LibAccLayer.lsum (C k).2.1 (vecD n y C k) k) := by
        apply add6 _ _ _ _ _ rfl
        exact hz k hk
      rw [e6]
    rw [eg, ih i]

/-- **A MOD_6 circuit of any depth with s gates computing MOD_5 on n bits has n < 48 (s + 1).** -/
theorem dag_lin (n : Nat) (C : Nat → DG) (s o : Nat) (hc : ComputesDag n C s o) : n < 48 * (s + 1) := by
  match Nat.lt_or_ge n (48 * (s + 1)) with
  | .inl h => exact h
  | .inr h =>
    exfalso
    apply lin_gen s (fun i => (C i).1) (12 * (s + 1)) n (key12 s)
      (by rw [show 12 * (s + 1) * 4 = 48 * (s + 1) by lib_nat]; exact h) (fun x => Nat.beq (vecD n x C s o) 1)
    · intro x
      rw [hc x]
      cases Nat.beq (md 5 (sw (fun _ => 1) x n)) 0 <;> rfl
    · intro x y hxy
      rw [vec_eq n x y C s hxy s (Nat.le_refl s) o]

end LibAccSignDag

#print axioms LibAccSignDag.sign_gen
#print axioms LibAccSignDag.seg_okA
#print axioms LibAccSignDag.pick_okA
#print axioms LibAccSignDag.lin_gen
#print axioms LibAccSignDag.vec_eq
#print axioms LibAccSignDag.dag_lin
