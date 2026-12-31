/-
  lib/acc/AccW5Split.lean — T46 shared library, P vs NP cell 5' (round 1523, S5 cell S5-a closed: w5_split). Comp n D W:
  some layered MOD_6 circuit (LibAccDepGen model, gate bounds as in LibAccW5Par) with at most D layers and at most W
  wires outputs, at gate 5 c + d, the bit "d is reachable from c in n layers" of the width-5 graph on its inputs
  (LibAccW5Reach.rch), for every input. r parallel copies of a circuit for m layers (AccW5Par.par_up) followed by a
  circuit for r layers on the block graph (AccW5Reach.rch_blocks) give a circuit for r m layers.
    parB, strip_parB, lastK_parB, okC_parB, wC_parB    the block-circuit list of r parallel copies
    strip_app, lastK_app, okC_app, len_app, wC_app      stacking two block circuits
    Comp, w5_mono, w5_split                             Mono Comp and Split Comp 1 0 0 (LibAccAmpW5)
    w5_mag                                              PowLB Comp 1 0 0 gives: no polynomial-size circuits
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.acc.AccW5Par
import lib.acc.AccW5Reach
import lib.acc.AccAmpW5
namespace LibAccW5Split
set_option autoImplicit false
open LibMod (md dv)
open LibAccDepGen (Lay up up_congr)
open LibAccW5Par (parL parC strip lastK okC upB par_up par_wl wl up_app)
open LibAccW5Reach (rch sh blk ed_blk lt25 rch_blocks)

def parB (r : Nat) : Nat → List (Lay × Nat) → List (Lay × Nat)
  | _, [] => []
  | Kp, (l, K) :: L => (parL r K Kp l, K * r) :: parB r K L

def len : List (Lay × Nat) → Nat
  | [] => 0
  | _ :: L => len L + 1

def wC : List (Lay × Nat) → Nat
  | [] => 0
  | (l, K) :: L => wl K l + wC L

theorem strip_parB (r : Nat) : ∀ (L : List (Lay × Nat)) (Kp : Nat), strip (parB r Kp L) = parC r Kp L
  | [], _ => rfl
  | (l, K) :: L, Kp => by
    show parL r K Kp l :: strip (parB r K L) = parL r K Kp l :: parC r K L
    rw [strip_parB r L K]

theorem strip_app : ∀ (A B : List (Lay × Nat)), strip (A ++ B) = strip A ++ strip B
  | [], _ => rfl
  | (l, _) :: A, B => by
    show l :: strip (A ++ B) = l :: (strip A ++ strip B)
    rw [strip_app A B]

theorem lastK_parB (r : Nat) : ∀ (L : List (Lay × Nat)) (Kp : Nat), lastK (Kp * r) (parB r Kp L) = lastK Kp L * r
  | [], _ => rfl
  | (_, K) :: L, _ => lastK_parB r L K

theorem lastK_app : ∀ (A B : List (Lay × Nat)) (Kp : Nat), lastK Kp (A ++ B) = lastK (lastK Kp A) B
  | [], _, _ => rfl
  | (_, K) :: A, B, _ => lastK_app A B K

theorem pos_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Nat.mul_le_mul ha hb

theorem okC_parB (r : Nat) (hr : 0 < r) : ∀ (L : List (Lay × Nat)) (Kp : Nat), okC Kp L → okC (Kp * r) (parB r Kp L)
  | [], _, h => pos_mul h hr
  | ((_, _, _), K) :: L, _, h => ⟨pos_mul h.1 hr, Nat.le_refl _, okC_parB r hr L K h.2.2⟩

theorem okC_pos : ∀ (L : List (Lay × Nat)) (Kp : Nat), okC Kp L → 0 < Kp
  | [], _, h => h
  | ((_, _, _), _) :: _, _, h => h.1

theorem okC_app : ∀ (A B : List (Lay × Nat)) (Kp : Nat), okC Kp A → okC (lastK Kp A) B → okC Kp (A ++ B)
  | [], _, _, _, hB => hB
  | ((_, _, _), K) :: A, B, _, hA, hB => ⟨hA.1, hA.2.1, okC_app A B K hA.2.2 hB⟩

theorem len_app : ∀ (A B : List (Lay × Nat)), len (A ++ B) = len A + len B
  | [], B => (Nat.zero_add (len B)).symm
  | _ :: A, B => by
    show len (A ++ B) + 1 = len A + 1 + len B
    rw [len_app A B]; exact Nat.succ_add (len A) (len B) |>.symm

theorem len_parB (r : Nat) : ∀ (L : List (Lay × Nat)) (Kp : Nat), len (parB r Kp L) = len L
  | [], _ => rfl
  | (_, K) :: L, _ => by show len (parB r K L) + 1 = len L + 1; rw [len_parB r L K]

theorem wC_app : ∀ (A B : List (Lay × Nat)), wC (A ++ B) = wC A + wC B
  | [], B => (Nat.zero_add (wC B)).symm
  | (l, K) :: A, B => by
    show wl K l + wC (A ++ B) = wl K l + wC A + wC B
    rw [wC_app A B, Nat.add_assoc]

theorem wC_parB (r : Nat) : ∀ (L : List (Lay × Nat)) (Kp : Nat), okC Kp L → wC (parB r Kp L) = r * wC L
  | [], _, _ => (Nat.mul_zero r).symm
  | ((R, w, h), K) :: L, Kp, hok => by
    show wl (K * r) (parL r K Kp (R, w, h)) + wC (parB r K L) = r * (wl K (R, w, h) + wC L)
    rw [par_wl r K Kp R w h hok.1 hok.2.1, wC_parB r L K hok.2.2]
    exact (Nat.left_distrib r _ _).symm

def bI (b : Bool) : Nat := cond b 1 0

/-- **Comp n D W**: a block circuit with at most D layers and W wires computes all 25 reachability bits for n layers. -/
def Comp (n D W : Nat) : Prop :=
  ∃ L : List (Lay × Nat), okC (25 * n) L ∧ lastK (25 * n) L = 25 ∧ len L ≤ D ∧ wC L ≤ W ∧
    ∀ (x : Nat → Bool) (c d : Nat), c < 5 → d < 5 → up (strip L) (fun t => bI (x t)) (5 * c + d) = bI (rch x n c d)

theorem w5_mono : LibAccAmpW5.Mono Comp := fun _ _ _ _ _ hC hD hW =>
  match hC with
  | ⟨L, h1, h2, h3, h4, h5⟩ => ⟨L, h1, h2, Nat.le_trans h3 hD, Nat.le_trans h4 hW, h5⟩

theorem lt_of_mul (k j t g r : Nat) (ht : t = k * j + g) (hlt : t < k * r) : j < r := by
  cases Nat.lt_or_ge j r with
  | inl l => exact l
  | inr g2 =>
    have : k * r ≤ t := by rw [ht]; exact Nat.le_trans (Nat.mul_le_mul_left k g2) (Nat.le_add_right _ g)
    exact absurd (Nat.lt_of_lt_of_le hlt this) (Nat.lt_irrefl _)

theorem fv : (0 : Nat) < 5 := Nat.zero_lt_succ 4
theorem tf : (0 : Nat) < 25 := Nat.zero_lt_succ 24

/-- the parallel bottom outputs the block graph. -/
theorem bot_ok (m r : Nat) (Lb : List (Lay × Nat)) (hok : okC (25 * m) Lb) (hl : lastK (25 * m) Lb = 25)
    (hB : ∀ (x : Nat → Bool) (c d : Nat), c < 5 → d < 5 →
      up (strip Lb) (fun t => bI (x t)) (5 * c + d) = bI (rch x m c d))
    (x : Nat → Bool) (t : Nat) (htr : t < 25 * r) :
    up (parC r (25 * m) Lb) (fun s => bI (x s)) t = bI (blk x m t) := by
  have ht := LibMod.spec 25 t
  have hj : dv 25 t < r := lt_of_mul 25 (dv 25 t) t (md 25 t) r ht htr
  have hg : md 25 t < 25 := LibMod.md_lt tf t
  have hg2 := LibMod.spec 5 (md 25 t)
  have hd : md 5 (md 25 t) < 5 := LibMod.md_lt fv _
  have hc : dv 5 (md 25 t) < 5 := lt_of_mul 5 (dv 5 (md 25 t)) (md 25 t) (md 5 (md 25 t)) 5 hg2 hg
  generalize dv 25 t = j at ht hj
  generalize md 25 t = g at ht hg hg2 hd hc
  generalize dv 5 g = c at hg2 hc
  generalize md 5 g = d at hg2 hd
  have p := par_up r Lb (25 * m) (fun s => bI (x s)) hok j g hj (by rw [hl]; exact hg)
  rw [hl] at p
  have q := hB (sh x (m * j)) c d hc hd
  have e1 : blk x m t = rch (sh x (m * j)) m c d := by
    have i1 : t = 25 * j + 5 * c + d := by rw [ht, hg2]; lib_nat
    rw [i1]
    exact ed_blk x m j c d hc hd
  rw [e1, ← q, ht, p, hg2]
  exact up_congr (strip Lb) _ _ (fun s => by
    show bI (x (25 * m * j + s)) = bI (x (25 * (m * j) + s))
    rw [show 25 * m * j + s = 25 * (m * j) + s by lib_nat]) _

/-- **w5_split.** Split Comp 1 0 0: r copies of an m-layer circuit under an r-layer circuit. -/
theorem w5_split : LibAccAmpW5.Split Comp 1 0 0 := by
  intro m r D1 W1 D2 W2 hb ht
  match hb, ht with
  | ⟨Lb, hbo, hbl, hbd, hbw, hbc⟩, ⟨Lt, hto, htl, htd, htw, htc⟩ =>
  have hr : 0 < r := by
    cases r with
    | zero => exact absurd (okC_pos Lt _ hto) (Nat.lt_irrefl 0)
    | succ r' => exact Nat.zero_lt_succ r'
  have e25 : 25 * (r * m) = 25 * m * r := by lib_nat
  refine ⟨parB r (25 * m) Lb ++ Lt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e25]
    apply okC_app _ _ _ (okC_parB r hr Lb (25 * m) hbo)
    rw [lastK_parB, hbl]; exact hto
  · rw [e25, lastK_app, lastK_parB, hbl]; exact htl
  · rw [len_app, len_parB]
    exact Nat.le_trans (Nat.add_le_add hbd htd) (Nat.le_add_right _ 0)
  · rw [wC_app, wC_parB r Lb (25 * m) hbo]
    show r * wC Lb + wC Lt ≤ r * (1 * W1) + 1 * W2 + 0 * (m * r)
    rw [Nat.one_mul, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    exact Nat.add_le_add (Nat.mul_le_mul_left r hbw) htw
  · intro x c d hc hd
    rw [strip_app, up_app, strip_parB]
    have k := upB Lt (25 * r) (up (parC r (25 * m) Lb) (fun s => bI (x s))) (fun s => bI (blk x m s)) hto
      (fun s hs => bot_ok m r Lb hbo hbl hbc x s hs) (5 * c + d) (by rw [htl]; exact lt25 c d hc hd)
    rw [k, htc (blk x m) c d hc hd, ← rch_blocks x m r c d hd, show m * r = r * m by lib_nat]

/-- **w5_mag.** A PowLB wire lower bound for W5-STCONN in this model rules out every polynomial size (k ≥ 1). -/
theorem w5_mag (hL : LibAccAmpW5.PowLB Comp 1 0 0) (C k d0 : Nat) (hk : 1 ≤ k) : ¬ LibAccAmpW5.Poly Comp C k d0 :=
  LibAccAmpW5.mag Comp 1 0 0 w5_mono w5_split hL C k d0 hk

end LibAccW5Split

#print axioms LibAccW5Split.strip_parB
#print axioms LibAccW5Split.strip_app
#print axioms LibAccW5Split.lastK_parB
#print axioms LibAccW5Split.lastK_app
#print axioms LibAccW5Split.pos_mul
#print axioms LibAccW5Split.okC_parB
#print axioms LibAccW5Split.okC_pos
#print axioms LibAccW5Split.okC_app
#print axioms LibAccW5Split.len_app
#print axioms LibAccW5Split.len_parB
#print axioms LibAccW5Split.wC_app
#print axioms LibAccW5Split.wC_parB
#print axioms LibAccW5Split.w5_mono
#print axioms LibAccW5Split.lt_of_mul
#print axioms LibAccW5Split.fv
#print axioms LibAccW5Split.tf
#print axioms LibAccW5Split.bot_ok
#print axioms LibAccW5Split.w5_split
#print axioms LibAccW5Split.w5_mag
