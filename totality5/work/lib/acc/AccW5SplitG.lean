/-
  lib/acc/AccW5SplitG.lean — T46 shared library, P vs NP cell 5' (round 1524, S5-b preparation). The W5-STCONN split
  (LibAccW5Split, MOD_6 gates) for layered circuits whose gate i applies h i to the exact weighted sum
  sum_{t<R} w i t * v t, with every gate function in a class G. ACC gates (h s = g (s mod M) [s = 0], so AND, OR,
  NOT and MOD_m gates for m dividing M) are the case G = AccG M, the MOD_6 model of LibAccW5Split the case
  G = ModG 6. The parallel copies reuse LibAccW5Par.blk_sum, which holds for the exact sum.
    layG, upG, upG_congr, upG_app, upBG, par_layG, par_upG     the exact-sum layered model and its parallel copies
    gok, gok_parB, gok_app                                     every gate function in G
    CompG, w5_monoG, w5_splitG, w5_magG                        Mono and Split (CompG G) 1 0 0 for every class G
    AccG, ModG                                                 ACC gates with modulus M, pure MOD_m gates
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.acc.AccW5Split
namespace LibAccW5SplitG
set_option autoImplicit false
open LibMod (md dv)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay)
open LibAccW5Par (wP parL parC strip lastK okC blk_sum md_kj)
open LibAccW5Reach (rch sh blk ed_blk lt25 rch_blocks)
open LibAccW5Split (parB len wC strip_parB strip_app lastK_parB lastK_app okC_parB okC_pos okC_app len_app len_parB
  wC_app wC_parB bI lt_of_mul fv tf)

def layG (R : Nat) (w h : Nat → Nat → Nat) (v : Nat → Nat) : Nat → Nat :=
  fun i => h i (gsum (fun t => w i t * v t) R)

def upG : List Lay → (Nat → Nat) → Nat → Nat
  | [], v => v
  | (R, w, h) :: L, v => upG L (layG R w h v)

theorem upG_congr : ∀ (L : List Lay) (v v' : Nat → Nat), (∀ t, v t = v' t) → ∀ i, upG L v i = upG L v' i
  | [], _, _, h, i => h i
  | (R, w, h) :: L, v, v', e, i =>
    upG_congr L (layG R w h v) (layG R w h v') (fun i1 => by
      show h i1 (gsum (fun t => w i1 t * v t) R) = h i1 (gsum (fun t => w i1 t * v' t) R)
      rw [gsum_congr _ (fun t => w i1 t * v' t) R (fun t _ => by rw [e t])]) i

theorem upG_app : ∀ (A B : List Lay) (v : Nat → Nat) (i : Nat), upG (A ++ B) v i = upG B (upG A v) i
  | [], _, _, _ => rfl
  | (R, w, h) :: A, B, v, i => upG_app A B (layG R w h v) i

theorem upBG : ∀ (L : List (Lay × Nat)) (K : Nat) (v v' : Nat → Nat), okC K L → (∀ t, t < K → v t = v' t) →
    ∀ g, g < lastK K L → upG (strip L) v g = upG (strip L) v' g
  | [], _, _, _, _, e, g, hg => e g hg
  | ((R, w, h), _) :: L, _, v, v', hok, e, g, _ => by
    show upG (strip L) (layG R w h v) g = upG (strip L) (layG R w h v') g
    exact upG_congr (strip L) _ _ (fun i => by
      show h i (gsum (fun t => w i t * v t) R) = h i (gsum (fun t => w i t * v' t) R)
      rw [gsum_congr (fun t => w i t * v t) (fun t => w i t * v' t) R
        (fun t ht => by rw [e t (Nat.lt_of_lt_of_le ht hok.2.1)])]) g

theorem par_layG (r K Kp R : Nat) (w h : Nat → Nat → Nat) (v : Nat → Nat) (hKp : 0 < Kp) (hR : R ≤ Kp)
    (j g : Nat) (hj : j < r) (hg : g < K) :
    layG (Kp * r) (wP K Kp R w) (fun i s => h (md K i) s) v (K * j + g) = layG R w h (fun t => v (Kp * j + t)) g := by
  show h (md K (K * j + g)) (gsum (fun t => wP K Kp R w (K * j + g) t * v t) (Kp * r))
    = h g (gsum (fun t => w g t * v (Kp * j + t)) R)
  rw [md_kj K j g hg, blk_sum K Kp R r w (fun a t => a * v t) (fun t => Nat.zero_mul _) hKp hR j g hj hg]

theorem par_upG (r : Nat) : ∀ (L : List (Lay × Nat)) (Kp : Nat) (v : Nat → Nat), okC Kp L →
    ∀ j g, j < r → g < lastK Kp L →
    upG (parC r Kp L) v (lastK Kp L * j + g) = upG (strip L) (fun t => v (Kp * j + t)) g
  | [], _, _, _, _, _, _, _ => rfl
  | ((R, w, h), K) :: L, Kp, v, hok, j, g, hj, hg => by
    show upG (parC r K L) (layG (Kp * r) (wP K Kp R w) (fun i s => h (md K i) s) v) (lastK K L * j + g)
      = upG (strip L) (layG R w h (fun t => v (Kp * j + t))) g
    rw [par_upG r L K _ hok.2.2 j g hj hg]
    exact upBG L K _ _ hok.2.2 (fun t ht => par_layG r K Kp R w h v hok.1 hok.2.1 j t hj ht) g hg

/-- every gate function of every layer (below its gate bound) is in G. -/
def gok (G : (Nat → Nat) → Prop) : List (Lay × Nat) → Prop
  | [] => True
  | ((_, _, h), K) :: L => (∀ i, i < K → G (h i)) ∧ gok G L

theorem gok_parB (G : (Nat → Nat) → Prop) (r : Nat) : ∀ (L : List (Lay × Nat)) (Kp : Nat), okC Kp L → gok G L →
    gok G (parB r Kp L)
  | [], _, _, _ => True.intro
  | ((_, _, _), K) :: L, _, hok, hg =>
    ⟨fun i _ => hg.1 (md K i) (LibMod.md_lt (okC_pos L K hok.2.2) i), gok_parB G r L K hok.2.2 hg.2⟩

theorem gok_app (G : (Nat → Nat) → Prop) : ∀ (A B : List (Lay × Nat)), gok G A → gok G B → gok G (A ++ B)
  | [], _, _, hB => hB
  | ((_, _, _), _) :: A, B, hA, hB => ⟨hA.1, gok_app G A B hA.2 hB⟩

/-- **CompG G n D W**: a layered circuit with gates in G, at most D layers and W wires computes the 25 reachability
    bits of every n-layer width-5 graph. -/
def CompG (G : (Nat → Nat) → Prop) (n D W : Nat) : Prop :=
  ∃ L : List (Lay × Nat), okC (25 * n) L ∧ lastK (25 * n) L = 25 ∧ len L ≤ D ∧ wC L ≤ W ∧ gok G L ∧
    ∀ (x : Nat → Bool) (c d : Nat), c < 5 → d < 5 → upG (strip L) (fun t => bI (x t)) (5 * c + d) = bI (rch x n c d)

theorem w5_monoG (G : (Nat → Nat) → Prop) : LibAccAmpW5.Mono (CompG G) := fun _ _ _ _ _ hC hD hW =>
  match hC with
  | ⟨L, h1, h2, h3, h4, h5, h6⟩ => ⟨L, h1, h2, Nat.le_trans h3 hD, Nat.le_trans h4 hW, h5, h6⟩

theorem bot_okG (m r : Nat) (Lb : List (Lay × Nat)) (hok : okC (25 * m) Lb) (hl : lastK (25 * m) Lb = 25)
    (hB : ∀ (x : Nat → Bool) (c d : Nat), c < 5 → d < 5 →
      upG (strip Lb) (fun t => bI (x t)) (5 * c + d) = bI (rch x m c d))
    (x : Nat → Bool) (t : Nat) (htr : t < 25 * r) :
    upG (parC r (25 * m) Lb) (fun s => bI (x s)) t = bI (blk x m t) := by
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
  have p := par_upG r Lb (25 * m) (fun s => bI (x s)) hok j g hj (by rw [hl]; exact hg)
  rw [hl] at p
  have q := hB (sh x (m * j)) c d hc hd
  have e1 : blk x m t = rch (sh x (m * j)) m c d := by
    have i1 : t = 25 * j + 5 * c + d := by rw [ht, hg2]; lib_nat
    rw [i1]
    exact ed_blk x m j c d hc hd
  rw [e1, ← q, ht, p, hg2]
  exact upG_congr (strip Lb) _ _ (fun s => by
    show bI (x (25 * m * j + s)) = bI (x (25 * (m * j) + s))
    rw [show 25 * m * j + s = 25 * (m * j) + s by lib_nat]) _

/-- **w5_splitG.** Split (CompG G) 1 0 0 for every gate class G. -/
theorem w5_splitG (G : (Nat → Nat) → Prop) : LibAccAmpW5.Split (CompG G) 1 0 0 := by
  intro m r D1 W1 D2 W2 hb ht
  match hb, ht with
  | ⟨Lb, hbo, hbl, hbd, hbw, hbg, hbc⟩, ⟨Lt, hto, htl, htd, htw, htg, htc⟩ =>
  have hr : 0 < r := by
    cases r with
    | zero => exact absurd (okC_pos Lt _ hto) (Nat.lt_irrefl 0)
    | succ r' => exact Nat.zero_lt_succ r'
  have e25 : 25 * (r * m) = 25 * m * r := by lib_nat
  refine ⟨parB r (25 * m) Lb ++ Lt, ?_, ?_, ?_, ?_, gok_app G _ _ (gok_parB G r Lb (25 * m) hbo hbg) htg, ?_⟩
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
    rw [strip_app, upG_app, strip_parB]
    have k := upBG Lt (25 * r) (upG (parC r (25 * m) Lb) (fun s => bI (x s))) (fun s => bI (blk x m s)) hto
      (fun s hs => bot_okG m r Lb hbo hbl hbc x s hs) (5 * c + d) (by rw [htl]; exact lt25 c d hc hd)
    rw [k, htc (blk x m) c d hc hd, ← rch_blocks x m r c d hd, show m * r = r * m by lib_nat]

theorem w5_magG (G : (Nat → Nat) → Prop) (hL : LibAccAmpW5.PowLB (CompG G) 1 0 0) (C k d0 : Nat) (hk : 1 ≤ k) :
    ¬ LibAccAmpW5.Poly (CompG G) C k d0 :=
  LibAccAmpW5.mag (CompG G) 1 0 0 (w5_monoG G) (w5_splitG G) hL C k d0 hk

/-- ACC gates with modulus M: the output depends only on the sum mod M and on whether the sum is 0. -/
def AccG (M : Nat) (h : Nat → Nat) : Prop := ∃ g : Nat → Bool → Nat, ∀ s, h s = g (md M s) (Nat.beq s 0)

/-- pure MOD_m gates: the output depends only on the sum mod m. -/
def ModG (m : Nat) (h : Nat → Nat) : Prop := ∃ g : Nat → Nat, ∀ s, h s = g (md m s)

theorem modG_accG (m : Nat) (h : Nat → Nat) (hm : ModG m h) : AccG m h :=
  match hm with
  | ⟨g, hg⟩ => ⟨fun a _ => g a, hg⟩

end LibAccW5SplitG

#print axioms LibAccW5SplitG.upG_congr
#print axioms LibAccW5SplitG.upG_app
#print axioms LibAccW5SplitG.upBG
#print axioms LibAccW5SplitG.par_layG
#print axioms LibAccW5SplitG.par_upG
#print axioms LibAccW5SplitG.gok_parB
#print axioms LibAccW5SplitG.gok_app
#print axioms LibAccW5SplitG.w5_monoG
#print axioms LibAccW5SplitG.bot_okG
#print axioms LibAccW5SplitG.w5_splitG
#print axioms LibAccW5SplitG.w5_magG
#print axioms LibAccW5SplitG.modG_accG
