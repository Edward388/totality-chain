import lib.acc.AccKillFan
import lib.acc.AccTopAnd
/-
  lib/acc/AccKillJunta.lean — T46 shared library, P vs NP cell 5' (round 344, wall W53: hybrid fan-in, bridge to
  window 5's tb_junta). Input map XK u = ¬ embB (DK, βK) u of the super-block restriction AccKillT, on
  n' = Lk · ((t + 1) · G) bits:
    (ii)  AND_{n'} (XK u) = NOR_G u (kj_and; every super-block is nonempty),
    (iii) every one of the t killed forms is constant mod 6 on the image: md 6 (Σ a_j (XK u)_j) = md 6 (Σ a_j) (kj_big),
    (iv)  every form a of support size ≤ d is a d-junta of u: there is a list K, |K| ≤ d, such that Σ a_j (XK u)_j
          depends only on u restricted to K (kj_small; K = the support of the restricted form, AccKillFan.fan_fib).
    supp, len_supp, sw_supp, add_cancel, XK, kj_and, kj_big, kj_small
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccKillJunta
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (embB fibN swB)
open LibAccDagAnd (andB sw_not)
open LibAccTopAnd (md6_not andB_sw beq_fib)
open LibAccKillT (BG Lk DK βK kill_hb kill_ne kill_emb)
open LibAccKillFan (spt fan_fib)
open LibAccGenWin (gA)
open LibAccLucasT (pw3)

/-- the support {k < G : b k ≠ 0} as a list. -/
def supp (b : Nat → Nat) : Nat → List Nat
  | 0 => []
  | G + 1 => cond (!Nat.beq (b G) 0) (G :: supp b G) (supp b G)

theorem len_supp (b : Nat → Nat) : ∀ G, (supp b G).length = spt b G
  | 0 => rfl
  | G + 1 => by
    show (cond (!Nat.beq (b G) 0) (G :: supp b G) (supp b G)).length = spt b G + cond (!Nat.beq (b G) 0) 1 0
    cases Nat.beq (b G) 0
    · show (supp b G).length + 1 = spt b G + 1
      rw [len_supp b G]
    · show (supp b G).length = spt b G + 0
      rw [len_supp b G]; rfl

/-- **A form depends only on the inputs in its support.** -/
theorem sw_supp (b : Nat → Nat) (u u' : Nat → Bool) : ∀ G, (∀ k, List.Mem k (supp b G) → u k = u' k) →
    sw b u G = sw b u' G
  | 0, _ => rfl
  | G + 1, h => by
    show sw b u G + cond (u G) (b G) 0 = sw b u' G + cond (u' G) (b G) 0
    cases q : Nat.beq (b G) 0
    · have e : supp b (G + 1) = G :: supp b G := by
        show cond (!Nat.beq (b G) 0) _ _ = _; rw [q]; rfl
      rw [e] at h
      rw [sw_supp b u u' G (fun k hk => h k (List.Mem.tail G hk)), h G (List.Mem.head _)]
    · have e : supp b (G + 1) = supp b G := by
        show cond (!Nat.beq (b G) 0) _ _ = _; rw [q]; rfl
      rw [e] at h
      have z : b G = 0 := Nat.eq_of_beq_eq_true q
      rw [sw_supp b u u' G h, z]
      cases u G <;> cases u' G <;> rfl

theorem add_cancel (x x' : Nat) : ∀ y, x + y = x' + y → x = x'
  | 0, h => h
  | y + 1, h => add_cancel x x' y (Nat.succ.inj (show Nat.succ (x + y) = Nat.succ (x' + y) from h))

/-- the input map of the restriction: ones outside the chosen blocks, ¬ u_g on super-block g. -/
def XK (Gs : List BG) (k : Nat) (u : Nat → Bool) (j : Nat) : Bool := !(embB (DK Gs k) (βK Gs k) u j)

/-- **(ii) AND on the image is NOR of the block input.** -/
theorem kj_and (Gs : List BG) (k G : Nat) (hs : Gs.length < 2 * pw3 k) (u : Nat → Bool) :
    andB (XK Gs k u) (Lk Gs k * ((Gs.length + 1) * G)) = andB (fun g => !u g) G := by
  show andB (fun j => !(embB (DK Gs k) (βK Gs k) u j)) (Lk Gs k * ((Gs.length + 1) * G)) = _
  rw [andB_sw, swB (DK Gs k) (βK Gs k) (fun _ => 1) u G _ (kill_hb Gs k G),
    beq_fib _ u G (fun g hg => kill_ne Gs k G g hs hg), ← andB_sw]

/-- **(iii) the killed forms are constant mod 6 on the image.** -/
theorem kj_big (Gs : List BG) (k G : Nat) (u : Nat → Bool) (i : Nat) (hi : i < Gs.length) :
    md 6 (sw (gA Gs i) (XK Gs k u) (Lk Gs k * ((Gs.length + 1) * G)))
      = md 6 (sw (gA Gs i) (fun _ => true) (Lk Gs k * ((Gs.length + 1) * G))) := by
  show md 6 (sw (gA Gs i) (fun j => !(embB (DK Gs k) (βK Gs k) u j)) _) = _
  rw [md6_not, kill_emb Gs k G u i hi, Nat.mul_zero, Nat.add_zero]

/-- **(iv) a form of support size ≤ d is a d-junta of the block input.** -/
theorem kj_small (Gs : List BG) (k G d : Nat) (a : Nat → Nat) (h : spt a (Lk Gs k * ((Gs.length + 1) * G)) ≤ d) :
    ∃ K : List Nat, K.length ≤ d ∧ ∀ u u' : Nat → Bool, (∀ g, List.Mem g K → u g = u' g) →
      sw a (XK Gs k u) (Lk Gs k * ((Gs.length + 1) * G)) = sw a (XK Gs k u') (Lk Gs k * ((Gs.length + 1) * G)) := by
  refine ⟨supp (fibN (DK Gs k) (βK Gs k) a (Lk Gs k * ((Gs.length + 1) * G))) G, ?_, ?_⟩
  · rw [len_supp]
    exact Nat.le_trans (fan_fib _ _ a G _) h
  · intro u u' hK
    have e1 := sw_not a (embB (DK Gs k) (βK Gs k) u) (Lk Gs k * ((Gs.length + 1) * G))
    have e2 := sw_not a (embB (DK Gs k) (βK Gs k) u') (Lk Gs k * ((Gs.length + 1) * G))
    rw [swB (DK Gs k) (βK Gs k) a u G _ (kill_hb Gs k G)] at e1
    rw [swB (DK Gs k) (βK Gs k) a u' G _ (kill_hb Gs k G)] at e2
    rw [sw_supp _ u u' G hK] at e1
    exact add_cancel _ _ _ (e1.trans e2.symm)

end LibAccKillJunta

#print axioms LibAccKillJunta.len_supp
#print axioms LibAccKillJunta.sw_supp
#print axioms LibAccKillJunta.add_cancel
#print axioms LibAccKillJunta.kj_and
#print axioms LibAccKillJunta.kj_big
#print axioms LibAccKillJunta.kj_small
