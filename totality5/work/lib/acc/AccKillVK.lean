import lib.acc.AccKillJunta
/-
  lib/acc/AccKillVK.lean — T46 shared library, P vs NP cell 5' (round 346, wall W53: plugging the super-block
  restriction into window 5's Pnp2548.tb_kill). The junta list K of AccKillJunta.kj_small has all entries below G
  (supp_vk, in the list shape VKl = window 5's VK) and agreement can be given in the list shape AgL (= window 5's
  AgreeK). Gate level: for any gate function f of the form value mod 6, the killed gates are constant on the image of
  XK (kj_bigG) and the small gates are d-juntas with indices below G (kj_smallG), i.e. exactly the hypotheses BigOK /
  SmallOK of tb_kill (up to the two list predicates, which have the same recursive definitions).
    VKl, AgL, vk_mono, supp_vk, agl_mem, kj_smallV, kj_bigG, kj_smallG
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccKillVK
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (fibN)
open LibAccKillT (BG Lk DK βK)
open LibAccKillFan (spt fan_fib)
open LibAccKillJunta (supp len_supp sw_supp add_cancel XK kj_big kj_small)
open LibAccGenWin (gA)

/-- all entries are below n (same recursion as window 5's VK). -/
def VKl (n : Nat) : List Nat → Prop
  | [] => True
  | j :: K => j < n ∧ VKl n K

/-- x and x' agree on the entries (same recursion as window 5's AgreeK). -/
def AgL (x x' : Nat → Bool) : List Nat → Prop
  | [] => True
  | j :: K => x j = x' j ∧ AgL x x' K

theorem vk_mono (n : Nat) : ∀ K, VKl n K → VKl (n + 1) K
  | [], _ => trivial
  | _ :: K, h => ⟨Nat.lt_succ_of_lt h.1, vk_mono n K h.2⟩

theorem supp_vk (b : Nat → Nat) : ∀ G, VKl G (supp b G)
  | 0 => trivial
  | G + 1 => by
    show VKl (G + 1) (cond (!Nat.beq (b G) 0) (G :: supp b G) (supp b G))
    cases Nat.beq (b G) 0
    · exact ⟨Nat.lt_succ_self G, vk_mono G _ (supp_vk b G)⟩
    · exact vk_mono G _ (supp_vk b G)

theorem agl_mem (x x' : Nat → Bool) : ∀ K, AgL x x' K → ∀ g, List.Mem g K → x g = x' g
  | [], _, _, h => nomatch h
  | _ :: _, h, _, .head _ => h.1
  | _ :: K, h, g, .tail _ hm => agl_mem x x' K h.2 g hm

/-- **kj_small with indices below G and list-shaped agreement.** -/
theorem kj_smallV (Gs : List BG) (k G d : Nat) (a : Nat → Nat) (h : spt a (Lk Gs k * ((Gs.length + 1) * G)) ≤ d) :
    ∃ K : List Nat, K.length ≤ d ∧ VKl G K ∧ ∀ u u' : Nat → Bool, AgL u u' K →
      sw a (XK Gs k u) (Lk Gs k * ((Gs.length + 1) * G)) = sw a (XK Gs k u') (Lk Gs k * ((Gs.length + 1) * G)) := by
  refine ⟨supp (fibN (DK Gs k) (βK Gs k) a (Lk Gs k * ((Gs.length + 1) * G))) G, ?_, supp_vk _ G, ?_⟩
  · rw [len_supp]
    exact Nat.le_trans (fan_fib _ _ a G _) h
  · intro u u' hK
    have e1 := LibAccDagAnd.sw_not a (LibAccBlocks.embB (DK Gs k) (βK Gs k) u) (Lk Gs k * ((Gs.length + 1) * G))
    have e2 := LibAccDagAnd.sw_not a (LibAccBlocks.embB (DK Gs k) (βK Gs k) u') (Lk Gs k * ((Gs.length + 1) * G))
    rw [LibAccBlocks.swB (DK Gs k) (βK Gs k) a u G _ (LibAccKillT.kill_hb Gs k G)] at e1
    rw [LibAccBlocks.swB (DK Gs k) (βK Gs k) a u' G _ (LibAccKillT.kill_hb Gs k G)] at e2
    rw [sw_supp _ u u' G (agl_mem u u' _ hK)] at e1
    exact add_cancel _ _ _ (e1.trans e2.symm)

/-- **Killed gates (any gate function of the form value mod 6) are constant on the image of XK.** -/
theorem kj_bigG (Gs : List BG) (k G : Nat) (f : Nat → Bool) (i : Nat) (hi : i < Gs.length) (u u' : Nat → Bool) :
    f (md 6 (sw (gA Gs i) (XK Gs k u) (Lk Gs k * ((Gs.length + 1) * G))))
      = f (md 6 (sw (gA Gs i) (XK Gs k u') (Lk Gs k * ((Gs.length + 1) * G)))) := by
  rw [kj_big Gs k G u i hi, kj_big Gs k G u' i hi]

/-- **Small gates (support ≤ d, any gate function) are d-juntas of u with indices below G.** -/
theorem kj_smallG (Gs : List BG) (k G d : Nat) (f : Nat → Bool) (a : Nat → Nat)
    (h : spt a (Lk Gs k * ((Gs.length + 1) * G)) ≤ d) :
    ∃ K : List Nat, K.length ≤ d ∧ VKl G K ∧ ∀ u u' : Nat → Bool, AgL u u' K →
      f (md 6 (sw a (XK Gs k u) (Lk Gs k * ((Gs.length + 1) * G))))
        = f (md 6 (sw a (XK Gs k u') (Lk Gs k * ((Gs.length + 1) * G)))) :=
  match kj_smallV Gs k G d a h with
  | ⟨K, h1, h2, h3⟩ => ⟨K, h1, h2, fun u u' hK => by rw [h3 u u' hK]⟩

end LibAccKillVK

#print axioms LibAccKillVK.vk_mono
#print axioms LibAccKillVK.supp_vk
#print axioms LibAccKillVK.agl_mem
#print axioms LibAccKillVK.kj_smallV
#print axioms LibAccKillVK.kj_bigG
#print axioms LibAccKillVK.kj_smallG
