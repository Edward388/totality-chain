/-
  T330 piece 598. found/Pnp598 -- the next-level circuit on a leaf of the IMP-style tree, renamed
  to the free variables of the leaf (route W, algorithmic side: the depth reduction of Impagliazzo,
  Matthews and Paturi on partial cubes; Pnp466.layerR for the step circuit of Pnp558).

  For a leaf sigma, V = vecFrom sigma 0 n is its vector on the first n variables. With the witness
  trees restricted to sigma (Pnp597.rT), nxQ t b f n Ts sigma renames the free variables of V in the
  step circuit to 0, 1, ... (Pnp393 posL, freesK). If f is layered of depth t + 1 with leaf terms
  below n, and the witness trees query variables below n and fit the leaf DNFs on the region of
  sigma, then nxQ is layered of depth t, its leaf terms are consistent, have variables below
  stars V and width at most k, it has at most as many leaf DNFs as f, and its value at c is the
  value of f at extV V c (layerQ; through mixA, which agrees with extV V c below n and with sigma
  from n on).
    * nxQ, mixA;
    * fit_ht, get_vecN, ble_t, ble_f, mix_lo, mix_hi, cons_mix, wd_swT, layerQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp597
import found.Pnp466

namespace Found.Pnp598

open Found.Pnp329 (Cons ext)
open Found.Pnp337 (Term DNF negT negD len_negT)
open Found.Pnp339 (DT vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get vecFrom get_vec len_vec trunc)
open Found.Pnp366 (stars)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp375 (pathsT paths_width)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT FreeD dist_cst)
open Found.Pnp389 (renC ren_allT vs_ren len_ren evC_congr)
open Found.Pnp391 (InS)
open Found.Pnp393 (freesK posL extV freesK_len freesK_mem posL_lt posL_inj cons_ext eval_ren)
open Found.Pnp412 (lay_ren dist_map lv_ren)
open Found.Pnp422 (VarsDT ht)
open Found.Pnp461 (pre)
open Found.Pnp555 (Fit)
open Found.Pnp556 (swT)
open Found.Pnp557 (TV)
open Found.Pnp558 (stepL stepL_any)
open Found.Pnp597 (rT fit_rT tvs_rT tg_rT swT_terms stepL_allP stepL_allS stepL_free lv_stepL)

/-- The next-level circuit on the leaf sigma, renamed to the free variables of its vector. -/
def nxQ (t : Nat) (b : Bool) (f : LC) (n : Nat) (Ts : List DT) (sigma : Nat -> Option Bool) : LC :=
  renC (posL (freesK 0 (vecFrom sigma 0 n))) (stepL t b f (Ts.map (fun T => rT T sigma)))

theorem fit_ht (k : Nat) (sigma : Nat -> Option Bool) :
    forall (Ds : List DNF) (Ts : List DT), Fit k Ds Ts sigma -> forall T, T ∈ Ts -> ht T <= k
  | [], [], _, _, hm => nomatch hm
  | [], _ :: _, h, _, _ => nomatch h
  | _ :: _, [], _, _, hm => nomatch hm
  | _ :: Ds, _ :: Ts, h, T, hm => by
    cases hm with
    | head => exact h.1
    | tail _ h' => exact fit_ht k sigma Ds Ts h.2.2 T h'

theorem get_vecN (sigma : Nat -> Option Bool) (n x : Nat) (hx : x < n) : get (vecFrom sigma 0 n) x = sigma x := by
  rw [get_vec sigma n 0 x hx, Nat.zero_add]

def mixA (n : Nat) (a e : Nat -> Bool) (w : Nat) : Bool := match Nat.ble n w with
  | true => e w
  | false => a w

theorem ble_t : forall n w : Nat, n <= w -> Nat.ble n w = true
  | 0, _, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, w + 1, h => ble_t n w (Nat.le_of_succ_le_succ h)

theorem ble_f : forall n w : Nat, w < n -> Nat.ble n w = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, w + 1, h => ble_f n w (Nat.lt_of_succ_lt_succ h)

theorem mix_lo (n : Nat) (a e : Nat -> Bool) (w : Nat) (h : w < n) : mixA n a e w = a w := by
  show (match Nat.ble n w with
    | true => e w
    | false => a w) = a w
  rw [ble_f n w h]

theorem mix_hi (n : Nat) (a e : Nat -> Bool) (w : Nat) (h : n <= w) : mixA n a e w = e w := by
  show (match Nat.ble n w with
    | true => e w
    | false => a w) = e w
  rw [ble_t n w h]

/-- Below n the assignment extV V c, from n on the default completion of sigma: consistent with sigma. -/
theorem cons_mix (sigma : Nat -> Option Bool) (n : Nat) (c : Nat -> Bool) :
    Cons (mixA n (extV (vecFrom sigma 0 n) c) (ext sigma)) sigma := fun w x h => by
  cases Nat.lt_or_ge w n with
  | inl hl =>
    rw [mix_lo n _ _ w hl]
    have h' : get (vecFrom sigma 0 n) w = some x := by rw [get_vecN sigma n w hl]; exact h
    exact cons_ext (vecFrom sigma 0 n) c w x h'
  | inr hr =>
    rw [mix_hi n _ _ w hr]
    show (match sigma w with
      | some b => b
      | none => false) = x
    rw [h]

/-- The witness CNFs have terms of width at most k. -/
theorem wd_swT (k : Nat) (T : DT) (hT : ht T <= k) : AllT (fun u => u.length <= k) (swT T) :=
  swT_terms (fun u => u.length <= k) (fun u h => by show (negT u).length <= k; rw [len_negT]; exact h) T
    (fun u hu => Nat.le_trans (paths_width false T u hu) (Nat.le_trans (Nat.le_of_eq (Found.Pnp554.ht_eq T)) hT))

/-- One level on a leaf of the IMP-style tree, with renaming. -/
theorem layerQ (k t n : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (Ts : List DT) (hT : TV n Ts)
    (hS : AllT (InS (fun x => x < n)) f) (sigma : Nat -> Option Bool)
    (hf : Fit k (lvD (pre (t + 1) b f)) Ts sigma) (c : Nat -> Bool) :
    Lay t b (nxQ t b f n Ts sigma) /\
      AllT (fun u => Cst u /\ InS (fun x => x < stars (vecFrom sigma 0 n)) u /\ u.length <= k) (nxQ t b f n Ts sigma) /\
      (lvD (nxQ t b f n Ts sigma)).length <= (lvD f).length /\
      evC c (nxQ t b f n Ts sigma) = evC (extV (vecFrom sigma 0 n) c) f := by
  have hf' := fit_rT k sigma _ Ts hf
  obtain ⟨h1, h3⟩ := stepL_any k t b f hl _ sigma hf'
  have hin := stepL_allS _ k t b f hl _ (tvs_rT n sigma Ts hT) sigma hf'
  have hfr := stepL_free k t b f hl _ sigma (tg_rT sigma Ts) hf'
  have hwd := stepL_allP (fun u => u.length <= k) (fun u h => by show (negT u).length <= k; rw [len_negT]; exact h)
    k t b f hl _ (fun T hm => wd_swT k T (fit_ht k sigma _ _ hf' T hm)) sigma hf'
  have hfree : forall D, D ∈ lvD (stepL t b f (Ts.map (fun T => rT T sigma))) -> forall u, u ∈ D ->
      forall x, x ∈ vs u -> get (vecFrom sigma 0 n) x = none /\ x < (vecFrom sigma 0 n).length := by
    intro D hD u hu x hx
    have h4 := hin D hD u hu x hx
    rw [len_vec, get_vecN sigma n x h4.1]
    exact ⟨h4.2, h4.1⟩
  have memF : forall D, D ∈ lvD (stepL t b f (Ts.map (fun T => rT T sigma))) -> forall u, u ∈ D ->
      forall x, x ∈ vs u -> x ∈ freesK 0 (vecFrom sigma 0 n) := by
    intro D hD u hu x hx
    have h4 := freesK_mem 0 (vecFrom sigma 0 n) x (hfree D hD u hu x hx).1 (hfree D hD u hu x hx).2
    rw [Nat.zero_add] at h4
    exact h4
  refine ⟨lay_ren _ t b _ h1, ?_, ?_, ?_⟩
  · refine ren_allT _ (posL (freesK 0 (vecFrom sigma 0 n))) _ (fun D hD u hu => ⟨?_, ?_, ?_⟩)
    · apply dist_cst
      rw [vs_ren]
      exact dist_map _ (vs u) (hfr D hD u hu).2
        (fun x x' hx hx' e => posL_inj _ x x' (memF D hD u hu x hx) (memF D hD u hu x' hx') e)
    · intro y hy
      show y < stars (vecFrom sigma 0 n)
      rw [vs_ren] at hy
      have ⟨x, hx, ey⟩ := mem_map_inv _ (vs u) y hy
      rw [ey, ← freesK_len 0 (vecFrom sigma 0 n)]
      exact posL_lt _ x (memF D hD u hu x hx)
    · rw [len_ren]
      exact hwd D hD u hu
  · show (lvD (renC _ (stepL t b f (Ts.map (fun T => rT T sigma))))).length <= (lvD f).length
    rw [lv_ren]
    exact lv_stepL k t b f hl _ sigma hf'
  · show evC c (renC (posL (freesK 0 (vecFrom sigma 0 n))) (stepL t b f (Ts.map (fun T => rT T sigma)))) =
      evC (extV (vecFrom sigma 0 n) c) f
    rw [eval_ren (vecFrom sigma 0 n) c _ (fun D hD u hu x hx => (hfree D hD u hu x hx).1)]
    have e1 := evC_congr (extV (vecFrom sigma 0 n) c) (mixA n (extV (vecFrom sigma 0 n) c) (ext sigma)) _
      (fun D hD u hu x hx => (mix_lo n _ _ x (hin D hD u hu x hx).1).symm)
    have e2 := evC_congr (mixA n (extV (vecFrom sigma 0 n) c) (ext sigma)) (extV (vecFrom sigma 0 n) c) f
      (fun D hD u hu x hx => mix_lo n _ _ x (hS D hD u hu x hx))
    exact e1.trans ((h3 _ (cons_mix sigma n c)).trans e2)

end Found.Pnp598

#print axioms Found.Pnp598.fit_ht
#print axioms Found.Pnp598.get_vecN
#print axioms Found.Pnp598.ble_t
#print axioms Found.Pnp598.ble_f
#print axioms Found.Pnp598.mix_lo
#print axioms Found.Pnp598.mix_hi
#print axioms Found.Pnp598.cons_mix
#print axioms Found.Pnp598.wd_swT
#print axioms Found.Pnp598.layerQ
