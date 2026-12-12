/-
  ym/RectInt — T45, cycle 73 (Lad3 step 14, any compact group): the R × T rectangle in 2D, exactly.

  Link names S = Bool × Nat × Nat: (true, r, k) is H r k, (false, r, k) is V r k. Field f : S → G.
    hs r k n, vs r            the sites of a horizontal row / of a vertical row (R + 1 links)
    sitesR r0 T               all links of the R × T rectangle on rows r0 … r0+T−1, ordered
                              (vertical row r0) ++ (rectangle above) ++ (bottom row r0)
    plaqProd f r0 T           Π over its plaquettes of w(pl)
    rect_W, rect_Z            IntS (sitesR r0 T) (plaqProd · tr ρ(Wl)) f = d λ^{RT},   IntS (sitesR r0 T) plaqProd f = z^{RT}
  So ⟨W_{R×T}⟩ = d (λ/z)^{RT}: the exact 2D area law for every rectangle (any compact group with a right-invariant
  normalised one-link integral and Schur averages; SU(2) given H0).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.RectGeom

namespace RectInt

open YMChain LinkIntegral MaskSum Strip2D Sandwich AxialAlg StripAxial Peel Sites RectGeom

variable {R : Type} (K : DetChain.CRing R) {G : Type} (Gp : Grp G)

abbrev S := Bool × Nat × Nat

def Hf (f : S → G) (r k : Nat) : G := f (true, r, k)
def Vf (f : S → G) (r k : Nat) : G := f (false, r, k)

def hs (r : Nat) : Nat → Nat → List S
  | _, 0 => []
  | k, n + 1 => (true, r, k) :: hs r (k + 1) n

def vsl (r : Nat) : Nat → Nat → List S
  | _, 0 => []
  | k, n + 1 => (false, r, k) :: vsl r (k + 1) n

theorem vals_hs (f : S → G) (r : Nat) : ∀ k n, vals f (hs r k n) = xl (Hf f r) k n
  | _, 0 => rfl
  | k, n + 1 => by show f (true, r, k) :: vals f (hs r (k + 1) n) = Hf f r k :: xl (Hf f r) (k + 1) n; rw [vals_hs f r (k + 1) n]; rfl

theorem mem_hs (r : Nat) : ∀ k n (s : S), memL s (hs r k n) → s.1 = true ∧ s.2.1 = r ∧ k ≤ s.2.2
  | _, 0, _, h => h.elim
  | k, n + 1, s, h => by
    cases h with
    | inl e => rw [e]; exact ⟨rfl, rfl, Nat.le_refl k⟩
    | inr h' => have := mem_hs r (k + 1) n s h'; exact ⟨this.1, this.2.1, Nat.le_of_succ_le this.2.2⟩

theorem nodup_hs (r : Nat) : ∀ k n, nodupS (hs r k n)
  | _, 0 => trivial
  | k, n + 1 => ⟨fun h => by have := (mem_hs r (k + 1) n _ h).2.2; exact Nat.not_succ_le_self k this,
      nodup_hs r (k + 1) n⟩

theorem zip_xl (a b : Nat → G) : ∀ k n, zipMul Gp (xl a k n) (xl b k n) = xl (fun j => Gp.mul (a j) (b j)) k n
  | _, 0 => rfl
  | k, n + 1 => by show Gp.mul (a k) (b k) :: zipMul Gp (xl a (k + 1) n) (xl b (k + 1) n) = _; rw [zip_xl a b (k + 1) n]; rfl

theorem gprod_xl (r : Nat) (H : Nat → Nat → G) : ∀ k n, gprod Gp (xl (H r) k n) = hp Gp H r k n
  | _, 0 => rfl
  | k, n + 1 => by show Gp.mul (H r k) (gprod Gp (xl (H r) (k + 1) n)) = _; rw [gprod_xl r H (k + 1) n]; rfl

theorem xl_congr (a b : Nat → G) (h : ∀ j, a j = b j) : ∀ k n, xl a k n = xl b k n
  | _, 0 => rfl
  | k, n + 1 => by show a k :: xl a (k + 1) n = b k :: xl b (k + 1) n; rw [h k, xl_congr a b h (k + 1) n]

variable (Rr : Nat) (w : G → R)

def rowW (H V : Nat → Nat → G) (r : Nat) : R := wprod K w (xl (pl Gp H V r) 0 Rr)

def plaqProd (H V : Nat → Nat → G) : Nat → Nat → R
  | _, 0 => K.one
  | r0, T + 1 => K.mul (rowW K Gp Rr w H V r0) (plaqProd H V (r0 + 1) T)

/-- Frame: rows strictly above r0 determine the plaquettes from row r0+1 on. -/
theorem plaqProd_congr (H H' V : Nat → Nat → G) : ∀ (T r1 : Nat), (∀ r k, r1 ≤ r → H r k = H' r k) →
    plaqProd K Gp Rr w H V r1 T = plaqProd K Gp Rr w H' V r1 T
  | 0, _, _ => rfl
  | T + 1, r1, h => by
    show K.mul (rowW K Gp Rr w H V r1) (plaqProd K Gp Rr w H V (r1 + 1) T)
      = K.mul (rowW K Gp Rr w H' V r1) (plaqProd K Gp Rr w H' V (r1 + 1) T)
    rw [plaqProd_congr H H' V T (r1 + 1) (fun r k hr => h r k (Nat.le_of_succ_le hr))]
    congr 1
    unfold rowW
    rw [xl_congr (pl Gp H V r1) (pl Gp H' V r1) (fun j => by
      unfold pl; rw [h r1 j (Nat.le_refl _), h (r1 + 1) j (Nat.le_succ _)]) 0 Rr]

theorem plaqProd_congr2 (H H' V V' : Nat → Nat → G) (hV : ∀ r k, V r k = V' r k) : ∀ (T r1 : Nat),
    (∀ r k, r1 ≤ r → H r k = H' r k) → plaqProd K Gp Rr w H V r1 T = plaqProd K Gp Rr w H' V' r1 T
  | 0, _, _ => rfl
  | T + 1, r1, h => by
    show K.mul (rowW K Gp Rr w H V r1) (plaqProd K Gp Rr w H V (r1 + 1) T)
      = K.mul (rowW K Gp Rr w H' V' r1) (plaqProd K Gp Rr w H' V' (r1 + 1) T)
    rw [plaqProd_congr2 H H' V V' hV T (r1 + 1) (fun r k hr => h r k (Nat.le_of_succ_le hr))]
    congr 1
    unfold rowW
    rw [xl_congr (pl Gp H V r1) (pl Gp H' V' r1) (fun j => by
      unfold pl; rw [h r1 j (Nat.le_refl _), h (r1 + 1) j (Nat.le_succ _), hV, hV]) 0 Rr]

theorem len_hs (r : Nat) : ∀ k n, (hs r k n).length = n
  | _, 0 => rfl
  | k, n + 1 => congrArg Nat.succ (len_hs r (k + 1) n)

theorem rgt_congr (V V' : Nat → Nat → G) (h : ∀ r k, V r k = V' r k) : ∀ r0 T, rgt Gp Rr V r0 T = rgt Gp Rr V' r0 T
  | _, 0 => rfl
  | r0, T + 1 => by show Gp.mul (V r0 Rr) (rgt Gp Rr V (r0 + 1) T) = Gp.mul (V' r0 Rr) (rgt Gp Rr V' (r0 + 1) T); rw [h, rgt_congr V V' h (r0 + 1) T]

theorem linv_congr (V V' : Nat → Nat → G) (h : ∀ r k, V r k = V' r k) : ∀ r0 T, linv Gp V r0 T = linv Gp V' r0 T
  | _, 0 => rfl
  | r0, T + 1 => by show Gp.mul (linv Gp V (r0 + 1) T) (Gp.inv (V r0 0)) = Gp.mul (linv Gp V' (r0 + 1) T) (Gp.inv (V' r0 0)); rw [h, linv_congr V V' h (r0 + 1) T]

theorem hinv_congr (H H' : Nat → Nat → G) (r : Nat) (h : ∀ k, H r k = H' r k) : ∀ n, hinv Gp H r n = hinv Gp H' r n
  | 0 => rfl
  | n + 1 => by show Gp.mul (Gp.inv (H r n)) (hinv Gp H r n) = Gp.mul (Gp.inv (H' r n)) (hinv Gp H' r n); rw [h, hinv_congr H H' r h n]

theorem Hf_upd (f : S → G) (r0 k' : Nat) (g : G) (r k : Nat) (hr : r ≠ r0) : Hf (upd f (true, r0, k') g) r k = Hf f r k :=
  ineg (fun e => hr (congrArg (fun p : S => p.2.1) e))

theorem Vf_upd (f : S → G) (r0 k' : Nat) (g : G) (r k : Nat) : Vf (upd f (true, r0, k') g) r k = Vf f r k :=
  show (if ((false, r, k) : S) = (true, r0, k') then g else f (false, r, k)) = f (false, r, k) from
    ineg (fun e => Bool.noConfusion (congrArg (fun p : S => p.1) e))

section
variable {ι : Type} [DecidableEq ι] (ρ : G → ι → ι → R) (idx : List ι)

def trW (f : S → G) (r0 T : Nat) : R := sumK K (fun i => ρ (Wl Gp Rr (Hf f) (Vf f) r0 T) i i) idx

def sitesR (r0 : Nat) : Nat → List S
  | 0 => hs r0 0 Rr
  | T + 1 => vsl r0 0 (Rr + 1) ++ (sitesR (r0 + 1) T ++ hs r0 0 Rr)

variable (μ : (G → R) → R) (hμ : Lin K μ) (hμ1 : μ (fun _ => K.one) = K.one)
  (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
  (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
  (hone : ∀ i j, ρ Gp.one i j = delta K i j)
  (lam z : R) (hschur : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k))
  (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i) (hz : μ w = z)

/-- **One row.** -/
theorem row_step (hμ : Lin K μ) (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j)
    (lam : R) (hschur : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k))
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i)
    (r0 T : Nat) (f : S → G) :
    IntS μ (hs r0 0 Rr) (fun f' => K.mul (plaqProd K Gp Rr w (Hf f') (Vf f') r0 (T + 1)) (trW K Gp Rr ρ idx f' r0 (T + 1))) f
      = K.mul (pwR K lam Rr) (K.mul (plaqProd K Gp Rr w (Hf f) (Vf f) (r0 + 1) T) (trW K Gp Rr ρ idx f (r0 + 1) T)) := by
  let Xs : (S → G) → List G := fun f' => xl (Xb Gp (Hf f') (Vf f') r0) 0 Rr
  let Q : (S → G) → G := fun f' => Gp.mul (rgt Gp Rr (Vf f') r0 (T + 1))
    (Gp.mul (hinv Gp (Hf f') (r0 + (T + 1)) Rr) (linv Gp (Vf f') r0 (T + 1)))
  let F : (S → G) → List G → R := fun f' c => K.mul (plaqProd K Gp Rr w (Hf f') (Vf f') (r0 + 1) T)
    (K.mul (wprod K w (zipMul Gp c ((Xs f').map Gp.inv))) (sumK K (fun i => ρ (Gp.mul (gprod Gp c) (Q f')) i i) idx))
  -- the integrand in the form F f' (vals f' row)
  have hform : ∀ f', K.mul (plaqProd K Gp Rr w (Hf f') (Vf f') r0 (T + 1)) (trW K Gp Rr ρ idx f' r0 (T + 1))
      = F f' (vals f' (hs r0 0 Rr)) := by
    intro f'
    rw [vals_hs]
    show K.mul (K.mul (rowW K Gp Rr w (Hf f') (Vf f') r0) (plaqProd K Gp Rr w (Hf f') (Vf f') (r0 + 1) T)) _ = _
    have e1 : rowW K Gp Rr w (Hf f') (Vf f') r0 = wprod K w (zipMul Gp (xl (Hf f' r0) 0 Rr) ((Xs f').map Gp.inv)) := by
      unfold rowW
      rw [xl_map_inv, zip_xl]
      rw [xl_congr _ _ (fun j => pl_X Gp (Hf f') (Vf f') r0 j) 0 Rr]
    have e2 : trW K Gp Rr ρ idx f' r0 (T + 1) = sumK K (fun i => ρ (Gp.mul (gprod Gp (xl (Hf f' r0) 0 Rr)) (Q f')) i i) idx := by
      unfold trW Wl
      rw [gprod_xl]
    rw [e1, e2, K.mul_comm (wprod K w _) (plaqProd K Gp Rr w _ _ _ _), K.mul_assoc]
  rw [IntS_ext K μ hμ _ _ _ hform]
  -- F does not depend on the bottom row
  have hind : ∀ s, memL s (hs r0 0 Rr) → ∀ f' g c, F (upd f' s g) c = F f' c := by
    intro s hs' f' g c
    have hm := mem_hs r0 0 Rr s hs'
    obtain ⟨b, r, k⟩ := s
    simp only at hm
    obtain ⟨hb, hrr, _⟩ := hm
    rw [hb, hrr]
    have hH : ∀ r' k', r0 + 1 ≤ r' → Hf (upd f' (true, r0, k) g) r' k' = Hf f' r' k' :=
      fun r' k' h' => Hf_upd f' r0 k g r' k' (fun e => by rw [e] at h'; exact Nat.not_succ_le_self r0 h')
    have hV : ∀ r' k', Vf (upd f' (true, r0, k) g) r' k' = Vf f' r' k' := fun r' k' => Vf_upd f' r0 k g r' k'
    show K.mul (plaqProd K Gp Rr w (Hf (upd f' (true, r0, k) g)) (Vf (upd f' (true, r0, k) g)) (r0 + 1) T) _ = _
    show K.mul (plaqProd K Gp Rr w (Hf (upd f' (true, r0, k) g)) (Vf (upd f' (true, r0, k) g)) (r0 + 1) T)
        (K.mul (wprod K w (zipMul Gp c ((xl (Xb Gp (Hf (upd f' (true, r0, k) g)) (Vf (upd f' (true, r0, k) g)) r0) 0 Rr).map Gp.inv)))
          (sumK K (fun i => ρ (Gp.mul (gprod Gp c) (Gp.mul (rgt Gp Rr (Vf (upd f' (true, r0, k) g)) r0 (T + 1))
            (Gp.mul (hinv Gp (Hf (upd f' (true, r0, k) g)) (r0 + (T + 1)) Rr) (linv Gp (Vf (upd f' (true, r0, k) g)) r0 (T + 1))))) i i) idx))
      = K.mul (plaqProd K Gp Rr w (Hf f') (Vf f') (r0 + 1) T)
        (K.mul (wprod K w (zipMul Gp c ((xl (Xb Gp (Hf f') (Vf f') r0) 0 Rr).map Gp.inv)))
          (sumK K (fun i => ρ (Gp.mul (gprod Gp c) (Gp.mul (rgt Gp Rr (Vf f') r0 (T + 1))
            (Gp.mul (hinv Gp (Hf f') (r0 + (T + 1)) Rr) (linv Gp (Vf f') r0 (T + 1))))) i i) idx))
    rw [plaqProd_congr2 K Gp Rr w _ (Hf f') _ (Vf f') hV T (r0 + 1) hH,
      xl_congr (Xb Gp (Hf (upd f' (true, r0, k) g)) (Vf (upd f' (true, r0, k) g)) r0) (Xb Gp (Hf f') (Vf f') r0)
        (fun j => by unfold Xb; rw [hV, hV, hH (r0 + 1) j (Nat.le_refl _)]) 0 Rr,
      rgt_congr Gp Rr _ (Vf f') hV, linv_congr Gp _ (Vf f') hV,
      hinv_congr Gp _ (Hf f') (r0 + (T + 1)) (fun k' => hH _ k' (by rw [← Nat.add_assoc]; exact Nat.succ_le_succ (Nat.le_add_right r0 T))) Rr]
  rw [IntS_row K μ hμ (hs r0 0 Rr) F (nodup_hs r0 0 Rr) hind f, len_hs]
  show It μ Rr (fun c => K.mul (plaqProd K Gp Rr w (Hf f) (Vf f) (r0 + 1) T)
    (K.mul (wprod K w (zipMul Gp c ((Xs f).map Gp.inv))) (sumK K (fun i => ρ (Gp.mul (gprod Gp c) (Q f)) i i) idx))) = _
  rw [It_smul K μ hμ]
  have pl' := peel K Gp μ hμ hr ρ idx hom hone w lam hschur hsel1 (Xs f) (Q f)
  have hlen : (Xs f).length = Rr := len_xl _ 0 Rr
  rw [hlen] at pl'
  rw [pl']
  have pid := peel_id Gp Rr (Hf f) (Vf f) r0 T
  show K.mul _ (K.mul (pwR K lam Rr) (sumK K (fun i => ρ (Gp.mul (gprod Gp (xl (Xb Gp (Hf f) (Vf f) r0) 0 Rr))
    (Gp.mul (rgt Gp Rr (Vf f) r0 (T + 1)) (Gp.mul (hinv Gp (Hf f) (r0 + (T + 1)) Rr) (linv Gp (Vf f) r0 (T + 1))))) i i) idx)) = _
  rw [pid, tr_conj K Gp ρ idx hom hone hsel1]
  unfold trW
  rw [← K.mul_assoc, K.mul_comm (plaqProd K Gp Rr w _ _ _ _) (pwR K lam Rr), K.mul_assoc]

theorem row_stepZ (hμ : Lin K μ) (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
    (z : R) (hz : μ w = z) (r0 T : Nat) (f : S → G) :
    IntS μ (hs r0 0 Rr) (fun f' => plaqProd K Gp Rr w (Hf f') (Vf f') r0 (T + 1)) f
      = K.mul (pwR K z Rr) (plaqProd K Gp Rr w (Hf f) (Vf f) (r0 + 1) T) := by
  let Xs : (S → G) → List G := fun f' => xl (Xb Gp (Hf f') (Vf f') r0) 0 Rr
  let F : (S → G) → List G → R := fun f' c => K.mul (plaqProd K Gp Rr w (Hf f') (Vf f') (r0 + 1) T)
    (wprod K w (zipMul Gp c ((Xs f').map Gp.inv)))
  have hform : ∀ f', plaqProd K Gp Rr w (Hf f') (Vf f') r0 (T + 1) = F f' (vals f' (hs r0 0 Rr)) := by
    intro f'
    rw [vals_hs]
    show K.mul (rowW K Gp Rr w (Hf f') (Vf f') r0) (plaqProd K Gp Rr w (Hf f') (Vf f') (r0 + 1) T) = _
    have e1 : rowW K Gp Rr w (Hf f') (Vf f') r0 = wprod K w (zipMul Gp (xl (Hf f' r0) 0 Rr) ((Xs f').map Gp.inv)) := by
      unfold rowW
      rw [xl_map_inv, zip_xl]
      rw [xl_congr _ _ (fun j => pl_X Gp (Hf f') (Vf f') r0 j) 0 Rr]
    rw [e1, K.mul_comm]
  rw [IntS_ext K μ hμ _ _ _ hform]
  have hind : ∀ s, memL s (hs r0 0 Rr) → ∀ f' g c, F (upd f' s g) c = F f' c := by
    intro s hs' f' g c
    have hm := mem_hs r0 0 Rr s hs'
    obtain ⟨b, r, k⟩ := s
    simp only at hm
    obtain ⟨hb, hrr, _⟩ := hm
    rw [hb, hrr]
    have hH : ∀ r' k', r0 + 1 ≤ r' → Hf (upd f' (true, r0, k) g) r' k' = Hf f' r' k' :=
      fun r' k' h' => Hf_upd f' r0 k g r' k' (fun e => by rw [e] at h'; exact Nat.not_succ_le_self r0 h')
    have hV : ∀ r' k', Vf (upd f' (true, r0, k) g) r' k' = Vf f' r' k' := fun r' k' => Vf_upd f' r0 k g r' k'
    show K.mul (plaqProd K Gp Rr w (Hf (upd f' (true, r0, k) g)) (Vf (upd f' (true, r0, k) g)) (r0 + 1) T)
        (wprod K w (zipMul Gp c ((xl (Xb Gp (Hf (upd f' (true, r0, k) g)) (Vf (upd f' (true, r0, k) g)) r0) 0 Rr).map Gp.inv)))
      = K.mul (plaqProd K Gp Rr w (Hf f') (Vf f') (r0 + 1) T) (wprod K w (zipMul Gp c ((xl (Xb Gp (Hf f') (Vf f') r0) 0 Rr).map Gp.inv)))
    rw [plaqProd_congr2 K Gp Rr w _ (Hf f') _ (Vf f') hV T (r0 + 1) hH,
      xl_congr (Xb Gp (Hf (upd f' (true, r0, k) g)) (Vf (upd f' (true, r0, k) g)) r0) (Xb Gp (Hf f') (Vf f') r0)
        (fun j => by unfold Xb; rw [hV, hV, hH (r0 + 1) j (Nat.le_refl _)]) 0 Rr]
  rw [IntS_row K μ hμ (hs r0 0 Rr) F (nodup_hs r0 0 Rr) hind f, len_hs]
  show It μ Rr (fun c => K.mul (plaqProd K Gp Rr w (Hf f) (Vf f) (r0 + 1) T) (wprod K w (zipMul Gp c ((Xs f).map Gp.inv)))) = _
  rw [It_smul K μ hμ]
  have pz := peelZ K Gp μ hμ hr w z hz (Xs f)
  have hlen : (Xs f).length = Rr := len_xl _ 0 Rr
  rw [hlen] at pz
  rw [pz, K.mul_comm]

theorem indep_const (ss : List S) (c : R) : Sites.Indep ss (fun _ : S → G => c) := fun _ _ _ _ => rfl

/-- **Wilson loop of the R × T rectangle.** -/
theorem rect_W (hμ : Lin K μ) (hμ1 : μ (fun _ => K.one) = K.one)
    (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j)
    (lam : R) (hschur : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k))
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i) :
    ∀ (T r0 : Nat) (f : S → G),
      IntS μ (sitesR Rr r0 T) (fun f' => K.mul (plaqProd K Gp Rr w (Hf f') (Vf f') r0 T) (trW K Gp Rr ρ idx f' r0 T)) f
        = K.mul (sumK K (fun _ => K.one) idx) (pwR K lam (Rr * T))
  | 0, r0, f => by
    have e : ∀ f' : S → G, K.mul (plaqProd K Gp Rr w (Hf f') (Vf f') r0 0) (trW K Gp Rr ρ idx f' r0 0)
        = K.mul (sumK K (fun _ => K.one) idx) (pwR K lam (Rr * 0)) := by
      intro f'
      show K.mul K.one (sumK K (fun i => ρ (Wl Gp Rr (Hf f') (Vf f') r0 0) i i) idx) = K.mul _ K.one
      rw [K.one_mul, Wl_zero, K.mul_comm, K.one_mul]
      exact sumK_ext K _ _ (fun i => by rw [hone]; exact ip rfl) idx
    rw [IntS_ext K μ hμ _ _ _ e]
    exact IntS_const K μ hμ hμ1 _ _ (indep_const _ _) f
  | T + 1, r0, f => by
    show IntS μ (vsl r0 0 (Rr + 1) ++ (sitesR Rr (r0 + 1) T ++ hs r0 0 Rr)) _ f = _
    rw [IntS_app K μ hμ, IntS_ext K μ hμ _ _ _ (fun f2 => IntS_app K μ hμ _ _ _ f2)]
    rw [IntS_ext K μ hμ _ _ _ (fun f2 => IntS_ext K μ hμ _ _ _ (fun f3 =>
      row_step K Gp Rr w ρ idx μ hμ hr hom hone lam hschur hsel1 r0 T f3) f2)]
    rw [IntS_ext K μ hμ _ _ _ (fun f2 => IntS_smul K μ hμ _ (fun _ => pwR K lam Rr) _ (indep_const _ _) f2)]
    rw [IntS_ext K μ hμ _ _ _ (fun f2 => by rw [rect_W hμ hμ1 hr hom hone lam hschur hsel1 T (r0 + 1) f2])]
    rw [IntS_const K μ hμ hμ1 _ _ (indep_const _ _) f]
    rw [Nat.mul_succ, GKS.pwR_add, ← K.mul_assoc, K.mul_comm (pwR K lam Rr), K.mul_assoc, K.mul_comm (pwR K lam Rr)]

/-- **Partition function of the R × T rectangle.** -/
theorem rect_Z (hμ : Lin K μ) (hμ1 : μ (fun _ => K.one) = K.one)
    (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f) (z : R) (hz : μ w = z) :
    ∀ (T r0 : Nat) (f : S → G),
      IntS μ (sitesR Rr r0 T) (fun f' => plaqProd K Gp Rr w (Hf f') (Vf f') r0 T) f = pwR K z (Rr * T)
  | 0, r0, f => IntS_const K μ hμ hμ1 _ _ (indep_const _ _) f
  | T + 1, r0, f => by
    show IntS μ (vsl r0 0 (Rr + 1) ++ (sitesR Rr (r0 + 1) T ++ hs r0 0 Rr)) _ f = _
    rw [IntS_app K μ hμ, IntS_ext K μ hμ _ _ _ (fun f2 => IntS_app K μ hμ _ _ _ f2)]
    rw [IntS_ext K μ hμ _ _ _ (fun f2 => IntS_ext K μ hμ _ _ _ (fun f3 =>
      row_stepZ K Gp Rr w μ hμ hr z hz r0 T f3) f2)]
    rw [IntS_ext K μ hμ _ _ _ (fun f2 => IntS_smul K μ hμ _ (fun _ => pwR K z Rr) _ (indep_const _ _) f2)]
    rw [IntS_ext K μ hμ _ _ _ (fun f2 => by rw [rect_Z hμ hμ1 hr z hz T (r0 + 1) f2])]
    rw [IntS_const K μ hμ hμ1 _ _ (indep_const _ _) f]
    rw [Nat.mul_succ, GKS.pwR_add, K.mul_comm]

end

end RectInt

#print axioms RectInt.nodup_hs
#print axioms RectInt.plaqProd_congr
#print axioms RectInt.row_step
#print axioms RectInt.rect_W
#print axioms RectInt.rect_Z
