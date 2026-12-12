/-
  ym/SiteSum — T45C-g7d step 4b: sums over the sites of the periodic box in index coordinates.  With
  site H i = ⟨i₀ − H, i₁ − H, i₂ − H, i₃ − H⟩ (iₖ < 2H):
    sF, sF_app, sF_cat, sF_map, sF_range   list sums (foldr) and Σ_{i<n}
    sites_sF       Σ_{z ∈ sites H} f z = Σ_{i₀<2H} Σ_{i₁} Σ_{i₂} Σ_{i₃} f (site H i)
    linkIdx_site   linkIdx H (site H i) μ = idxL H i₀ i₁ i₂ i₃ μ.idx
    up_site        up H (i − H) = nxt H i − H
  Lean 4 core only, no axioms.
-/
import ym.TorusSites
import ym.TorusRefl
import ym.ExpProdE

namespace SiteSum

open LibRat LibRing Open.YangMills Open.YangMillsC TorusSh TorusSites TorusRefl ExpProdE

/-- the sum of f over a list -/
def sF {A : Type} (f : A → Q) (l : List A) : Q := l.foldr (fun x acc => ratR.add (f x) acc) ratR.zero

theorem sF_app {A : Type} (f : A → Q) : ∀ l m : List A, sF f (l ++ m) = ratR.add (sF f l) (sF f m)
  | [], m => by
    show sF f m = ratR.add ratR.zero (sF f m)
    generalize sF f m = s; lib_ring
  | x :: l, m => by
    show ratR.add (f x) (sF f (l ++ m)) = ratR.add (ratR.add (f x) (sF f l)) (sF f m)
    rw [sF_app f l m]
    generalize f x = a; generalize sF f l = b; generalize sF f m = c; lib_ring

theorem sF_cat {A B : Type} (f : B → Q) (g : A → List B) : ∀ l : List A, sF f (catL (l.map g)) = sF (fun x => sF f (g x)) l
  | [] => rfl
  | x :: l => by
    show sF f (g x ++ catL (l.map g)) = ratR.add (sF f (g x)) (sF (fun x => sF f (g x)) l)
    rw [sF_app, sF_cat f g l]

theorem sF_map {A B : Type} (f : B → Q) (g : A → B) : ∀ l : List A, sF f (l.map g) = sF (fun x => f (g x)) l
  | [] => rfl
  | x :: l => by
    show ratR.add (f (g x)) (sF f (l.map g)) = ratR.add (f (g x)) (sF (fun x => f (g x)) l)
    rw [sF_map f g l]

theorem sF_loop (f : Nat → Q) : ∀ (n : Nat) (acc : List Nat), sF f (List.range.loop n acc) = ratR.add (sumR ratR f n) (sF f acc)
  | 0, acc => by
    show sF f acc = ratR.add ratR.zero (sF f acc)
    generalize sF f acc = s; lib_ring
  | n + 1, acc => by
    show sF f (List.range.loop n (n :: acc)) = ratR.add (ratR.add (sumR ratR f n) (f n)) (sF f acc)
    rw [sF_loop f n (n :: acc)]
    show ratR.add (sumR ratR f n) (ratR.add (f n) (sF f acc)) = _
    generalize sumR ratR f n = a; generalize f n = b; generalize sF f acc = c; lib_ring

theorem sF_range (f : Nat → Q) (n : Nat) : sF f (List.range n) = sumR ratR f n := by
  show sF f (List.range.loop n []) = _
  rw [sF_loop f n []]
  show ratR.add (sumR ratR f n) ratR.zero = _
  generalize sumR ratR f n = a; lib_ring

/-- the site with index coordinates i -/
def site (H i0 i1 i2 i3 : Nat) : Site :=
  ⟨Int.ofNat i0 - Int.ofNat H, Int.ofNat i1 - Int.ofNat H, Int.ofNat i2 - Int.ofNat H, Int.ofNat i3 - Int.ofNat H⟩

theorem sF_coords (H : Nat) (f : Int → Q) : sF f (coords H) = sumR ratR (fun i => f (Int.ofNat i - Int.ofNat H)) (2 * H) := by
  unfold coords
  rw [sF_map, sF_range]

/-- **the sum over the sites in index coordinates** -/
theorem sites_sF (H : Nat) (f : Site → Q) :
    sF f (sites H) = sumR ratR (fun i0 => sumR ratR (fun i1 => sumR ratR (fun i2 => sumR ratR (fun i3 =>
      f (site H i0 i1 i2 i3)) (2 * H)) (2 * H)) (2 * H)) (2 * H) := by
  rw [sites_eq, sF_cat, sF_coords]
  refine sumR_ext ratR _ _ (fun i0 => ?_) _
  show sF f (catL ((coords H).map (blk2 H _))) = _
  rw [sF_cat, sF_coords]
  refine sumR_ext ratR _ _ (fun i1 => ?_) _
  show sF f (catL ((coords H).map (blk3 H _ _))) = _
  rw [sF_cat, sF_coords]
  refine sumR_ext ratR _ _ (fun i2 => ?_) _
  show sF f ((coords H).map (fun d => (⟨_, _, _, d⟩ : Site))) = _
  rw [sF_map, sF_coords]
  rfl

theorem sub_add_H (H i : Nat) : Int.ofNat i - Int.ofNat H + Int.ofNat H = Int.ofNat i := by lib_int

/-- **the link index of a site in index coordinates** -/
theorem linkIdx_site (H i0 i1 i2 i3 : Nat) (μ : Dir) :
    linkIdx H (site H i0 i1 i2 i3) μ = idxL H i0 i1 i2 i3 μ.idx := by
  show (((Int.toNat (Int.ofNat i0 - Int.ofNat H + Int.ofNat H) * (2 * H) + Int.toNat (Int.ofNat i1 - Int.ofNat H + Int.ofNat H))
    * (2 * H) + Int.toNat (Int.ofNat i2 - Int.ofNat H + Int.ofNat H)) * (2 * H)
    + Int.toNat (Int.ofNat i3 - Int.ofNat H + Int.ofNat H)) * 4 + μ.idx = _
  rw [toNat_c H _ i0 (sub_add_H H i0), toNat_c H _ i1 (sub_add_H H i1), toNat_c H _ i2 (sub_add_H H i2),
    toNat_c H _ i3 (sub_add_H H i3)]
  rfl

/-- **one step up in index coordinates** -/
theorem up_site (H i : Nat) : up H (Int.ofNat i - Int.ofNat H) = Int.ofNat (nxt H i) - Int.ofNat H := by
  have e := up_coord H (Int.ofNat i - Int.ofNat H) i (sub_add_H H i)
  calc up H (Int.ofNat i - Int.ofNat H) = (up H (Int.ofNat i - Int.ofNat H) + Int.ofNat H) - Int.ofNat H := by lib_int
    _ = Int.ofNat (nxt H i) - Int.ofNat H := by rw [e]

end SiteSum

#print axioms SiteSum.sF_app
#print axioms SiteSum.sF_cat
#print axioms SiteSum.sF_map
#print axioms SiteSum.sF_range
#print axioms SiteSum.sF_coords
#print axioms SiteSum.sites_sF
#print axioms SiteSum.linkIdx_site
#print axioms SiteSum.up_site
