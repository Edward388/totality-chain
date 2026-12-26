/-
  lib/acc/AccB2Coef.lean — T46 shared library, P vs NP cell 5' (round 824, W65' bridge). **F_2 coefficients of the
  second count bit.** For a duplicate-free list L of input positions below n: if L has at least 3 elements, the
  coefficient of x_L in y -> b2(count of y below n) is 0 at every point (b2_big); for two distinct positions the pair
  coefficient at the all-false point is 1 (b2_pair). The weighted count at the all-false point is 0 (sw_x0).
  Extracted from AccFacetList.facet_countL and AccPairCover3 as standalone statements. Lean 4 core only, proofs by hand,
  no axioms.
-/
import lib.acc.AccMixPairCap
import lib.acc.AccPairCover3
namespace LibAccB2Coef
set_option autoImplicit false
open LibAccFacetList (memB nd subXL subXL_congr subXL_cnt cntS_off cnt_split Pm cntL beqT)
open LibAccFacetCount (cntS cntS_all)
open LibAccSubXor (cntB bne)
open LibAccSubXorTop (b2f sub_b2)
open LibAccMod2Affine (sw)

theorem sw_x0 (a : Nat → Nat) : ∀ n, sw a (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by
    show sw a (fun _ => false) n + 0 = 0
    rw [sw_x0 a n]

/-- **Coefficients of b2 on three or more positions vanish.** -/
theorem b2_big (n : Nat) (L : List Nat) (hnd : nd L = true) (hlen : 3 ≤ L.length)
    (hlt : ∀ j, memB L j = true → j < n) (x : Nat → Bool) : subXL L (fun y => b2f (cntB y n)) x = false := by
  obtain ⟨k, hk⟩ := Nat.le.dest hlen
  have hlen' : L.length = k + 3 := by rw [← hk, Nat.add_comm]
  have split : ∀ y : Nat → Bool, cntB y n = cntS (Pm L (fun _ => true)) y n + cntL L y := fun y => by
    rw [← cntS_all (fun _ => true) y n (fun _ _ => rfl)]
    exact cnt_split y n L (fun _ => true) hnd (fun j hj => ⟨rfl, hlt j hj⟩)
  refine Eq.trans (subXL_congr L _ (fun y => b2f (cntS (Pm L (fun _ => true)) y n + cntL L y)) x
    (fun y _ => by rw [split y])) ?_
  rw [subXL_cnt b2f L _ x hnd (fun y y' h => cntS_off _ L y y' h n), hlen']
  exact sub_b2 _ k

/-- **The pair coefficient of b2 is 1.** -/
theorem b2_pair (n i j : Nat) (hij : i ≠ j) (hi : i < n) (hj : j < n) :
    subXL [i, j] (fun y => b2f (cntB y n)) (fun _ => false) = true := by
  let L : List Nat := [i, j]
  have hnd : nd L = true := by
    show (!(Nat.beq i j || false) && (!false && true)) = true
    rw [bne i j hij]; rfl
  have memL : ∀ m, memB L m = true → m < n := by
    intro m hm
    have hm' : (Nat.beq m i || (Nat.beq m j || false)) = true := hm
    cases a : Nat.beq m i
    · rw [a, Bool.false_or, Bool.or_false] at hm'; rw [beqT m j hm']; exact hj
    · rw [beqT m i a]; exact hi
  have split : ∀ y : Nat → Bool, cntB y n = cntS (Pm L (fun _ => true)) y n + cntL L y := fun y => by
    rw [← cntS_all (fun _ => true) y n (fun _ _ => rfl)]
    exact cnt_split y n L (fun _ => true) hnd (fun m hm => ⟨rfl, memL m hm⟩)
  refine Eq.trans (subXL_congr L _ (fun y => b2f (cntS (Pm L (fun _ => true)) y n + cntL L y)) (fun _ => false)
    (fun y _ => by rw [split y])) ?_
  rw [subXL_cnt b2f L _ (fun _ => false) hnd (fun y y' h => cntS_off _ L y y' h n)]
  exact LibAccPairCover3.sub2_b2 _

end LibAccB2Coef

#print axioms LibAccB2Coef.sw_x0
#print axioms LibAccB2Coef.b2_big
#print axioms LibAccB2Coef.b2_pair
