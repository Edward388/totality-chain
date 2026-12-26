/-
  T330 piece 2862. found/Pnp2862 -- W53s attack (X3), path (M2): the rank filter on a restriction.
  Fixing the inputs m, ..., m + d - 1 to 1 (Pnp2704.ext, rg) keeps separation (sep_rg) and periodicity (per_rg) and
  keeps the gate masks (the coefficients are unchanged), so only the rank of the masks on the m free inputs
  counts: w53_rank applies on the restriction with a basis bs of the masks below m (w53_rank_rg). With the input
  permutations of Pnp2825/2827 any m free inputs can be chosen; a superpolynomial bound needs a choice of m free
  inputs on which the masks have rank o(m), together with the mod 2 condition h2 there.
    * mem_map_rg, per_rg, len_map_rg, sep_rg, inspan_rg, w53_rank_rg.
  CIC dependence: none.
-/
import found.Pnp2860
import found.Pnp2839
namespace Found.Pnp2862
set_option autoImplicit false
open Found.Pnp2579 (Gate)
open Found.Pnp2852 (allZ)
open Found.Pnp2854 (gm)
open Found.Pnp2704 (ext rg)

theorem mem_map_rg (m d : Nat) : forall (gs : List Gate) (h : Gate), List.Mem h (gs.map (rg m d)) ->
    Exists fun g => List.Mem g gs /\ h = rg m d g
  | [], _, hm => nomatch hm
  | g :: gs, h, hm => by
    cases hm with
    | head => exact ⟨g, .head _, rfl⟩
    | tail _ h' =>
      obtain ⟨g', hg', e⟩ := mem_map_rg m d gs h h'
      exact ⟨g', .tail _ hg', e⟩

theorem per_rg (m d : Nat) (gs : List Gate) (hp : Found.Pnp2678.Per gs) : Found.Pnp2678.Per (gs.map (rg m d)) := by
  intro h hm v
  obtain ⟨g, hg, e⟩ := mem_map_rg m d gs h hm
  subst e
  show g.2 (v + 6 + Found.Pnp2704.tl g.1 m d) = g.2 (v + Found.Pnp2704.tl g.1 m d)
  rw [Nat.add_right_comm]
  exact hp g hg _

theorem len_map_rg (m d : Nat) : forall gs : List Gate, (gs.map (rg m d)).length = gs.length
  | [] => rfl
  | _ :: gs => congrArg (· + 1) (len_map_rg m d gs)

theorem sep_rg (m d : Nat) (gs : List Gate) (hs : Found.Pnp2678.Sep (m + d) gs) : Found.Pnp2678.Sep m (gs.map (rg m d)) := by
  intro x y hx hy
  have q := hs (ext m x) (ext m y) (by rw [Found.Pnp2704.and_ext]; exact hx) (by rw [Found.Pnp2704.and_ext]; exact hy)
  rw [Found.Pnp2704.cnt_rg, Found.Pnp2704.cnt_rg] at q
  exact q

theorem inspan_rg (m d : Nat) (bs : List (Nat -> Bool)) (gs : List Gate) (h : Found.Pnp2860.InSpan m bs gs) :
    Found.Pnp2860.InSpan m bs (gs.map (rg m d)) := by
  intro g' hm
  obtain ⟨g, hg, e⟩ := mem_map_rg m d gs g' hm
  subst e
  exact h g hg

/-- **The rank filter on a restriction with m free inputs.** -/
theorem w53_rank_rg (m d : Nat) (gs : List Gate) (hp : Found.Pnp2678.Per gs) (hs : Found.Pnp2678.Sep (m + d) gs)
    (bs : List (Nat -> Bool)) (hsp : Found.Pnp2860.InSpan m bs gs)
    (h2 : forall y, allZ m y (gm (gs.map (rg m d))) = true -> LibAccDagAnd.andB y m = false ->
      Found.Pnp2832.cut2 m (gs.map (rg m d)) y = false) :
    2 ^ m ≤ 2 ^ bs.length * (1 + ((1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) +
      (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) * (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))))) := by
  have q := Found.Pnp2860.w53_rank m (gs.map (rg m d)) (per_rg m d gs hp) (sep_rg m d gs hs) bs (inspan_rg m d bs gs hsp) h2
  rw [len_map_rg] at q
  exact q

end Found.Pnp2862

#print axioms Found.Pnp2862.mem_map_rg
#print axioms Found.Pnp2862.per_rg
#print axioms Found.Pnp2862.len_map_rg
#print axioms Found.Pnp2862.sep_rg
#print axioms Found.Pnp2862.inspan_rg
#print axioms Found.Pnp2862.w53_rank_rg
