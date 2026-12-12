/-
  T330 piece 596. found/Pnp596 -- a star set with few leaves of the IMP-style trees (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3 with the random star set
  replaced by the least loaded one, as in Pnp525, now for the IMP-style tree of Pnp572).

  gV d u lists the restrictions with star set u (Pnp471.fill u bs over all d bits bs), VA l d all of
  them over the star sets UM l d; VA l d has no repetitions (VA_dist) and lies in VK (l+d) l
  (VA_sub). The leaves over a concatenation are the sum over the parts (totL_len, len_bind_bind).
  selQ picks the star set with the fewest leaves (Pnp473.amin); with Pnp595.total_leavesV and
  Pnp513.cr_um, under the conditions of Pnp589,
      totL (gV d (selQ ...)) <= 2 * 2^d                                    (star_leaves):
  for the chosen star set the IMP-style trees of all 2^d restrictions have at most 2 * 2^d leaves.
    * gV, VA, Fp, LQ, selQ;
    * gV_dist, VA_dist, VA_sub, totL_len, ad3, len_bind_app, len_bind_bind, selQ_mem, selQ_avg, ar5,
      star_leaves.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp595
import found.Pnp525

namespace Found.Pnp596

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp368 (len_app)
open Found.Pnp369 (VK cR mem_map_inv)
open Found.Pnp439 (BL)
open Found.Pnp446 (fullP bindL mem_bindL)
open Found.Pnp448 (DistL dist_map dist_bindL)
open Found.Pnp471 (UM fill pat_fill unf_fill um_nf um_dist fill_vk)
open Found.Pnp472 (bl_len bl_dist)
open Found.Pnp473 (amin amin_mem amin_some avg_min)
open Found.Pnp474 (selU um_ne)
open Found.Pnp513 (cr_um)
open Found.Pnp514 (um_pos)
open Found.Pnp572 (seqQ)
open Found.Pnp594 (totL)
open Found.Pnp595 (total_leavesV)

/-- The restrictions with star set u. -/
def gV (d : Nat) (u : List Bool) : List (List (Option Bool)) := (BL d).map (fill u)

/-- The restrictions of all star sets with l stars and d fixed places. -/
def VA (l d : Nat) : List (List (Option Bool)) := bindL (UM l d) (gV d)

/-- The leaf paths of the IMP-style tree at a restriction. -/
def Fp (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (v : List (Option Bool)) :
    List (List (Nat × Bool)) := fullP (seqQ h k fuel Ds (get v))

/-- The leaf paths over the restrictions of one star set. -/
def LQ (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (d : Nat) (u : List Bool) :
    List (List (Nat × Bool)) := bindL (gV d u) (Fp h k fuel Ds)

/-- The star set with the fewest leaves. -/
def selQ (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (l d : Nat) : List Bool :=
  selU (amin (LQ h k fuel Ds d) (UM l d))

theorem gV_dist (l d : Nat) (u : List Bool) (hu : u ∈ UM l d) : DistL (gV d u) := by
  refine dist_map _ _ (fun bs bs' hbs hbs' e => ?_) (bl_dist d)
  have hn : Found.Pnp471.nf u = d := um_nf l d u hu
  have r1 := unf_fill u bs (by rw [hn]; exact bl_len d bs hbs)
  have r2 := unf_fill u bs' (by rw [hn]; exact bl_len d bs' hbs')
  rw [← r1, ← r2, e]

theorem VA_dist (l d : Nat) : DistL (VA l d) := by
  refine dist_bindL _ (UM l d) (um_dist l d) (fun u hu => gV_dist l d u hu) ?_
  intro u u' a b _ _ ha hb e
  obtain ⟨bs, _, ea⟩ := mem_map_inv _ _ a ha
  obtain ⟨bs', _, eb⟩ := mem_map_inv _ _ b hb
  have e2 : fill u bs = fill u' bs' := by rw [← ea, ← eb]; exact e
  rw [← pat_fill u bs, ← pat_fill u' bs', e2]

theorem VA_sub (l d : Nat) (v : List (Option Bool)) (hv : v ∈ VA l d) : v ∈ VK (l + d) l := by
  obtain ⟨u, hu, hvu⟩ := mem_bindL _ v (UM l d) hv
  obtain ⟨bs, hbs, ev⟩ := mem_map_inv _ _ v hvu
  rw [ev]
  exact fill_vk l d u bs hu (bl_len d bs hbs)

theorem totL_len (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) :
    forall V : List (List (Option Bool)), totL h k fuel Ds V = (bindL V (Fp h k fuel Ds)).length
  | [] => rfl
  | v :: V => by
    show (fullP (seqQ h k fuel Ds (get v))).length + totL h k fuel Ds V =
      (Fp h k fuel Ds v ++ bindL V (Fp h k fuel Ds)).length
    rw [len_app, totL_len h k fuel Ds V]
    rfl

theorem ad3 (a b c : Nat) : a + b + c = a + (b + c) := by lib_nat

theorem len_bind_app {α β : Type} (F : α -> List β) : forall A B : List α,
    (bindL (A ++ B) F).length = (bindL A F).length + (bindL B F).length
  | [], B => by
    show (bindL B F).length = 0 + (bindL B F).length
    exact (Nat.zero_add _).symm
  | a :: A, B => by
    show (F a ++ bindL (A ++ B) F).length = (F a ++ bindL A F).length + (bindL B F).length
    rw [len_app, len_app, len_bind_app F A B, ad3]

theorem len_bind_bind {α β γ : Type} (g : α -> List β) (F : β -> List γ) : forall U : List α,
    (bindL (bindL U g) F).length = (bindL U (fun u => bindL (g u) F)).length
  | [] => rfl
  | u :: U => by
    show (bindL (g u ++ bindL U g) F).length = (bindL (g u) F ++ bindL U (fun u => bindL (g u) F)).length
    rw [len_bind_app, len_app, len_bind_bind g F U]

theorem selQ_mem (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (l d : Nat) :
    selQ h k fuel Ds l d ∈ UM l d := by
  obtain ⟨y, hy⟩ := amin_some (LQ h k fuel Ds d) (UM l d) (um_ne l d)
  show selU (amin (LQ h k fuel Ds d) (UM l d)) ∈ UM l d
  rw [hy]
  exact amin_mem _ (UM l d) y hy

theorem selQ_avg (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (l d : Nat) :
    (LQ h k fuel Ds d (selQ h k fuel Ds l d)).length * (UM l d).length <=
      (bindL (UM l d) (LQ h k fuel Ds d)).length := by
  obtain ⟨y, hy⟩ := amin_some (LQ h k fuel Ds d) (UM l d) (um_ne l d)
  show (LQ h k fuel Ds d (selU (amin (LQ h k fuel Ds d) (UM l d)))).length * (UM l d).length <= _
  rw [hy]
  exact avg_min _ (UM l d) y hy

theorem ar5 (U P : Nat) : 2 * (U * P) = (2 * P) * U := by lib_nat

/-- For the chosen star set, the IMP-style trees of all 2^d restrictions have at most 2 * 2^d leaves. -/
theorem star_leaves (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (l d w q : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hq1 : 1 <= q) (hq : Ds.length + 1 <= q ^ (k + 1))
    (hc : 1 <= q * (w * 4 * 2) * 2 * (2 * l))
    (hd : 2 * (q * (w * 4 * 2) * 2 * (2 * l)) <= d) :
    totL h k fuel Ds (gV d (selQ h k fuel Ds l d)) <= 2 * 2 ^ d := by
  have hV := total_leavesV h hh k fuel Ds l d w q hcs hn hw hq1 hq hc hd (VA l d) (VA_dist l d) (VA_sub l d)
  rw [totL_len] at hV
  have e1 : (bindL (VA l d) (Fp h k fuel Ds)).length = (bindL (UM l d) (LQ h k fuel Ds d)).length :=
    len_bind_bind (gV d) (Fp h k fuel Ds) (UM l d)
  rw [e1, cr_um, ar5] at hV
  have ha := Nat.le_trans (selQ_avg h k fuel Ds l d) hV
  rw [totL_len]
  exact Found.Pnp101.cancel_r (um_pos l d) ha

end Found.Pnp596

#print axioms Found.Pnp596.gV_dist
#print axioms Found.Pnp596.VA_dist
#print axioms Found.Pnp596.VA_sub
#print axioms Found.Pnp596.totL_len
#print axioms Found.Pnp596.ad3
#print axioms Found.Pnp596.len_bind_app
#print axioms Found.Pnp596.len_bind_bind
#print axioms Found.Pnp596.selQ_mem
#print axioms Found.Pnp596.selQ_avg
#print axioms Found.Pnp596.ar5
#print axioms Found.Pnp596.star_leaves
