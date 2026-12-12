/-
  T330 piece 474. found/Pnp474 -- the depth reduction with one fixed star set per circuit, and its
  count (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3, Lemma 3.4
  and the count of Lemma 3.6, with the random star set replaced by the least loaded one).

  At level n the star set of the circuit f is the least loaded mask (Pnp473 amin) among UM (N n)
  (d n), for the regions of the DNFs of pre f; the choices are the regions of all restrictions with
  that star set (Pnp472 grp). Every choice is a listed region of a vector of VK (N n + d n) (N n)
  (chU_mem), so the invariant of Pnp469 passes to every choice (keepU), and the choices times the
  number of masks are at most 2 cnt(M, s n) cR(N n + d n, N n) (chU_le). Hence
      |region sequences| * prod |UM (N n) (d n)| <= prod 2 cnt(M, s n) cR(N n + d n, N n)
  (seqU_count, via Pnp473 nest_len2).
    * selU, ChU, qU;
    * selU_mem, chU_mem, keepU, chU_le, seqU_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp473
import found.Pnp472
import found.Pnp469
import found.Pnp337
import found.Pnp365
import found.Pnp369
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp387
import found.Pnp391
import found.Pnp442
import found.Pnp446
import found.Pnp461
import found.Pnp464
import found.Pnp467
import found.Pnp468
import found.Pnp470
import found.Pnp471

namespace Found.Pnp474

open Found.Pnp337 (DNF)
open Found.Pnp365 (get)
open Found.Pnp369 (VK cR vk_sound)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp442 (cnt)
open Found.Pnp446 (regs)
open Found.Pnp461 (pre)
open Found.Pnp464 (nest prodB)
open Found.Pnp467 (layerA)
open Found.Pnp468 (lv_GR cnt_mono)
open Found.Pnp469 (Ok Inv St Bd Choice pre_allT lv_pre)
open Found.Pnp470 (regions_totalL)
open Found.Pnp471 (UM fill_vk)
open Found.Pnp472 (grp tot mem_grp bl_len tot_mem tot_dist um_mem)
open Found.Pnp473 (amin amin_mem amin_some avg_min nest_len2)

def selU : Option (List Bool) -> List Bool
  | none => []
  | some u => u

/-- The choices at level n: all regions of the least loaded star set. -/
def ChU (k : Nat) (b : Bool) (N d : Nat -> Nat) (n : Nat) (f : LC) : List Choice :=
  grp k (lvD (pre (n + 1) b f)) (d n)
    (selU (amin (grp k (lvD (pre (n + 1) b f)) (d n)) (UM (N n) (d n))))

def qU (N d : Nat -> Nat) (n : Nat) : Nat := (UM (N n) (d n)).length

theorem um_ne (l d : Nat) : Not (UM l d = []) := fun h0 => by
  obtain ⟨u, hu⟩ := um_mem l d
  rw [h0] at hu
  cases hu

theorem selU_mem (g : List Bool -> List Choice) (l d : Nat) :
    selU (amin g (UM l d)) ∈ UM l d /\
      (g (selU (amin g (UM l d)))).length * (UM l d).length <= (Found.Pnp446.bindL (UM l d) g).length := by
  obtain ⟨y, hy⟩ := amin_some g (UM l d) (um_ne l d)
  rw [hy]
  exact ⟨amin_mem g (UM l d) y hy, avg_min g (UM l d) y hy⟩

theorem chU_mem (k : Nat) (b : Bool) (N d : Nat -> Nat) (n : Nat) (f : LC) (x : Choice)
    (hx : x ∈ ChU k b N d n f) :
    x.1.1 ∈ VK (N n + d n) (N n) /\ (x.1.2, x.2) ∈ regs k (lvD (pre (n + 1) b f)) (get x.1.1) := by
  have hs := (selU_mem (grp k (lvD (pre (n + 1) b f)) (d n)) (N n) (d n)).1
  obtain ⟨bs, hbs, e, hr⟩ := mem_grp k _ (d n) _ x hx
  rw [e]
  exact ⟨fill_vk (N n) (d n) _ bs hs (bl_len (d n) bs hbs), hr⟩

/-- The invariant passes to every choice. -/
theorem keepU (k : Nat) (b : Bool) (N d W : Nat -> Nat) (M : Nat) (hN : forall n, N (n + 1) = N n + d n)
    (hk : forall n, k <= W n) (n : Nat) (f : LC) (x : Choice) (hi : Inv b N W M (n + 1) f)
    (hx : x ∈ ChU k b N d n f) : Inv b N W M n (St k b n f x) := by
  obtain ⟨hl, hok, hM⟩ := hi
  have hm := chU_mem k b N d n f x hx
  have hv := vk_sound _ _ x.1.1 hm.1
  have hS : AllT (InS (fun y => y < N n + d n)) f := fun D hD u hu => by
    have h1 := (hok D hD u hu).2.1
    rw [hN n] at h1
    exact h1
  obtain ⟨h1, h2⟩ := layerA k n (N n + d n) b f x.1.1 hv.1 hl hS (x.1.2, x.2) hm.2
  refine ⟨h1, fun D hD u hu => ?_, Nat.le_trans (lv_GR k n b f hl x.1.1 (x.1.2, x.2) hm.2) hM⟩
  have h3 := h2 D hD u hu
  rw [hv.2] at h3
  exact ⟨h3.1, h3.2.1, Nat.le_trans h3.2.2 (hk n)⟩

/-- The choices at level n, times the number of masks, are few. -/
theorem chU_le (k : Nat) (b : Bool) (N d W s : Nat -> Nat) (M : Nat) (hN : forall n, N (n + 1) = N n + d n)
    (hlt : forall n, N n < (k + 1) * (s n + 1)) (hA : forall n, 1 <= 16 * W (n + 1) * N n)
    (h2 : forall n, 2 * (16 * W (n + 1) * N n) <= d n)
    (n : Nat) (f : LC) (hi : Inv b N W M (n + 1) f) : (ChU k b N d n f).length * qU N d n <= Bd M N d s n := by
  obtain ⟨_, hok, hM⟩ := hi
  have hok' := pre_allT _ _ (n + 1) b f hok
  have hav := (selU_mem (grp k (lvD (pre (n + 1) b f)) (d n)) (N n) (d n)).2
  have r := regions_totalL (lvD (pre (n + 1) b f)) k (N n) (d n) (W (n + 1)) (s n) (hlt n) (hA n) (h2 n)
    (fun D hD u hu => (hok' D hD u hu).1)
    (fun D hD u hu y hy => by
      have h1 := (hok' D hD u hu).2.1 y hy
      rw [hN n] at h1
      exact h1)
    (fun D hD u hu => (hok' D hD u hu).2.2)
    (tot k (lvD (pre (n + 1) b f)) (N n) (d n))
    (Found.Pnp448.nodupB_of_dist _ Found.Pnp454.eqTR_eq _ (tot_dist k _ (N n) (d n)))
    (fun x hx => tot_mem k _ (N n) (d n) x hx)
  refine Nat.le_trans (Nat.le_trans hav r) ?_
  show 2 * (cnt (lvD (pre (n + 1) b f)).length (s n) * cR (N n + d n) (N n)) <=
    2 * (cnt M (s n) * cR (N n + d n) (N n))
  rw [lv_pre]
  obtain ⟨j, hj⟩ := Nat.le.dest hM
  have hc : cnt (lvD f).length (s n) <= cnt M (s n) := by
    rw [← hj]; exact cnt_mono (s n) _ j
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hc)

/-- The count of the region sequences with fixed star sets. -/
theorem seqU_count (k : Nat) (b : Bool) (N d W s : Nat -> Nat) (M : Nat) (hN : forall n, N (n + 1) = N n + d n)
    (hk : forall n, k <= W n)
    (hlt : forall n, N n < (k + 1) * (s n + 1)) (hA : forall n, 1 <= 16 * W (n + 1) * N n)
    (h2 : forall n, 2 * (16 * W (n + 1) * N n) <= d n) (n : Nat) (f : LC) (hi : Inv b N W M n f) :
    (nest (ChU k b N d) (St k b) n f).length * prodB (qU N d) n <= prodB (Bd M N d s) n :=
  nest_len2 (ChU k b N d) (St k b) (Inv b N W M) (qU N d) (Bd M N d s)
    (fun n f x hi hx => keepU k b N d W M hN hk n f x hi hx)
    (fun n f hi => chU_le k b N d W s M hN hlt hA h2 n f hi) n f hi

end Found.Pnp474

#print axioms Found.Pnp474.um_ne
#print axioms Found.Pnp474.selU_mem
#print axioms Found.Pnp474.chU_mem
#print axioms Found.Pnp474.keepU
#print axioms Found.Pnp474.chU_le
#print axioms Found.Pnp474.seqU_count
