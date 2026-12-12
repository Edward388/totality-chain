/-
  T330 piece 469. found/Pnp469 -- the number of region sequences of the whole depth reduction
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.4 iterated, in
  counting form).

  At level n + 1 the state is a layered circuit with n + 1 levels whose leaf terms are consistent,
  of width at most W (n + 1), on variables below N (n + 1) = N n + d n, with at most M leaves. A
  choice is a restriction vector with N n stars together with a listed region (Pnp454 allTR); the
  next state is the renamed step circuit GR (Pnp466). The invariant passes to every choice
  (keep), and the choices at level n number at most 2 * (cnt M (s n) * cR (N n + d n) (N n))
  under the parameter conditions of Pnp454 regions_total (choices_le). So the region sequences of
  the whole reduction number at most the product of these bounds (seq_count, via Pnp464 nest_len).
    * Inv, Ch, St, Bd;
    * cst_negT, pre_allT, lv_pre, keep, choices_le, seq_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp468
import found.Pnp464
import found.Pnp454
import found.Pnp337
import found.Pnp350
import found.Pnp365
import found.Pnp366
import found.Pnp369
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp387
import found.Pnp391
import found.Pnp442
import found.Pnp460
import found.Pnp461
import found.Pnp465
import found.Pnp466
import found.Pnp467

namespace Found.Pnp469

open Found.Pnp337 (Term DNF negT negL len_negT)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp369 (VK cR vk_sound mem_map_inv)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS inS_negT)
open Found.Pnp442 (cnt)
open Found.Pnp454 (allTR mem_allTR regions_total)
open Found.Pnp460 (negC)
open Found.Pnp461 (kd pre)
open Found.Pnp464 (nest prodB nest_len)
open Found.Pnp465 (allT_neg)
open Found.Pnp466 (GR)
open Found.Pnp467 (layerA)
open Found.Pnp468 (lv_neg lv_GR cnt_mono)

/-- Leaf terms: consistent, variables below N, width at most W. -/
def Ok (N W : Nat) (u : Term) : Prop := Cst u /\ InS (fun x => x < N) u /\ u.length <= W

/-- The invariant at level n. -/
def Inv (b : Bool) (N W : Nat -> Nat) (M : Nat) (n : Nat) (f : LC) : Prop :=
  Lay n b f /\ AllT (Ok (N n) (W n)) f /\ (lvD f).length <= M

abbrev Choice := (List (Option Bool) × List (Nat × Bool)) × List Bool

/-- Choices at level n: a restriction with N n stars and a listed region. -/
def Ch (k : Nat) (b : Bool) (N d : Nat -> Nat) (n : Nat) (f : LC) : List Choice :=
  allTR k (N n + d n) (N n) (lvD (pre (n + 1) b f))

/-- The next state. -/
def St (k : Nat) (b : Bool) (n : Nat) (f : LC) (x : Choice) : LC := GR k n b f x.1.1 (x.1.2, x.2)

/-- The bound on the number of choices at level n. -/
def Bd (M : Nat) (N d s : Nat -> Nat) (n : Nat) : Nat := 2 * (cnt M (s n) * cR (N n + d n) (N n))

theorem cst_negT (u : Term) (h : Cst u) : Cst (negT u) := fun l l' hl hl' e => by
  obtain ⟨l0, m0, e0⟩ := mem_map_inv negL u l hl
  obtain ⟨l1, m1, e1⟩ := mem_map_inv negL u l' hl'
  rw [e0, e1] at e
  rw [e0, e1]
  show (!l0.1) = (!l1.1)
  rw [h l0 l1 m0 m1 e]

theorem ok_negT (N W : Nat) (u : Term) (h : Ok N W u) : Ok N W (negT u) := by
  refine ⟨cst_negT u h.1, inS_negT _ u h.2.1, ?_⟩
  rw [len_negT]
  exact h.2.2

theorem pre_allT (N W t : Nat) (b : Bool) (f : LC) (h : AllT (Ok N W) f) : AllT (Ok N W) (pre t b f) := by
  unfold pre
  cases kd t b with
  | true => exact h
  | false => exact allT_neg _ (ok_negT N W) f h

theorem lv_pre (t : Nat) (b : Bool) (f : LC) : (lvD (pre t b f)).length = (lvD f).length := by
  unfold pre
  cases kd t b with
  | true => rfl
  | false => exact lv_neg f

/-- The invariant passes to every choice. -/
theorem keep (k : Nat) (b : Bool) (N d W : Nat -> Nat) (M : Nat) (hN : forall n, N (n + 1) = N n + d n)
    (hk : forall n, k <= W n) (n : Nat) (f : LC) (x : Choice) (hi : Inv b N W M (n + 1) f)
    (hx : x ∈ Ch k b N d n f) : Inv b N W M n (St k b n f x) := by
  obtain ⟨hl, hok, hM⟩ := hi
  have hm := mem_allTR k (N n + d n) (N n) _ x hx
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

/-- The choices at level n are few. -/
theorem choices_le (k : Nat) (b : Bool) (N d W s : Nat -> Nat) (M : Nat) (hN : forall n, N (n + 1) = N n + d n)
    (hlt : forall n, N n < (k + 1) * (s n + 1)) (hA : forall n, 1 <= 16 * W (n + 1) * N n)
    (h2 : forall n, 2 * (16 * W (n + 1) * N n) <= d n)
    (n : Nat) (f : LC) (hi : Inv b N W M (n + 1) f) : (Ch k b N d n f).length <= Bd M N d s n := by
  obtain ⟨_, hok, hM⟩ := hi
  have hok' := pre_allT _ _ (n + 1) b f hok
  have r := regions_total (lvD (pre (n + 1) b f)) k (N n) (d n) (W (n + 1)) (s n) (hlt n) (hA n) (h2 n)
    (fun D hD u hu => (hok' D hD u hu).1)
    (fun D hD u hu y hy => by
      have h1 := (hok' D hD u hu).2.1 y hy
      rw [hN n] at h1
      exact h1)
    (fun D hD u hu => (hok' D hD u hu).2.2)
  refine Nat.le_trans r ?_
  show 2 * (cnt (lvD (pre (n + 1) b f)).length (s n) * cR (N n + d n) (N n)) <=
    2 * (cnt M (s n) * cR (N n + d n) (N n))
  rw [lv_pre]
  obtain ⟨j, hj⟩ := Nat.le.dest hM
  have hc : cnt (lvD f).length (s n) <= cnt M (s n) := by
    rw [← hj]; exact cnt_mono (s n) _ j
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hc)

/-- The number of region sequences of the whole depth reduction. -/
theorem seq_count (k : Nat) (b : Bool) (N d W s : Nat -> Nat) (M : Nat) (hN : forall n, N (n + 1) = N n + d n)
    (hk : forall n, k <= W n)
    (hlt : forall n, N n < (k + 1) * (s n + 1)) (hA : forall n, 1 <= 16 * W (n + 1) * N n)
    (h2 : forall n, 2 * (16 * W (n + 1) * N n) <= d n) (n : Nat) (f : LC) (hi : Inv b N W M n f) :
    (nest (Ch k b N d) (St k b) n f).length <= prodB (Bd M N d s) n :=
  nest_len (Ch k b N d) (St k b) (Inv b N W M) (Bd M N d s)
    (fun n f x hi hx => keep k b N d W M hN hk n f x hi hx)
    (fun n f hi => choices_le k b N d W s M hN hlt hA h2 n f hi) n f hi

end Found.Pnp469

#print axioms Found.Pnp469.cst_negT
#print axioms Found.Pnp469.ok_negT
#print axioms Found.Pnp469.pre_allT
#print axioms Found.Pnp469.lv_pre
#print axioms Found.Pnp469.keep
#print axioms Found.Pnp469.choices_le
#print axioms Found.Pnp469.seq_count
