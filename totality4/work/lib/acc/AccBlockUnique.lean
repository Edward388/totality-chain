/-
  lib/acc/AccBlockUnique.lean — T46 shared library, P vs NP cell 5' (round 1106, PNP_MAG 1102 plan step (3)).
  Uniqueness of block-form XOR circuits: if an XOR circuit of MOD_3 gates whose input sets are unions of blocks
  (every set has a block below K, the sets pairwise different below K) is constant on all block residues, then every
  gate is constant (block_unique). Proof: a non-constant gate of largest block count (exists_max) has a block list
  contained in no other non-constant gate's set (blkL_sub, szB_eq), so peel2 (AccBlockPeel.peel with constant gates
  allowed) makes it constant.
    exists_nc, exists_nc_t, exists_nc_f, dl_const, it_z, tI_const, peel2, blkL, szB, allU_cons, allU_tail, allU_head,
    allLt_mono, blkL_lt, blkL_in, blkL_sub, szB_le, szB_le_K, le_add_r, szB_eq, exists_max, block_unique
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlockPeel
namespace LibAccBlockUnique
set_option autoImplicit false
open LibAccDelta3 (T3 nc dl it it_succ no_two_zero)
open LibAccSubXor (ev ev_dl)
open LibAccBlockDiff (sU bump gate_diff_out gate_diff_in beq_self sU_bump_in)
open LibAccCircDiff (xsN circ circD circ_diff)
open LibAccBlockPeel (z3 ev_z D D_congr D_const tI AllLt D_circ allU tI_out tI_in xsN_single sU_zero it_nz)

/-- is some gate below r non-constant. -/
def exists_nc (t : Nat → T3) : Nat → Bool
  | 0 => false
  | r + 1 => exists_nc t r || nc (t r)

theorem exists_nc_t (t : Nat → T3) : ∀ r g, g < r → nc (t g) = true → exists_nc t r = true
  | 0, g, h, _ => absurd h (Nat.not_lt_zero g)
  | r + 1, g, h, hn => by
    show (exists_nc t r || nc (t r)) = true
    cases Nat.lt_or_ge g r with
    | inl hl => rw [exists_nc_t t r g hl hn]; rfl
    | inr hg =>
      have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst this; rw [hn]; cases exists_nc t g <;> rfl

theorem exists_nc_f (t : Nat → T3) : ∀ r, exists_nc t r = true → ∃ g, g < r ∧ nc (t g) = true
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    have h' : (exists_nc t r || nc (t r)) = true := h
    cases e : nc (t r) with
    | true => exact ⟨r, Nat.lt_succ_self r, e⟩
    | false =>
      rw [e] at h'
      have : exists_nc t r = true := by cases ex : exists_nc t r <;> rw [ex] at h' <;> first | rfl | exact Bool.noConfusion h'
      obtain ⟨g, hg, hn⟩ := exists_nc_f t r this
      exact ⟨g, Nat.lt_succ_of_lt hg, hn⟩

theorem dl_const (t : T3) (h : nc t = false) : dl t = z3 := by
  revert h
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> intro h <;> first | rfl | exact Bool.noConfusion h

theorem it_z : ∀ d, it d z3 = z3
  | 0 => rfl
  | d + 1 => it_z d

theorem tI_const (U : Nat → Nat → Bool) (t : Nat → T3) (g b : Nat) (bs : List Nat) (h : nc (t g) = false) :
    tI U t (b :: bs) g = z3 := by
  cases e : allU (U g) (b :: bs) with
  | false => exact tI_out U t g _ e
  | true =>
    rw [tI_in U t g _ e]
    show it (bs.length + 1) (t g) = z3
    rw [show bs.length + 1 = Nat.succ bs.length from rfl]
    show it bs.length (dl (t g)) = z3
    rw [dl_const (t g) h, it_z]

/-- **peel with constant gates allowed to contain the blocks.** -/
theorem peel2 (U : Nat → Nat → Bool) (t : Nat → T3) (K r : Nat) (k : Bool) (g0 b0 : Nat) (bs : List Nat)
    (hk : ∀ a, xsN (circ U t K) r a = k) (hlt : AllLt (b0 :: bs) K) (hin : allU (U g0) (b0 :: bs) = true)
    (hout : ∀ g, g < r → g ≠ g0 → allU (U g) (b0 :: bs) = false ∨ nc (t g) = false) (hg0 : g0 < r) :
    nc (t g0) = false := by
  have key : ∀ a, ev (it (bs.length + 1) (t g0)) (sU (U g0) a K) = false := fun a => by
    have e1 := D_circ U t K r (b0 :: bs) hlt a
    have e2 : D (b0 :: bs) (xsN (circ U t K) r) a = false :=
      (D_congr _ _ hk (b0 :: bs) a).trans (D_const k b0 bs a)
    rw [e2, xsN_single U (tI U t (b0 :: bs)) K g0 a r hg0 (fun g hg hn => by
        cases hout g hg hn with
        | inl h => exact tI_out U t g _ h
        | inr h => exact tI_const U t g b0 bs h),
      tI_in U t g0 _ hin] at e1
    exact e1.symm
  have hb0 : U g0 b0 = true := by
    revert hin; show (U g0 b0 && allU (U g0) bs) = true → U g0 b0 = true
    cases U g0 b0 <;> intro h <;> first | rfl | exact Bool.noConfusion h
  have k0 := key (fun _ => 0)
  rw [sU_zero] at k0
  have k1 := key (bump (fun _ => 0) b0)
  rw [sU_bump_in (U g0) (fun _ => 0) b0 hb0 K hlt.1, sU_zero] at k1
  cases hnc : nc (t g0) with
  | false => rfl
  | true =>
    cases it_nz (t g0) hnc bs.length with
    | inl h => exact absurd (h.symm.trans k0) (fun e => Bool.noConfusion e)
    | inr h => exact absurd (h.symm.trans k1) (fun e => Bool.noConfusion e)

/-- the blocks of P below K, as a list. -/
def blkL (P : Nat → Bool) : Nat → List Nat
  | 0 => []
  | K + 1 => cond (P K) (K :: blkL P K) (blkL P K)

/-- the number of blocks of P below K. -/
def szB (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | K + 1 => szB P K + cond (P K) 1 0

theorem allU_cons (P : Nat → Bool) (b : Nat) (bs : List Nat) (hb : P b = true) (h : allU P bs = true) :
    allU P (b :: bs) = true := by
  show (P b && allU P bs) = true; rw [hb, h]; rfl

theorem allU_tail (P : Nat → Bool) (b : Nat) (bs : List Nat) (h : allU P (b :: bs) = true) : allU P bs = true := by
  revert h; show (P b && allU P bs) = true → allU P bs = true
  cases P b <;> intro h <;> first | exact h | exact Bool.noConfusion h

theorem allU_head (P : Nat → Bool) (b : Nat) (bs : List Nat) (h : allU P (b :: bs) = true) : P b = true := by
  revert h; show (P b && allU P bs) = true → P b = true
  cases P b <;> intro h <;> first | rfl | exact Bool.noConfusion h

theorem allLt_mono (bs : List Nat) : ∀ K, AllLt bs K → AllLt bs (K + 1) := by
  induction bs with
  | nil => intro _ _; trivial
  | cons b bs ih => intro K h; exact ⟨Nat.lt_succ_of_lt h.1, ih K h.2⟩

theorem blkL_lt (P : Nat → Bool) : ∀ K, AllLt (blkL P K) K
  | 0 => trivial
  | K + 1 => by
    show AllLt (cond (P K) (K :: blkL P K) (blkL P K)) (K + 1)
    cases P K with
    | true => exact ⟨Nat.lt_succ_self K, allLt_mono _ K (blkL_lt P K)⟩
    | false => exact allLt_mono _ K (blkL_lt P K)

theorem blkL_in (P : Nat → Bool) : ∀ K, allU P (blkL P K) = true
  | 0 => rfl
  | K + 1 => by
    show allU P (cond (P K) (K :: blkL P K) (blkL P K)) = true
    cases e : P K with
    | true => exact allU_cons P K _ e (blkL_in P K)
    | false => exact blkL_in P K

/-- a set containing all blocks of P has at least as many blocks. -/
theorem blkL_sub (P Q : Nat → Bool) : ∀ K, allU Q (blkL P K) = true → ∀ b, b < K → P b = true → Q b = true
  | 0, _, b, hb, _ => absurd hb (Nat.not_lt_zero b)
  | K + 1, h, b, hb, hP => by
    have h' : allU Q (cond (P K) (K :: blkL P K) (blkL P K)) = true := h
    cases Nat.lt_or_ge b K with
    | inl hl =>
      cases e : P K with
      | true => rw [e] at h'; exact blkL_sub P Q K (allU_tail Q K _ h') b hl hP
      | false => rw [e] at h'; exact blkL_sub P Q K h' b hl hP
    | inr hg =>
      have : b = K := Nat.le_antisymm (Nat.le_of_lt_succ hb) hg
      subst this
      rw [hP] at h'; exact allU_head Q b _ h'

theorem szB_le (P Q : Nat → Bool) : ∀ K, (∀ b, b < K → P b = true → Q b = true) → szB P K ≤ szB Q K
  | 0, _ => Nat.le_refl 0
  | K + 1, h => by
    show szB P K + cond (P K) 1 0 ≤ szB Q K + cond (Q K) 1 0
    have ih := szB_le P Q K (fun b hb hp => h b (Nat.lt_succ_of_lt hb) hp)
    cases e : P K with
    | false => exact Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_trans ih (Nat.le_add_right _ _))
    | true => rw [h K (Nat.lt_succ_self K) e]; exact Nat.add_le_add_right ih 1

theorem szB_le_K (P : Nat → Bool) : ∀ K, szB P K ≤ K
  | 0 => Nat.le_refl 0
  | K + 1 => by
    show szB P K + cond (P K) 1 0 ≤ K + 1
    cases P K with
    | false => exact Nat.le_succ_of_le (szB_le_K P K)
    | true => exact Nat.add_le_add_right (szB_le_K P K) 1

theorem le_add_r (a b : Nat) : ∀ c, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => le_add_r a b c (Nat.le_of_succ_le_succ h)

/-- containment and equal size give equality below K. -/
theorem szB_eq (P Q : Nat → Bool) : ∀ K, (∀ b, b < K → P b = true → Q b = true) → szB Q K ≤ szB P K →
    ∀ b, b < K → Q b = P b
  | 0, _, _, b, hb => absurd hb (Nat.not_lt_zero b)
  | K + 1, h, hs, b, hb => by
    have hs' : szB Q K + cond (Q K) 1 0 ≤ szB P K + cond (P K) 1 0 := hs
    have hle := szB_le P Q K (fun b hb hp => h b (Nat.lt_succ_of_lt hb) hp)
    have hK : Q K = P K := by
      cases eP : P K with
      | true => exact h K (Nat.lt_succ_self K) eP
      | false =>
        cases eQ : Q K with
        | false => rfl
        | true =>
          rw [eP, eQ] at hs'
          exact absurd (Nat.le_trans (Nat.succ_le_succ hle) hs') (Nat.not_succ_le_self _)
    have hs2 : szB Q K ≤ szB P K := by
      rw [hK] at hs'; exact le_add_r _ _ _ hs'
    cases Nat.lt_or_ge b K with
    | inl hl => exact szB_eq P Q K (fun b hb hp => h b (Nat.lt_succ_of_lt hb) hp) hs2 b hl
    | inr hg =>
      have : b = K := Nat.le_antisymm (Nat.le_of_lt_succ hb) hg
      subst this; exact hK

/-- a non-constant gate of largest block count. -/
theorem exists_max (U : Nat → Nat → Bool) (t : Nat → T3) (K : Nat) : ∀ r, ∀ g1, g1 < r → nc (t g1) = true →
    ∃ g0, g0 < r ∧ nc (t g0) = true ∧ ∀ g, g < r → nc (t g) = true → szB (U g) K ≤ szB (U g0) K
  | 0, g1, h1, _ => absurd h1 (Nat.not_lt_zero g1)
  | r + 1, g1, h1, hn => by
    cases Nat.lt_or_ge g1 r with
    | inl hl =>
      obtain ⟨g0, hg0, hn0, hmax⟩ := exists_max U t K r g1 hl hn
      cases e : nc (t r) with
      | false =>
        refine ⟨g0, Nat.lt_succ_of_lt hg0, hn0, fun g hg hng => ?_⟩
        cases Nat.lt_or_ge g r with
        | inl h => exact hmax g h hng
        | inr h =>
          have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) h
          subst this; rw [e] at hng; exact Bool.noConfusion hng
      | true =>
        cases Nat.lt_or_ge (szB (U r) K) (szB (U g0) K) with
        | inl hlt =>
          refine ⟨g0, Nat.lt_succ_of_lt hg0, hn0, fun g hg hng => ?_⟩
          cases Nat.lt_or_ge g r with
          | inl h => exact hmax g h hng
          | inr h =>
            have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) h
            subst this; exact Nat.le_of_lt hlt
        | inr hge =>
          refine ⟨r, Nat.lt_succ_self r, e, fun g hg hng => ?_⟩
          cases Nat.lt_or_ge g r with
          | inl h => exact Nat.le_trans (hmax g h hng) hge
          | inr h =>
            have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) h
            subst this; exact Nat.le_refl _
    | inr hg =>
      have e1 : g1 = r := Nat.le_antisymm (Nat.le_of_lt_succ h1) hg
      have hnr : nc (t r) = true := e1 ▸ hn
      cases ex : exists_nc t r with
      | false =>
        refine ⟨r, Nat.lt_succ_self r, hnr, fun g hg hng => ?_⟩
        cases Nat.lt_or_ge g r with
        | inl h =>
          have hx := exists_nc_t t r g h hng
          rw [ex] at hx; exact Bool.noConfusion hx
        | inr h =>
          have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) h
          rw [this]; exact Nat.le_refl _
      | true =>
        obtain ⟨g2, hg2, hn2⟩ := exists_nc_f t r ex
        obtain ⟨g0, hg0, hn0, hmax⟩ := exists_max U t K r g2 hg2 hn2
        cases Nat.lt_or_ge (szB (U r) K) (szB (U g0) K) with
        | inl hlt =>
          refine ⟨g0, Nat.lt_succ_of_lt hg0, hn0, fun g hg hng => ?_⟩
          cases Nat.lt_or_ge g r with
          | inl h => exact hmax g h hng
          | inr h =>
            have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) h
            rw [this]; exact Nat.le_of_lt hlt
        | inr hge =>
          refine ⟨r, Nat.lt_succ_self r, hnr, fun g hg hng => ?_⟩
          cases Nat.lt_or_ge g r with
          | inl h => exact Nat.le_trans (hmax g h hng) hge
          | inr h =>
            have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) h
            rw [this]; exact Nat.le_refl _

/-- **Uniqueness of block-form XOR circuits.** If an XOR circuit of MOD_3 gates on block unions (every set has a
    block below K, sets pairwise different below K) is constant, every gate is constant. -/
theorem block_unique (U : Nat → Nat → Bool) (t : Nat → T3) (K r : Nat) (k : Bool)
    (hne : ∀ g, g < r → ∃ b, b < K ∧ U g b = true)
    (hd : ∀ g g', g < r → g' < r → g ≠ g' → (∀ b, b < K → U g b = U g' b) → False)
    (hk : ∀ a, xsN (circ U t K) r a = k) : ∀ g, g < r → nc (t g) = false := by
  intro g1 hg1
  cases hn1 : nc (t g1) with
  | false => rfl
  | true =>
    obtain ⟨g0, hg0, hn0, hmax⟩ := exists_max U t K r g1 hg1 hn1
    obtain ⟨b1, hb1, hU1⟩ := hne g0 hg0
    have hbs : blkL (U g0) K ≠ [] := by
      intro e
      have := blkL_sub (U g0) (fun _ => false) K (by rw [e]; rfl) b1 hb1 hU1
      exact Bool.noConfusion this
    revert hbs
    cases eb : blkL (U g0) K with
    | nil => intro h; exact absurd rfl h
    | cons b0 bs =>
      intro _
      have hlt : AllLt (b0 :: bs) K := eb ▸ blkL_lt (U g0) K
      have hin : allU (U g0) (b0 :: bs) = true := eb ▸ blkL_in (U g0) K
      have hp := peel2 U t K r k g0 b0 bs hk hlt hin (fun g hg hne' => by
        cases eg : nc (t g) with
        | false => exact Or.inr rfl
        | true =>
          refine Or.inl ?_
          cases ea : allU (U g) (b0 :: bs) with
          | false => rfl
          | true =>
            have hsub : ∀ b, b < K → U g0 b = true → U g b = true :=
              blkL_sub (U g0) (U g) K (eb ▸ ea)
            have heq := szB_eq (U g0) (U g) K hsub (hmax g hg eg)
            exact absurd (hd g g0 hg hg0 hne' heq) id) hg0
      rw [hn0] at hp; exact Bool.noConfusion hp

end LibAccBlockUnique

#print axioms LibAccBlockUnique.exists_nc_t
#print axioms LibAccBlockUnique.exists_nc_f
#print axioms LibAccBlockUnique.dl_const
#print axioms LibAccBlockUnique.it_z
#print axioms LibAccBlockUnique.tI_const
#print axioms LibAccBlockUnique.peel2
#print axioms LibAccBlockUnique.allU_cons
#print axioms LibAccBlockUnique.allU_tail
#print axioms LibAccBlockUnique.allU_head
#print axioms LibAccBlockUnique.allLt_mono
#print axioms LibAccBlockUnique.blkL_lt
#print axioms LibAccBlockUnique.blkL_in
#print axioms LibAccBlockUnique.blkL_sub
#print axioms LibAccBlockUnique.szB_le
#print axioms LibAccBlockUnique.szB_le_K
#print axioms LibAccBlockUnique.le_add_r
#print axioms LibAccBlockUnique.szB_eq
#print axioms LibAccBlockUnique.exists_max
#print axioms LibAccBlockUnique.block_unique
