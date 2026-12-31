/-
  lib/acc/AccGTNorKill.lean — T46 shared library, P vs NP cell 5' (round 1673, route (n1) step 2): killing the zero
  test of a gate in one block of the Grolmusz–Tardos cube. For the weight vector wN of a gate and block r, a mask w
  kills the zero test (killN) when every masked position of block r has weight 0, or some unmasked position of block r
  has positive weight. Some mask with m trues out of B always kills (killN_exists, needs m < B; avoid_mask builds a mask
  that leaves a given position out), and a killed zero test does not depend on coordinate r of the cube (nor_indep):
  in the first case flipping y_r changes only positions of weight 0, in the second the test is false on the whole cube
  (AccGTNor.nor_zero).
    maskL_ne, avoid_mask, killN, anyR_false, killN_exists, linF_congr0, sg_eq_r, NT, nor_indep
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTNor
namespace LibAccGTNorKill
set_option autoImplicit false
open LibMod (md dv)
open LibAccGTClust (linF bv upd)
open LibAccGTMask (maskL maskAt)
open LibAccGTSigma (sg sg_blk allQ allQ_spec allQ_of)
open LibAccGTExp (zL xx zL_flip anyR anyR_of firstR firstR_spec)
open LibAccPSimple (Indep flipAt)

theorem maskL_ne : ∀ B k, k ≤ B → ∃ w, w ∈ maskL B k
  | 0, 0, _ => ⟨[], List.Mem.head _⟩
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | B + 1, 0, _ => by
    obtain ⟨w, hw⟩ := maskL_ne B 0 (Nat.zero_le B)
    exact ⟨false :: w, LibList.mem_map_of' (List.cons false) hw⟩
  | B + 1, k + 1, h => by
    obtain ⟨w, hw⟩ := maskL_ne B k (Nat.le_of_succ_le_succ h)
    exact ⟨true :: w, LibList.mem_append_r _ (LibList.mem_map_of' (List.cons true) hw)⟩

/-- **a mask with k trues that leaves position u out.** -/
theorem avoid_mask : ∀ B k u, k < B → u < B → ∃ w, w ∈ maskL B k ∧ maskAt w u = false
  | 0, _, u, _, hu => absurd hu (Nat.not_lt_zero u)
  | B + 1, k, u, hk, hu => by
    cases u with
    | zero =>
      cases k with
      | zero =>
        obtain ⟨w, hw⟩ := maskL_ne B 0 (Nat.zero_le B)
        exact ⟨false :: w, LibList.mem_map_of' (List.cons false) hw, rfl⟩
      | succ k =>
        obtain ⟨w, hw⟩ := maskL_ne B (k + 1) (Nat.le_of_succ_le_succ hk)
        exact ⟨false :: w, LibList.mem_append_l _ (LibList.mem_map_of' (List.cons false) hw), rfl⟩
    | succ u =>
      have hu' : u < B := Nat.lt_of_succ_lt_succ hu
      cases k with
      | zero =>
        obtain ⟨w, hw, hm⟩ := avoid_mask B 0 u (Nat.lt_of_le_of_lt (Nat.zero_le u) hu') hu'
        exact ⟨false :: w, LibList.mem_map_of' (List.cons false) hw, hm⟩
      | succ k =>
        obtain ⟨w, hw, hm⟩ := avoid_mask B k u (Nat.lt_of_succ_lt_succ hk) hu'
        exact ⟨true :: w, LibList.mem_append_r _ (LibList.mem_map_of' (List.cons true) hw), hm⟩

/-- the kill test of the zero test of weight vector wN in block r by mask w. -/
def killN (B : Nat) (wN : Nat → Nat) (r : Nat) (w : List Bool) : Bool :=
  allQ (fun u => !(maskAt w u) || Nat.beq (wN (B * r + u)) 0) B ||
    anyR (fun u => !(maskAt w u) && !(Nat.beq (wN (B * r + u)) 0)) B

theorem anyR_false (p : Nat → Bool) (L : Nat) (h : anyR p L = false) : ∀ r, r < L → p r = false := fun r hr => by
  cases hp : p r with
  | false => rfl
  | true => rw [anyR_of p L ⟨r, hr, hp⟩] at h; exact Bool.noConfusion h

/-- **some candidate kills the zero test.** -/
theorem killN_exists (m B : Nat) (hmB : m < B) (wN : Nat → Nat) (r : Nat) :
    ∃ w, w ∈ maskL B m ∧ killN B wN r w = true := by
  cases hA : anyR (fun u => !(Nat.beq (wN (B * r + u)) 0)) B with
  | true =>
    obtain ⟨h1, h2⟩ := firstR_spec _ B hA
    obtain ⟨w, hw, hm⟩ := avoid_mask B m _ hmB h1
    refine ⟨w, hw, ?_⟩
    have h3 := anyR_of (fun u => !(maskAt w u) && !(Nat.beq (wN (B * r + u)) 0)) B
      ⟨_, h1, by show (!(maskAt w _) && !(Nat.beq (wN (B * r + _)) 0)) = true; rw [hm, h2]; rfl⟩
    show (allQ _ B || anyR _ B) = true
    rw [h3]
    exact Bool.or_true _
  | false =>
    obtain ⟨w, hw⟩ := maskL_ne B m (Nat.le_of_lt hmB)
    refine ⟨w, hw, ?_⟩
    have h3 := allQ_of (fun u => !(maskAt w u) || Nat.beq (wN (B * r + u)) 0) B (fun u hu => by
      have e := anyR_false _ B hA u hu
      show (!(maskAt w u) || Nat.beq (wN (B * r + u)) 0) = true
      revert e
      cases Nat.beq (wN (B * r + u)) 0
      · intro e; exact Bool.noConfusion e
      · intro _; exact Bool.or_true _)
    show (allQ _ B || anyR _ B) = true
    rw [h3]
    rfl

theorem linF_congr0 (a : Nat → Nat) (x x' : Nat → Bool) : ∀ N, (∀ n, n < N → a n = 0 ∨ x n = x' n) →
    linF a x N = linF a x' N
  | 0, _ => rfl
  | N + 1, h => by
    show linF a x N + a N * bv (x N) = linF a x' N + a N * bv (x' N)
    rw [linF_congr0 a x x' N (fun n hn => h n (Nat.lt_succ_of_lt hn))]
    cases h N (Nat.lt_succ_self N) with
    | inl e => rw [e, Nat.zero_mul, Nat.zero_mul]
    | inr e => rw [e]

/-- a position read as class r < L lies in block r under a true mask entry. -/
theorem sg_eq_r (B L : Nat) (ch : Nat → List Bool) (r n : Nat) (hr : r < L) (h : sg B L ch n = r) :
    dv B n = r ∧ maskAt (ch r) (md B n) = true := by
  revert h
  show cond (maskAt (ch (dv B n)) (md B n)) (dv B n) L = r → _
  cases hm : maskAt (ch (dv B n)) (md B n) with
  | false =>
    intro e
    have e' : L = r := e
    subst e'
    exact absurd hr (Nat.lt_irrefl _)
  | true => intro e; exact ⟨e, by rw [← e]; exact hm⟩

/-- the zero-test term of weight vector wN with coefficient c on the cube. -/
def NT (B L : Nat) (ch : Nat → List Bool) (wN : Nat → Nat) (c : Int) (y : List Bool) : Int :=
  cond (Nat.beq (linF wN (xx B L ch y) (B * L)) 0) c 0

/-- **a killed zero test ignores coordinate r.** -/
theorem nor_indep (B L : Nat) (hB : 0 < B) (ch : Nat → List Bool) (wN : Nat → Nat) (c : Int) (r : Nat) (hr : r < L)
    (hk : killN B wN r (ch r) = true) : Indep r (NT B L ch wN c) := by
  intro y
  cases hA : allQ (fun u => !(maskAt (ch r) u) || Nat.beq (wN (B * r + u)) 0) B with
  | true =>
    have hsame : linF wN (xx B L ch (flipAt r y)) (B * L) = linF wN (xx B L ch y) (B * L) :=
      linF_congr0 wN _ _ (B * L) (fun n _ => by
        show wN n = 0 ∨ zL L (flipAt r y) (sg B L ch n) = zL L y (sg B L ch n)
        rw [zL_flip L y r hr (sg B L ch n)]
        show wN n = 0 ∨ cond (Nat.beq (sg B L ch n) r) (LibAccGTGlue.getB (flipAt r y) r) (zL L y (sg B L ch n)) =
          zL L y (sg B L ch n)
        cases hb : Nat.beq (sg B L ch n) r with
        | false => exact Or.inr rfl
        | true =>
          refine Or.inl ?_
          obtain ⟨h1, h2⟩ := sg_eq_r B L ch r n hr (Nat.eq_of_beq_eq_true hb)
          have h3 := allQ_spec _ B hA (md B n) (LibMod.md_lt hB n)
          rw [h2] at h3
          have h4 : wN (B * r + md B n) = 0 := Nat.eq_of_beq_eq_true h3
          have e : n = B * r + md B n := by
            have s := LibMod.spec B n
            rw [h1] at s
            exact s
          rw [e]
          exact h4)
    show cond (Nat.beq (linF wN (xx B L ch (flipAt r y)) (B * L)) 0) c 0 =
      cond (Nat.beq (linF wN (xx B L ch y) (B * L)) 0) c 0
    rw [hsame]
  | false =>
    have hB' : anyR (fun u => !(maskAt (ch r) u) && !(Nat.beq (wN (B * r + u)) 0)) B = true := by
      have e : (allQ (fun u => !(maskAt (ch r) u) || Nat.beq (wN (B * r + u)) 0) B ||
        anyR (fun u => !(maskAt (ch r) u) && !(Nat.beq (wN (B * r + u)) 0)) B) = true := hk
      rw [hA] at e
      exact e
    obtain ⟨h1, h2⟩ := firstR_spec _ B hB'
    revert h2
    generalize firstR (fun u => !(maskAt (ch r) u) && !(Nat.beq (wN (B * r + u)) 0)) B = u at h1 ⊢
    intro h2
    cases hm : maskAt (ch r) u with
    | true => rw [hm] at h2; exact Bool.noConfusion h2
    | false =>
      cases hz : Nat.beq (wN (B * r + u)) 0 with
      | true => rw [hm, hz] at h2; exact Bool.noConfusion h2
      | false =>
        have hpos : 0 < wN (B * r + u) := Nat.pos_of_ne_zero (fun e => by rw [e] at hz; exact Bool.noConfusion hz)
        show cond (Nat.beq (linF wN (xx B L ch (flipAt r y)) (B * L)) 0) c 0 =
          cond (Nat.beq (linF wN (xx B L ch y) (B * L)) 0) c 0
        rw [LibAccGTNor.nor_zero B L ch (flipAt r y) wN r u hr h1 hm hpos,
          LibAccGTNor.nor_zero B L ch y wN r u hr h1 hm hpos]

end LibAccGTNorKill

#print axioms LibAccGTNorKill.maskL_ne
#print axioms LibAccGTNorKill.avoid_mask
#print axioms LibAccGTNorKill.anyR_false
#print axioms LibAccGTNorKill.killN_exists
#print axioms LibAccGTNorKill.linF_congr0
#print axioms LibAccGTNorKill.sg_eq_r
#print axioms LibAccGTNorKill.nor_indep
