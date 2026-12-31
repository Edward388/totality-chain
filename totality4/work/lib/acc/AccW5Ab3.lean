/-
  lib/acc/AccW5Ab3.lean — T46 shared library, P vs NP cell 5' (round 1543, P2b step 3). first_layer_fail of
  LibAccW5Ab2 moved into the exact-sum layered model of LibAccW5SplitG. first_layer_failG: Nat-valued AccG gates.
  circ_fail: a layered circuit whose first layer reads the 4k dual-rail literals of x with AccG (M'+1) gates and
  whose second layer reads R2 first-layer gates computes OR of k pairwise ANDs at no output gate once
  k >= (4 (M'+1))^R2 + 1. orK is a W5 projection (LibAccW5FmC), so this is a lower bound for W5-STCONN's
  projections, of logarithmic size only.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Ab2
namespace LibAccW5Ab3
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay)
open LibAccW5Split (bI)
open LibAccW5Lit (dr)
open LibAccW5SplitG (layG upG upG_congr AccG)
open LibAccPhpEq (php_eq)
open LibAccW5Ab (orK S orK_true orK_false twice_inj odd_ne_even)
open LibAccW5Ab2 (xG code code_lt code_eq gate_same)

theorem acc_same (M : Nat) (h : Nat → Nat) (hA : AccG M h) (s1 s2 : Nat) (e1 : md M s1 = md M s2)
    (e2 : Nat.beq s1 0 = Nat.beq s2 0) : h s1 = h s2 :=
  match hA with
  | ⟨g, hg⟩ => by rw [hg s1, hg s2, e1, e2]

/-- **first_layer_failG**: first_layer_fail for Nat-valued AccG (M'+1) gates. -/
theorem first_layer_failG (M' s k : Nat) (hk : (4 * (M' + 1)) ^ s + 1 ≤ k) (w h : Nat → Nat → Nat)
    (hA : ∀ r, r < s → AccG (M' + 1) (h r)) (F : (Nat → Nat) → Bool)
    (hF : ∀ a b : Nat → Nat, (∀ r, r < s → a r = b r) → F a = F b) :
    ∃ x : Nat → Bool, F (fun r => h r (S (w r) k x)) ≠ orK x k :=
  match php_eq ((4 * (M' + 1)) ^ s) (code M' w s) (fun t _ => code_lt M' w s t) with
  | ⟨i, j, hij, hj, hc⟩ =>
    have hjk : j < k := Nat.lt_of_le_of_lt hj hk
    have hik : i < k := Nat.lt_trans hij hjk
    have hsame : F (fun r => h r (S (w r) k (xG i i))) = F (fun r => h r (S (w r) k (xG i j))) :=
      hF _ _ (fun r hr =>
        have gs := gate_same M' k (w r) i j (Nat.ne_of_lt hij) hik hjk (code_eq M' w s i j hc r hr)
        acc_same (M' + 1) (h r) (hA r hr) _ _ gs.1 gs.2)
    have oA : orK (xG i i) k = true := orK_true _ i (by
      unfold xG
      rw [LibMod.beq_self (2 * i), LibMod.beq_self (2 * i + 1), LibAccNechED.or_true_r]
      rfl) k hik
    have oB : orK (xG i j) k = false := orK_false _ k (fun m _ => by
      unfold xG
      rw [LibAccSubXor.bne (2 * m) (2 * j + 1) (fun e => odd_ne_even j m e.symm),
        LibAccSubXor.bne (2 * m + 1) (2 * i) (fun e => odd_ne_even m i e)]
      cases e1 : Nat.beq (2 * m) (2 * i) <;> cases e2 : Nat.beq (2 * m + 1) (2 * j + 1)
      · rfl
      · rfl
      · rfl
      · exact absurd ((twice_inj m i (LibMod.beq_true e1)).symm.trans
          (twice_inj m j (Nat.succ.inj (LibMod.beq_true e2)))) (Nat.ne_of_lt hij))
    by
      cases hv : F (fun r => h r (S (w r) k (xG i i)))
      · exact ⟨xG i i, by rw [hv, oA]; exact Bool.noConfusion⟩
      · exact ⟨xG i j, by rw [← hsame, hv, oB]; exact Bool.noConfusion⟩

theorem beq_bI (b : Bool) : Nat.beq (bI b) 1 = b := by cases b <;> rfl

/-- **circ_fail**: no output gate of a layered circuit with AccG (M'+1) first-layer gates on the 4k literals and a
  second layer reading R2 of them computes orK on k pairs once k >= (4 (M'+1))^R2 + 1. -/
theorem circ_fail (M' k R2 : Nat) (hk : (4 * (M' + 1)) ^ R2 + 1 ≤ k) (w h w2 h2 : Nat → Nat → Nat)
    (hA : ∀ i, i < R2 → AccG (M' + 1) (h i)) (L : List Lay) (o : Nat) :
    ∃ x : Nat → Bool, upG ((2 * (2 * k), w, h) :: (R2, w2, h2) :: L) (fun t => bI (dr x t)) o ≠ bI (orK x k) :=
  have hF : ∀ a b : Nat → Nat, (∀ r, r < R2 → a r = b r) →
      Nat.beq (upG L (layG R2 w2 h2 a) o) 1 = Nat.beq (upG L (layG R2 w2 h2 b) o) 1 := fun a b e => by
    rw [upG_congr L (layG R2 w2 h2 a) (layG R2 w2 h2 b) (fun i1 => by
      show h2 i1 (gsum (fun t => w2 i1 t * a t) R2) = h2 i1 (gsum (fun t => w2 i1 t * b t) R2)
      rw [gsum_congr (fun t => w2 i1 t * a t) (fun t => w2 i1 t * b t) R2 (fun t ht => by
        show w2 i1 t * a t = w2 i1 t * b t
        rw [e t ht])]) o]
  match first_layer_failG M' R2 k hk w h hA (fun a => Nat.beq (upG L (layG R2 w2 h2 a) o) 1) hF with
  | ⟨x, hx⟩ => ⟨x, fun he => hx (by
      have e : upG ((2 * (2 * k), w, h) :: (R2, w2, h2) :: L) (fun t => bI (dr x t)) o
          = upG L (layG R2 w2 h2 (fun r => h r (S (w r) k x))) o := rfl
      show Nat.beq (upG L (layG R2 w2 h2 (fun r => h r (S (w r) k x))) o) 1 = orK x k
      rw [← e, he, beq_bI])⟩

end LibAccW5Ab3

#print axioms LibAccW5Ab3.acc_same
#print axioms LibAccW5Ab3.first_layer_failG
#print axioms LibAccW5Ab3.beq_bI
#print axioms LibAccW5Ab3.circ_fail
