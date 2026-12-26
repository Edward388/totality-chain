/-
  lib/acc/AccSep3DX.lean — T46 shared library, P vs NP cell 5' (round 1038, wall W60d3or).
  AccSep3D.sep3D on an input set X = {j < n : P j} with the other inputs fixed to 0 (sep3DX), and OR_n as a target:
  every nonzero input supported on X has OR 1, the zero input OR 0 (or_sepX via anyT_emb, anyT_false).
    sep3DX, anyT_emb, anyT_false, or_sepX
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSep3D
import lib.acc.AccSep3X
namespace LibAccSep3DX
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS selF)
open LibAccDep2Sub (sel_mem emb sw_emb)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up outT up_congr)
open LibAccSep3X (sel_inj)

/-- **sep3D on an input set X (other inputs 0).** -/
theorem sep3DX (n R r : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool) (S1 S2 P : Nat → Bool)
    (f : (Nat → Bool) → Bool)
    (hs1 : ∀ t, t < R → S1 t = false → ∀ j j', j < n → j' < n → P j = true → P j' = true →
      Nat.beq (md 6 (ab t j)) 0 = false → Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hs2 : ∀ i, i < r → S2 i = false → ∀ t t', t < R → t' < R → S1 t = false → S1 t' = false →
      Nat.beq (md 6 (w i t)) 0 = false → Nat.beq (md 6 (w i t')) 0 = false →
      ∀ j j', j < n → j' < n → P j = true → P j' = true →
      Nat.beq (md 6 (ab t j)) 0 = false → Nat.beq (md 6 (ab t' j')) 0 = false → j = j')
    (hn : 10 * (cntS S1 R + cntS S2 r + 1) + 1 ≤ cntS P n)
    (hf : ∀ y, (∃ j, j < cntS P n ∧ y j = true) → f (emb P y) ≠ f (emb P (fun _ => false)))
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv n ab hb t x) = f x) : False := by
  refine LibAccSep3D.sep3D (cntS P n) R r (fun t i => ab t (selF P n i)) hb w h T S1 S2 (fun y => f (emb P y))
    ?_ ?_ hn hf ?_
  · intro t ht e i i' hi hi' a b
    have m := sel_mem P n i hi
    have m' := sel_mem P n i' hi'
    exact sel_inj P n i i' hi hi' (hs1 t ht e _ _ m.1 m'.1 m.2.1 m'.2.1 a b)
  · intro i hi e t t' ht ht' e1 e1' wn wn' j j' hj hj' a b
    have m := sel_mem P n j hj
    have m' := sel_mem P n j' hj'
    exact sel_inj P n j j' hj hj' (hs2 i hi e t t' ht ht' e1 e1' wn wn' _ _ m.1 m'.1 m.2.1 m'.2.1 a b)
  · intro x
    have hv : ∀ t, bv n ab hb t (emb P x) = bv (cntS P n) (fun t i => ab t (selF P n i)) hb t x := fun t => by
      show hb t (md 6 (sw (ab t) (emb P x) n)) = hb t (md 6 (sw (fun i => ab t (selF P n i)) x (cntS P n)))
      rw [sw_emb P (ab t) x n]
    have e2 : outT T r [(R, w, h)] (fun t => bv n ab hb t (emb P x)) =
        outT T r [(R, w, h)] (fun t => bv (cntS P n) (fun t i => ab t (selF P n i)) hb t x) := by
      show T (md 6 (gsum (up [(R, w, h)] (fun t => bv n ab hb t (emb P x))) r)) =
        T (md 6 (gsum (up [(R, w, h)] (fun t => bv (cntS P n) (fun t i => ab t (selF P n i)) hb t x)) r))
      rw [gsum_congr _ _ r (fun i _ => up_congr [(R, w, h)] _ _ hv i)]
    rw [← e2]
    exact hc (emb P x)

theorem anyT_emb (P : Nat → Bool) (y : Nat → Bool) : ∀ n, (∃ j, j < cntS P n ∧ y j = true) →
    LibAccDavCover.anyT (emb P y) n = true
  | 0, ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)
  | n + 1, ⟨j, hj, hy⟩ => by
    show (LibAccDavCover.anyT (emb P y) n || (P n && y (cntS P n))) = true
    cases hP : P n with
    | false =>
      have hj' : j < cntS P n := by
        have e : cntS P (n + 1) = cntS P n + cond (P n) 1 0 := rfl
        rw [e, hP] at hj; exact hj
      rw [anyT_emb P y n ⟨j, hj', hy⟩]; rfl
    | true =>
      have e : cntS P (n + 1) = cntS P n + 1 := by
        show cntS P n + cond (P n) 1 0 = cntS P n + 1
        rw [hP]; rfl
      rw [e] at hj
      match Nat.lt_or_ge j (cntS P n) with
      | .inl l => rw [anyT_emb P y n ⟨j, l, hy⟩]; rfl
      | .inr g =>
        have ej : j = cntS P n := Nat.le_antisymm (Nat.le_of_lt_succ hj) g
        rw [← ej, hy]
        cases LibAccDavCover.anyT (emb P y) n <;> rfl

theorem anyT_false (x : Nat → Bool) (hx : ∀ j, x j = false) : ∀ n, LibAccDavCover.anyT x n = false
  | 0 => rfl
  | n + 1 => by
    show (LibAccDavCover.anyT x n || x n) = false
    rw [anyT_false x hx n, hx n]; rfl

/-- **OR on n inputs is a valid target for sep3DX on every input set.** -/
theorem or_sepX (P : Nat → Bool) (n : Nat) (y : Nat → Bool) (hy : ∃ j, j < cntS P n ∧ y j = true) :
    LibAccDavCover.anyT (emb P y) n ≠ LibAccDavCover.anyT (emb P (fun _ => false)) n := by
  rw [anyT_emb P y n hy, anyT_false (emb P (fun _ => false)) (fun j => by show (P j && false) = false; cases P j <;> rfl) n]
  exact fun q => Bool.noConfusion q

end LibAccSep3DX

#print axioms LibAccSep3DX.sep3DX
#print axioms LibAccSep3DX.anyT_emb
#print axioms LibAccSep3DX.anyT_false
#print axioms LibAccSep3DX.or_sepX
