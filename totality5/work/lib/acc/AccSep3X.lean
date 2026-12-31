/-
  lib/acc/AccSep3X.lean — T46 shared library, P vs NP cell 5' (round 1035, wall W60d3).
  AccSep3.sep3 on an input set X = {j < n : P j} with the other inputs fixed to 0 (emb): the separation hypotheses are
  only asked for inputs in X, and X needs p (10 s + 1) elements (sep3X). sel_inj: the enumeration of X is injective.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSep3
namespace LibAccSep3X
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS selF)
open LibAccDep2Sub (sel_mem emb sw_emb)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up outT up_congr)

theorem sel_inj (P : Nat → Bool) (n i i' : Nat) (hi : i < cntS P n) (hi' : i' < cntS P n)
    (e : selF P n i = selF P n i') : i = i' := by
  have a := (sel_mem P n i hi).2.2
  have b := (sel_mem P n i' hi').2.2
  rw [e] at a
  exact a.symm.trans b

/-- **Separation at depth 3 on an input set X (inputs outside X fixed to 0).** -/
theorem sep3X (p : Nat) (hp : LibZp.Prime1 p) (n R r : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool)
    (S1 S2 P : Nat → Bool)
    (hs1 : ∀ t, t < R → S1 t = false → ∀ j j', j < n → j' < n → P j = true → P j' = true →
      Nat.beq (md 6 (ab t j)) 0 = false → Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hs2 : ∀ i, i < r → S2 i = false → ∀ t t', t < R → t' < R → S1 t = false → S1 t' = false →
      Nat.beq (md 6 (w i t)) 0 = false → Nat.beq (md 6 (w i t')) 0 = false →
      ∀ j j', j < n → j' < n → P j = true → P j' = true →
      Nat.beq (md 6 (ab t j)) 0 = false → Nat.beq (md 6 (ab t' j')) 0 = false → j = j')
    (hB : 10 * (cntS S1 R + cntS S2 r + 1) + 1 ≤ p)
    (hn : p * (10 * (cntS S1 R + cntS S2 r + 1) + 1) ≤ cntS P n)
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv n ab hb t x) = Nat.beq (md (p + 1) (sw (fun _ => 1) x n)) 0) :
    False := by
  refine LibAccSep3.sep3 p hp (cntS P n) R r (fun t i => ab t (selF P n i)) hb w h T S1 S2 ?_ ?_ hB hn ?_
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
    have e1 := hc (emb P x)
    have e2 : outT T r [(R, w, h)] (fun t => bv n ab hb t (emb P x)) =
        outT T r [(R, w, h)] (fun t => bv (cntS P n) (fun t i => ab t (selF P n i)) hb t x) := by
      show T (md 6 (gsum (up [(R, w, h)] (fun t => bv n ab hb t (emb P x))) r)) =
        T (md 6 (gsum (up [(R, w, h)] (fun t => bv (cntS P n) (fun t i => ab t (selF P n i)) hb t x)) r))
      rw [gsum_congr _ _ r (fun i _ => up_congr [(R, w, h)] _ _ hv i)]
    rw [← e2, e1, sw_emb P (fun _ => 1) x n]

end LibAccSep3X

#print axioms LibAccSep3X.sel_inj
#print axioms LibAccSep3X.sep3X
