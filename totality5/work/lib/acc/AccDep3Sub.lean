import lib.acc.AccDep3Pred
/-
  lib/acc/AccDep3Sub.lean — T46 shared library, P vs NP cell 5' (round 396, wall W60/depth 3: restriction to X).
  Fixing the inputs outside X to 0 (emb X) turns a depth-3 MOD_6 circuit computing MOD_q on n bits into the depth-3
  circuit with bottom forms ab t ∘ selF X n on |X| = cntS X n bits computing MOD_q (sub_circ). Its bad bottom gates
  are those with two nonzero X-positions (BdX); every other gate has at most one nonzero weight on the new
  coordinates (sub_good). So dep3_pred applies on |X| bits (dep3_sub, size_sub).
    bv_emb, sub_circ, sub_good, size_sub, dep3_sub
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Sub
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS selF)
open LibAccDep2Sub (emb sw_emb sel_mem)
open LibAccHashAvg (cX)
open LibAccScaleSum (bad)
open LibAccMixSub (two_bad)
open LibAccDep3Red (mv bv)
open LibAccDep3Wire (Nm)
open LibAccDep3Pred (KbP dep3_pred size_pred)

def abX (X : Nat → Bool) (n : Nat) (ab : Nat → Nat → Nat) : Nat → Nat → Nat := fun t i => ab t (selF X n i)

/-- bottom gates with two nonzero X-positions. -/
def BdX (X : Nat → Bool) (n : Nat) (ab : Nat → Nat → Nat) (t : Nat) : Bool := bad (fun j => !(Nat.beq (md 6 (ab t j)) 0)) X n

theorem bv_emb (X : Nat → Bool) (n : Nat) (ab hb : Nat → Nat → Nat) (t : Nat) (y : Nat → Bool) :
    bv n ab hb t (emb X y) = bv (cntS X n) (abX X n ab) hb t y := by
  show hb t (md 6 (sw (ab t) (emb X y) n)) = hb t (md 6 (sw (fun i => ab t (selF X n i)) y (cntS X n)))
  rw [sw_emb]

theorem sub_circ (Q n R r : Nat) (ab hb wm hm : Nat → Nat → Nat) (T : Nat → Bool) (X : Nat → Bool)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∀ y, T (md 6 (gsum (fun i => mv (cntS X n) R (abX X n ab) hb wm hm i y) r))
      = Nat.beq (md (Q + 1) (sw (fun _ => 1) y (cntS X n))) 0 := by
  intro y
  have e : gsum (fun i => mv n R ab hb wm hm i (emb X y)) r = gsum (fun i => mv (cntS X n) R (abX X n ab) hb wm hm i y) r := by
    apply gsum_congr
    intro i _
    show hm i (md 6 (gsum (fun t => wm i t * bv n ab hb t (emb X y)) R))
      = hm i (md 6 (gsum (fun t => wm i t * bv (cntS X n) (abX X n ab) hb t y) R))
    rw [gsum_congr _ (fun t => wm i t * bv (cntS X n) (abX X n ab) hb t y) R (fun t _ => by rw [bv_emb])]
  rw [← e, hc (emb X y), sw_emb]

theorem sub_good (X : Nat → Bool) (n : Nat) (ab : Nat → Nat → Nat) (t : Nat) (hB : BdX X n ab t = false) :
    ∀ i i', i < cntS X n → i' < cntS X n → Nat.beq (md 6 (abX X n ab t i)) 0 = false →
      Nat.beq (md 6 (abX X n ab t i')) 0 = false → i = i' := by
  intro i i' hi hi' ni ni'
  have s1 := sel_mem X n i hi
  have s2 := sel_mem X n i' hi'
  have e := two_bad (fun j => !(Nat.beq (md 6 (ab t j)) 0)) X n hB (selF X n i) (selF X n i') s1.1 s2.1 s1.2.1 s2.2.1
    (by show (!(Nat.beq (md 6 (ab t (selF X n i))) 0)) = true; rw [show Nat.beq (md 6 (ab t (selF X n i))) 0 = false from ni]; rfl)
    (by show (!(Nat.beq (md 6 (ab t (selF X n i'))) 0)) = true; rw [show Nat.beq (md 6 (ab t (selF X n i'))) 0 = false from ni']; rfl)
  rw [← s1.2.2, ← s2.2.2, e]

theorem size_sub (X : Nat → Bool) (n R : Nat) (ab : Nat → Nat → Nat) (u : Nat) (hu0 : 0 < u) :
    cntS X n ≤ 6 ^ cntS (BdX X n ab) R * (KbP (BdX X n ab) R (abX X n ab) (cntS X n) u * (6 * u) + 6 * u) :=
  size_pred (BdX X n ab) R (abX X n ab) (cntS X n) u hu0

/-- **Depth-3 bound on a restriction.** -/
theorem dep3_sub (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r u : Nat) (ab hb wm hm : Nat → Nat → Nat) (T : Nat → Bool)
    (X : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (J : Nat) (hJ : 8 * (12 + 2 * Q) * 2 ^ J ≤ KbP (BdX X n ab) R (abX X n ab) (cntS X n) u) :
    2 * KbP (BdX X n ab) R (abX X n ab) (cntS X n) u * J
      ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + KbP (BdX X n ab) R (abX X n ab) (cntS X n) u :=
  dep3_pred Q h6 (cntS X n) R r u (abX X n ab) hb wm hm T (BdX X n ab) hu0 hu
    (fun t hB _ => sub_good X n ab t hB) (sub_circ Q n R r ab hb wm hm T X hc) J hJ

end LibAccDep3Sub

#print axioms LibAccDep3Sub.bv_emb
#print axioms LibAccDep3Sub.sub_circ
#print axioms LibAccDep3Sub.sub_good
#print axioms LibAccDep3Sub.size_sub
#print axioms LibAccDep3Sub.dep3_sub
