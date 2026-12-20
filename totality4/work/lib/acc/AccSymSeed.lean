/-
  lib/acc/AccSymSeed.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, from the folded polynomial to one
  SYM gate): the nested residue reading nest Ms y first reduces y modulo the innermost modulus Q (the last entry of
  Ms), so y may be shifted by multiples of Q. Replacing − (true negative ANDs) by + (Q − 1) · (true negative ANDs)
  turns evalI P at a 0/1 point into a single count of true AND gates over the list symL P (Q − 1), which has
  lenL (posL P) + (Q − 1) · lenL (negL P) ≤ Q · norm P gates.
    lastD, nest_period          nest (M :: Ms) (y + Q t) = nest (M :: Ms) y,  Q = lastD M Ms > 0
    repK, symL, cntA_rep_list   K copies of the negative list after the positive list
    nest_sym                    nest (M :: Ms) (evalI P (0/1 point)) = nest (M :: Ms) (#true ANDs of symL P (Q − 1))
    len_sym                     lenL (symL P K) ≤ (K + 1) · norm P
    emb_bI, out_sym             the seed output of AccFold2 read through one count of AND gates
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPolAnd

namespace LibAccSymSeed
open LibInt LibAccEvalI LibAccBMod LibAccPolAnd LibAccDepthSeed LibAccFoldStep LibAccGateI LibAccWirePol
  LibAccMultilin LibAccLayerC LibAccDepthBd

/-- the innermost modulus of M :: Ms. -/
def lastD (M : Nat) : List Nat → Nat
  | [] => M
  | M' :: Ms => lastD M' Ms

/-- **Shifting by multiples of the innermost modulus does not change the reading.** -/
theorem nest_period : ∀ (M : Nat) (Ms : List Nat), 0 < lastD M Ms → ∀ (y t : Int),
    nest (M :: Ms) (y + Int.ofNat (lastD M Ms) * t) = nest (M :: Ms) y
  | M, [], h, y, t => by
    show bmod M (y + Int.ofNat M * t) = bmod M y
    exact bmod_add_mul h y t
  | M, M' :: Ms, h, y, t => by
    show bmod M (nest (M' :: Ms) (y + Int.ofNat (lastD M' Ms) * t)) = bmod M (nest (M' :: Ms) y)
    rw [nest_period M' Ms h y t]

/-- K copies of a list of AND gates, concatenated. -/
def repK (l : List (List Nat)) : Nat → List (List Nat)
  | 0 => []
  | K + 1 => appL l (repK l K)

theorem cntA_repK (b : Nat → Bool) (l : List (List Nat)) : ∀ K, cntA b (repK l K) = K * cntA b l
  | 0 => (Nat.zero_mul _).symm
  | K + 1 => by
    show cntA b (appL l (repK l K)) = (K + 1) * cntA b l
    rw [cntA_app, cntA_repK b l K]; generalize cntA b l = c; lib_nat

theorem lenL_repK (l : List (List Nat)) : ∀ K, lenL (repK l K) = K * lenL l
  | 0 => (Nat.zero_mul _).symm
  | K + 1 => by
    show lenL (appL l (repK l K)) = (K + 1) * lenL l
    rw [lenL_app, lenL_repK l K]; generalize lenL l = c; lib_nat

/-- the SYM∘AND list: the positive ANDs, then K copies of the negative ANDs. -/
def symL (P : List (Int × List Nat)) (K : Nat) : List (List Nat) := appL (posL P) (repK (negL P) K)

theorem cnt_sym (b : Nat → Bool) (P : List (Int × List Nat)) (K : Nat) :
    cntA b (symL P K) = cntA b (posL P) + K * cntA b (negL P) := by
  unfold symL; rw [cntA_app, cntA_repK]

/-- **One count of true AND gates.** -/
theorem nest_sym (M : Nat) (Ms : List Nat) (hQ : 0 < lastD M Ms) (b : Nat → Bool) (P : List (Int × List Nat)) :
    nest (M :: Ms) (evalI P (fun i => bI (b i))) =
      nest (M :: Ms) (Int.ofNat (cntA b (symL P (lastD M Ms - 1)))) := by
  rw [evalI_and, cnt_sym]
  have hp := nest_period M Ms hQ (Int.ofNat (cntA b (posL P)) - Int.ofNat (cntA b (negL P)))
    (Int.ofNat (cntA b (negL P)))
  rw [← hp]
  have e : Int.ofNat (lastD M Ms) = Int.ofNat (lastD M Ms - 1) + 1 :=
    match Nat.le.dest hQ with
    | ⟨d, hd⟩ => by
      have h1 : lastD M Ms = d + 1 := by rw [← hd]; lib_nat
      rw [h1, sub_cancel d 1]; rfl
  rw [e]
  show nest (M :: Ms) _ = nest (M :: Ms) (Int.ofNat (cntA b (posL P)) + Int.ofNat ((lastD M Ms - 1) * cntA b (negL P)))
  have e2 : Int.ofNat ((lastD M Ms - 1) * cntA b (negL P)) = Int.ofNat (lastD M Ms - 1) * Int.ofNat (cntA b (negL P)) := rfl
  rw [e2]
  generalize Int.ofNat (cntA b (posL P)) = X
  generalize Int.ofNat (cntA b (negL P)) = Y
  generalize Int.ofNat (lastD M Ms - 1) = K
  have e3 : X - Y + (K + 1) * Y = X + K * Y := by lib_int
  rw [e3]

/-- **Size of the SYM∘AND list.** -/
theorem len_sym (P : List (Int × List Nat)) (K : Nat) : lenL (symL P K) ≤ (K + 1) * norm P := by
  unfold symL
  rw [lenL_app, lenL_repK, ← len_and P]
  generalize lenL (posL P) = a; generalize lenL (negL P) = c
  have e : (K + 1) * (a + c) = a + K * c + (K * a + c) := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem bI_bv (b : Bool) : bI b = Int.ofNat (bv b) := by cases b <;> rfl

theorem emb_bI (n : Nat) (x : Nat → Bool) (i : Nat) : emb n x i = bI (nthB (varL n x) i) :=
  (bI_bv _).symm

/-- **The reading of a folded polynomial at an input, as one SYM gate over AND gates.** -/
theorem out_sym (n : Nat) (x : Nat → Bool) (M : Nat) (Ms : List Nat) (hQ : 0 < lastD M Ms)
    (P : List (Int × List Nat)) (f : Bool) :
    xb (hOf (M :: Ms) (evalI P (emb n x))) f =
      xb (readB (nest (M :: Ms) (Int.ofNat (cntA (nthB (varL n x)) (symL P (lastD M Ms - 1)))))) f := by
  unfold hOf
  rw [evalI_congr (emb_bI n x) P, nest_sym M Ms hQ]

end LibAccSymSeed

#print axioms LibAccSymSeed.nest_period
#print axioms LibAccSymSeed.cntA_repK
#print axioms LibAccSymSeed.lenL_repK
#print axioms LibAccSymSeed.cnt_sym
#print axioms LibAccSymSeed.nest_sym
#print axioms LibAccSymSeed.len_sym
#print axioms LibAccSymSeed.bI_bv
#print axioms LibAccSymSeed.emb_bI
#print axioms LibAccSymSeed.out_sym
