/-
  lang/PolySumPL — assembly tools for split reflective certificates (companion of lang/PolySum). For PL expressions:
      sumPL f n = f 0 + ... + f (n-1),  evalL (sumPL f n) = dsum (evalL ∘ f) n                    (sumPL, evalL_sumPL)
  For a factor stored as pieces (catN ap n, catN an n) times a multiplier m, with each piece product split over output
  groups j as pv i j, the whole product is the double sum (fam_zero, fam_step: one step per piece). For five such
  families, the group sums G j vanish from a literal check of positive against negative parts (key5), and the five
  products sum to dsum G (comb5), which vanishes when every G j does (z_step).
    nthL, sumPL, evalL_sumPL, lvc, fam_zero, fam_step, dsum_sub, G5, key5, comb5, eval_sum5, z_step
  Lean 4 core plus lang/PolySum; proofs by hand (lib_ring), no axioms.
-/
import lang.PolySum

namespace PolySumPL

open DetChain LibRing PolyRefl1 PolyRefl2 PolyRefl4 PolySum

def nthL {A : Type} (d : A) : List A → Nat → A
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthL d l i

def sumPL (f : Nat → PL) : Nat → PL
  | 0 => PL.lit []
  | n + 1 => PL.add (sumPL f n) (f n)

section
variable {R : Type} (K : CRing R)

theorem evalL_sumPL (env : Nat → R) (f : Nat → PL) : ∀ n,
    evalL K env (sumPL f n) = dsum K (fun i => evalL K env (f i)) n
  | 0 => rfl
  | n + 1 => by
    show K.add (evalL K env (sumPL f n)) (evalL K env (f n)) = K.add (dsum K (fun i => evalL K env (f i)) n) (evalL K env (f n))
    rw [evalL_sumPL env f n]

/-- the signed value of the first k pieces. -/
def lvc (env : Nat → R) (ap an : Nat → List (Nat × List Nat)) (k : Nat) : R :=
  K.add (evalNP K env (catN ap k)) (K.neg (evalNP K env (catN an k)))

theorem fam_zero (env : Nat → R) (ap an : Nat → List (Nat × List Nat)) (m : R) (pv : Nat → Nat → R) (NK : Nat) :
    K.mul (lvc K env ap an 0) m = dsum K (fun j => dsum K (fun i => pv i j) 0) NK := by
  show K.mul (K.add K.zero (K.neg K.zero)) m = dsum K (fun _ => K.zero) NK
  rw [dsum_zero K NK]
  lib_ring

theorem fam_step (env : Nat → R) (ap an : Nat → List (Nat × List Nat)) (m : R) (pv : Nat → Nat → R) (NK k : Nat)
    (h : K.mul (lvc K env ap an k) m = dsum K (fun j => dsum K (fun i => pv i j) k) NK)
    (hk : K.mul (K.add (evalNP K env (ap k)) (K.neg (evalNP K env (an k)))) m = dsum K (fun j => pv k j) NK) :
    K.mul (lvc K env ap an (k + 1)) m = dsum K (fun j => dsum K (fun i => pv i j) (k + 1)) NK := by
  unfold lvc at h
  show K.mul (K.add (evalNP K env (catN ap k ++ ap k)) (K.neg (evalNP K env (catN an k ++ an k)))) m
    = dsum K (fun j => K.add (dsum K (fun i => pv i j) k) (pv k j)) NK
  rw [evalNP_append K env, evalNP_append K env, dsum_add K (fun j => dsum K (fun i => pv i j) k) (fun j => pv k j) NK, ← h, ← hk]
  lib_ring

theorem dsum_sub (a b : Nat → R) (n : Nat) :
    dsum K (fun i => K.add (a i) (K.neg (b i))) n = K.add (dsum K a n) (K.neg (dsum K b n)) := by
  rw [dsum_add K a (fun i => K.neg (b i)) n, dsum_neg K b n]

/-- the group sum over five families. -/
def G5 (p0 p1 p2 p3 p4 : Nat → Nat → R) (n0 n1 n2 n3 n4 j : Nat) : R :=
  K.add (dsum K (fun i => p0 i j) n0) (K.add (dsum K (fun i => p1 i j) n1) (K.add (dsum K (fun i => p2 i j) n2)
    (K.add (dsum K (fun i => p3 i j) n3) (dsum K (fun i => p4 i j) n4))))

theorem key5 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : Nat → R) (n0 n1 n2 n3 n4 : Nat)
    (h : K.add (dsum K a0 n0) (K.add (dsum K a1 n1) (K.add (dsum K a2 n2) (K.add (dsum K a3 n3) (dsum K a4 n4))))
      = K.add (dsum K b0 n0) (K.add (dsum K b1 n1) (K.add (dsum K b2 n2) (K.add (dsum K b3 n3) (dsum K b4 n4))))) :
    K.add (dsum K (fun i => K.add (a0 i) (K.neg (b0 i))) n0) (K.add (dsum K (fun i => K.add (a1 i) (K.neg (b1 i))) n1)
      (K.add (dsum K (fun i => K.add (a2 i) (K.neg (b2 i))) n2) (K.add (dsum K (fun i => K.add (a3 i) (K.neg (b3 i))) n3)
        (dsum K (fun i => K.add (a4 i) (K.neg (b4 i))) n4)))) = K.zero := by
  rw [dsum_sub K a0 b0, dsum_sub K a1 b1, dsum_sub K a2 b2, dsum_sub K a3 b3, dsum_sub K a4 b4]
  have e : K.add (K.add (dsum K a0 n0) (K.neg (dsum K b0 n0))) (K.add (K.add (dsum K a1 n1) (K.neg (dsum K b1 n1)))
      (K.add (K.add (dsum K a2 n2) (K.neg (dsum K b2 n2))) (K.add (K.add (dsum K a3 n3) (K.neg (dsum K b3 n3)))
        (K.add (dsum K a4 n4) (K.neg (dsum K b4 n4))))))
      = K.add (K.add (dsum K a0 n0) (K.add (dsum K a1 n1) (K.add (dsum K a2 n2) (K.add (dsum K a3 n3) (dsum K a4 n4)))))
        (K.neg (K.add (dsum K b0 n0) (K.add (dsum K b1 n1) (K.add (dsum K b2 n2) (K.add (dsum K b3 n3) (dsum K b4 n4)))))) := by
    lib_ring
  rw [e, h]
  lib_ring

theorem comb5 (p0 p1 p2 p3 p4 : Nat → Nat → R) (n0 n1 n2 n3 n4 : Nat) : ∀ NK : Nat,
    K.add (dsum K (fun j => dsum K (fun i => p0 i j) n0) NK) (K.add (dsum K (fun j => dsum K (fun i => p1 i j) n1) NK)
      (K.add (dsum K (fun j => dsum K (fun i => p2 i j) n2) NK) (K.add (dsum K (fun j => dsum K (fun i => p3 i j) n3) NK)
        (dsum K (fun j => dsum K (fun i => p4 i j) n4) NK))))
      = dsum K (fun j => G5 K p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 j) NK
  | 0 => by
    show K.add K.zero (K.add K.zero (K.add K.zero (K.add K.zero K.zero))) = K.zero
    lib_ring
  | NK + 1 => by
    have ih := comb5 p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 NK
    show K.add (K.add (dsum K (fun j => dsum K (fun i => p0 i j) n0) NK) (dsum K (fun i => p0 i NK) n0))
        (K.add (K.add (dsum K (fun j => dsum K (fun i => p1 i j) n1) NK) (dsum K (fun i => p1 i NK) n1))
        (K.add (K.add (dsum K (fun j => dsum K (fun i => p2 i j) n2) NK) (dsum K (fun i => p2 i NK) n2))
        (K.add (K.add (dsum K (fun j => dsum K (fun i => p3 i j) n3) NK) (dsum K (fun i => p3 i NK) n3))
          (K.add (dsum K (fun j => dsum K (fun i => p4 i j) n4) NK) (dsum K (fun i => p4 i NK) n4)))))
      = K.add (dsum K (fun j => G5 K p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 j) NK)
        (K.add (dsum K (fun i => p0 i NK) n0) (K.add (dsum K (fun i => p1 i NK) n1) (K.add (dsum K (fun i => p2 i NK) n2)
          (K.add (dsum K (fun i => p3 i NK) n3) (dsum K (fun i => p4 i NK) n4)))))
    rw [← ih]
    lib_ring

theorem eval_sum5 (env : Nat → R) (f0 f1 f2 f3 f4 : Nat → PL) (n0 n1 n2 n3 n4 : Nat) :
    evalL K env (PL.add (sumPL f0 n0) (PL.add (sumPL f1 n1) (PL.add (sumPL f2 n2) (PL.add (sumPL f3 n3) (sumPL f4 n4)))))
      = K.add (dsum K (fun i => evalL K env (f0 i)) n0) (K.add (dsum K (fun i => evalL K env (f1 i)) n1)
        (K.add (dsum K (fun i => evalL K env (f2 i)) n2) (K.add (dsum K (fun i => evalL K env (f3 i)) n3)
          (dsum K (fun i => evalL K env (f4 i)) n4)))) := by
  show K.add (evalL K env (sumPL f0 n0)) (K.add (evalL K env (sumPL f1 n1)) (K.add (evalL K env (sumPL f2 n2))
    (K.add (evalL K env (sumPL f3 n3)) (evalL K env (sumPL f4 n4))))) = _
  rw [evalL_sumPL K env f0, evalL_sumPL K env f1, evalL_sumPL K env f2, evalL_sumPL K env f3, evalL_sumPL K env f4]

theorem z_step (g : Nat → R) (k : Nat) (h : dsum K g k = K.zero) (hk : g k = K.zero) : dsum K g (k + 1) = K.zero := by
  show K.add (dsum K g k) (g k) = K.zero
  rw [h, hk]
  lib_ring

end

end PolySumPL

#print axioms PolySumPL.nthL
#print axioms PolySumPL.sumPL
#print axioms PolySumPL.evalL_sumPL
#print axioms PolySumPL.lvc
#print axioms PolySumPL.fam_zero
#print axioms PolySumPL.fam_step
#print axioms PolySumPL.dsum_sub
#print axioms PolySumPL.G5
#print axioms PolySumPL.key5
#print axioms PolySumPL.comb5
#print axioms PolySumPL.eval_sum5
#print axioms PolySumPL.z_step
