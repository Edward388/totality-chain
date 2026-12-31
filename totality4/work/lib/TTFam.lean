/-
  lib/TTFam.lean — T46 shared library: the Turán family of elementary symmetric sums with shifted indices.

    eh l j      ê_j(l) = e_{j−2}(l)  (ê_0 = ê_1 = 0), defined by list recursion: ê_{j+1}(c :: l) = ê_{j+1}(l) + c ê_j(l)
    eh_esym     ê_{j+2}(l) = e_j(l)
    TT l p q    ê_p ê_{q+1} − ê_{p+1} ê_q       (= e_{p−2}e_{q−1} − e_{p−1}e_{q−2})
    TT_cons     TT(c :: l)(p+1)(q+1) = TT(p+1)(q+1) + c (TT p (q+1) + TT (p+1) q) + c² TT p q
    TT_left0, TT_right0   TT l 0 q = 0, TT l p 0 = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymRev

namespace LibTTFam
open DetChain LibRing LibNewton LibEsymRev

variable {R : Type} (K : CRing R)

def eh : List R → Nat → R
  | [], 0 => K.zero
  | [], 1 => K.zero
  | [], 2 => K.one
  | [], _ + 3 => K.zero
  | _ :: _, 0 => K.zero
  | c :: l, j + 1 => K.add (eh l (j + 1)) (K.mul c (eh l j))

theorem eh_cons (c : R) (l : List R) (j : Nat) : eh K (c :: l) (j + 1) = K.add (eh K l (j + 1)) (K.mul c (eh K l j)) := rfl

theorem eh_zero : ∀ l : List R, eh K l 0 = K.zero
  | [] => rfl
  | _ :: _ => rfl

theorem eh_one : ∀ l : List R, eh K l 1 = K.zero
  | [] => rfl
  | c :: l => by rw [eh_cons, eh_one l, eh_zero]; lib_ring

theorem eh_esym : ∀ (l : List R) (j : Nat), eh K l (j + 2) = esym K l j
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | c :: l, 0 => by rw [eh_cons, eh_esym l 0, eh_one, esym_zero, esym_zero]; lib_ring
  | c :: l, j + 1 => by
    rw [eh_cons, eh_esym l (j + 1), show j + 1 + 1 = j + 2 from rfl, eh_esym l j]; rfl

def TT (l : List R) (p q : Nat) : R :=
  K.add (K.mul (eh K l p) (eh K l (q + 1))) (K.neg (K.mul (eh K l (p + 1)) (eh K l q)))

theorem TT_left0 (l : List R) (q : Nat) : TT K l 0 q = K.zero := by
  unfold TT; rw [eh_zero, eh_one]; lib_ring

theorem TT_right0 (l : List R) (p : Nat) : TT K l p 0 = K.zero := by
  unfold TT; rw [eh_zero, eh_one]; lib_ring

theorem TT_cons (c : R) (l : List R) (p q : Nat) :
    TT K (c :: l) (p + 1) (q + 1) = K.add (TT K l (p + 1) (q + 1))
      (K.add (K.mul c (K.add (TT K l p (q + 1)) (TT K l (p + 1) q))) (K.mul (K.mul c c) (TT K l p q))) := by
  unfold TT
  simp only [eh_cons]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  lib_ring

end LibTTFam

#print axioms LibTTFam.eh_esym
#print axioms LibTTFam.TT_cons
#print axioms LibTTFam.TT_left0

#print axioms LibTTFam.eh_cons
#print axioms LibTTFam.eh_zero
#print axioms LibTTFam.eh_one
#print axioms LibTTFam.TT_right0
