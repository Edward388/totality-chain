/-
  ym/VTri — T45, G56e-4b5a/4b5f: a square double sum is its upper triangle (e ≤ f) plus its lower triangle (f < e):
      Σ_{e<n} Σ_{f<n} P(e,f) = Σ_{f<n} Σ_{e≤f} P(e,f) + Σ_{e<n} Σ_{f<e} P(e,f).
  Used with gap_double and the pair forms VPair.pair_le / pair_gt.  Lean 4 core only, no axioms.
-/
import ym.QBinom
import ym.N0Close

namespace VTri

open YMChain

variable {R : Type} (K : DetChain.CRing R)

def sq (P : Nat → Nat → R) (n : Nat) : R := QBinom.sumN K (fun e => QBinom.sumN K (fun f => P e f) n) n
def up (P : Nat → Nat → R) (n : Nat) : R := QBinom.sumN K (fun f => QBinom.sumN K (fun e => P e f) (f + 1)) n
def lo (P : Nat → Nat → R) (n : Nat) : R := QBinom.sumN K (fun e => QBinom.sumN K (fun f => P e f) e) n

theorem sq_succ (P : Nat → Nat → R) (n : Nat) :
    sq K P (n + 1) = K.add (K.add (sq K P n) (QBinom.sumN K (fun e => P e n) n))
      (K.add (QBinom.sumN K (fun f => P n f) n) (P n n)) := by
  unfold sq
  show K.add (QBinom.sumN K (fun e => K.add (QBinom.sumN K (fun f => P e f) n) (P e n)) n)
      (K.add (QBinom.sumN K (fun f => P n f) n) (P n n)) = _
  rw [QBinom.sumN_add K (fun e => QBinom.sumN K (fun f => P e f) n) (fun e => P e n) n]

theorem tri (P : Nat → Nat → R) : ∀ n, sq K P n = K.add (up K P n) (lo K P n)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1 => by
    rw [sq_succ, tri P n]
    show _ = K.add (K.add (up K P n) (K.add (QBinom.sumN K (fun e => P e n) n) (P n n)))
      (K.add (lo K P n) (QBinom.sumN K (fun f => P n f) n))
    generalize up K P n = U; generalize lo K P n = L
    generalize QBinom.sumN K (fun e => P e n) n = A; generalize QBinom.sumN K (fun f => P n f) n = B
    lib_ring

end VTri

#print axioms VTri.sq_succ
#print axioms VTri.tri
