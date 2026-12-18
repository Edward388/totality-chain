/-
  lib/EsymSymPowH.lean — T46 shared library: the trace of the k-th symmetric power of a root list is the
  complete homogeneous symmetric sum h_k (lib/HDual.hh), so Sym^k traces are inverse to the local factor.
    tr            sum of a list
    tr_app        tr (A ++ B) = tr A + tr B
    tr_map        tr (A scaled by c) = c · tr A
    tr_symk       tr (symk L k) = hh L k
    symk_dual     Σ_i (−1)^i e_i(L) · tr Sym^(k−i)(L) = δ_k0
    tr_symk_std   tr Sym^k[al, be] = tr (rts al be k 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymPow
import lib.HDual

namespace LibEsymSymPowH
open DetChain LibRing LibNewton LibHDual LibEsymSymPow

section
variable {V : Type} (K : CRing V)

def tr : List V → V
  | [] => K.zero
  | x :: L => K.add x (tr L)

theorem tr_app : ∀ A B : List V, tr K (A ++ B) = K.add (tr K A) (tr K B)
  | [], B => by show tr K B = K.add K.zero (tr K B); lib_ring
  | x :: A, B => by
    show K.add x (tr K (A ++ B)) = K.add (K.add x (tr K A)) (tr K B)
    rw [tr_app A B]; lib_ring

theorem tr_map (c : V) : ∀ A : List V, tr K (A.map (K.mul c)) = K.mul c (tr K A)
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | x :: A => by
    show K.add (K.mul c x) (tr K (A.map (K.mul c))) = K.mul c (K.add x (tr K A))
    rw [tr_map c A]; lib_ring

theorem tr_aux (x : V) (g : Nat → List V) (h : Nat → V) (hg : ∀ j, tr K (g j) = h j) :
    ∀ k, tr K (aux K x g k) = hstep K x h k
  | 0 => hg 0
  | k + 1 => by
    show tr K ((aux K x g k).map (K.mul x) ++ g (k + 1)) = K.add (h (k + 1)) (K.mul x (hstep K x h k))
    rw [tr_app, tr_map, tr_aux x g h hg k, hg (k + 1)]; lib_ring

/-- **The trace of Sym^k of a root list is the complete homogeneous sum h_k.** -/
theorem tr_symk : ∀ (L : List V) (k : Nat), tr K (symk K L k) = hh K L k
  | [], 0 => by show K.add K.one K.zero = K.one; lib_ring
  | [], _ + 1 => rfl
  | x :: L, k => tr_aux K x (symk K L) (hh K L) (tr_symk L) k

/-- **Sym^k traces invert the signed elementary sums (the local factor).** -/
theorem symk_dual (L : List V) (k : Nat) :
    cv K (esg K L) (fun j => tr K (symk K L j)) k = delta0 K k := by
  rw [cv_ext K k (esg K L) (esg K L) _ (hh K L) (fun _ => rfl) (fun j => tr_symk K L j)]
  exact duality K L k

theorem tr_symk_std (al be : V) (k : Nat) :
    tr K (symk K [al, be] k) = tr K (LibTlatSymEsym.rts K al be k 0) := by
  rw [symk_std K al be k]
end

end LibEsymSymPowH

#print axioms LibEsymSymPowH.tr_app
#print axioms LibEsymSymPowH.tr_map
#print axioms LibEsymSymPowH.tr_aux
#print axioms LibEsymSymPowH.tr_symk
#print axioms LibEsymSymPowH.symk_dual
#print axioms LibEsymSymPowH.tr_symk_std
