/-
  lib/EsymSymPowFE.lean — T46 shared library: symmetric powers preserve pairings, so every Sym^k(Sym^n) has a
  functional equation.
    aux_paired     pointwise pairing of the families passes to aux
    symk_paired    paired c L L'  ⇒  paired (c^k) (Sym^k L) (Sym^k L')
    symk_rts_fe    e_i(Sym^k(Sym^n[b,a])) Π(Sym^k(Sym^n[a,b])) = (((ab)^n)^k)^i e_r(Sym^k(Sym^n[a,b])),
                   i + r = mc (n+1) k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymPowDim
import lib.EsymSym2FE

namespace LibEsymSymPowFE
open DetChain LibRing LibNewton LibEsymDual LibTlatSymEsym LibEsymSymPow LibEsymSymDet LibEsymSymPowDim

section
variable {V : Type} (K : CRing V)

theorem aux_paired (c x x' : V) (hx : K.mul x x' = c) (g g' : Nat → List V)
    (h : ∀ j, paired K (LibTlatUpPow.pw K c j) (g j) (g' j)) :
    ∀ k, paired K (LibTlatUpPow.pw K c k) (aux K x g k) (aux K x' g' k)
  | 0 => h 0
  | k + 1 => by
    show paired K (K.mul (LibTlatUpPow.pw K c k) c)
      ((aux K x g k).map (K.mul x) ++ g (k + 1)) ((aux K x' g' k).map (K.mul x') ++ g' (k + 1))
    have hm := LibEsymProdFE.paired_map K c _ x x' hx _ _ (aux_paired c x x' hx g g' h k)
    rw [show K.mul c (LibTlatUpPow.pw K c k) = K.mul (LibTlatUpPow.pw K c k) c from by lib_ring] at hm
    exact LibEsymProdFE.paired_append K _ _ _ _ _ hm (h (k + 1))

/-- **Symmetric powers preserve pairings: constant c ↦ c^k.** -/
theorem symk_paired (c : V) : ∀ (L L' : List V), paired K c L L' →
    ∀ k, paired K (LibTlatUpPow.pw K c k) (symk K L k) (symk K L' k)
  | [], [], _, 0 => And.intro (by show K.mul K.one K.one = K.one; lib_ring) trivial
  | [], [], _, _ + 1 => trivial
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | x :: L, x' :: L', h, k => aux_paired K c x x' h.1 (symk K L) (symk K L') (symk_paired c L L' h.2) k

variable (a b : V)

/-- **Functional equation of Sym^k(Sym^n), every n and k.** -/
theorem symk_rts_fe (n k i r : Nat) (h : mc (n + 1) k = i + r) :
    K.mul (esym K (symk K (rts K b a n 0) k) i) (LibNewtonLast.pr K (symk K (rts K a b n 0) k))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul a b) n) k) i)
          (esym K (symk K (rts K a b n 0) k) r) := by
  have hp := symk_paired K _ _ _ (LibTlatSymFE.paired_rts K a b n 0) k
  refine esym_dual K _ i r _ _ hp ?_
  rw [← LibEsymSym2FE.ln_eq_len, LibEsymSymPowDim.ln_symk, ln_rts]
  exact h
end

end LibEsymSymPowFE

#print axioms LibEsymSymPowFE.aux_paired
#print axioms LibEsymSymPowFE.symk_paired
#print axioms LibEsymSymPowFE.symk_rts_fe
