/-
  lib/EsymCG2.lean — T46 shared library: Clebsch-Gordan for Sym^(m+2) tensor Sym^2 at the level of root lists:
  the products have the same elementary symmetric sums as Sym^(m+4) plus det times Sym^(m+2) plus det^2 times Sym^m.
  Proof: compute (Sym^(m+2) tensor std) tensor std in two ways (associativity of the product list), use the Pieri
  permutation three times, and cancel the common block det times Sym^(m+2).
    sq_perm       std tensor std ~ Sym^2 ++ [det]
    prod_single   prodList L [c] = L scaled by c
    two_ways      the two expansions of (Sym^(m+2) tensor std) tensor std
    sym2_cg       e_k(Sym^(m+2) tensor Sym^2) = e_k(Sym^(m+4) ++ det Sym^(m+2) ++ det^2 Sym^m) for all k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymCancel
import lib.EsymPermCG
import lib.SymPerm

namespace LibEsymCG2
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymPieri LibEsymProdAlg LibEsymPermCG LibEsymCancel

section
variable {V : Type} (K : CRing V)

theorem ee_of_perm {l l' : List V} (h : List.Perm l l') : ee K l l' := LibSymPerm.esym_perm K h

theorem prod_single (c : V) : ∀ L : List V, prodList K L [c] = L.map (K.mul c)
  | [] => rfl
  | x :: L => by
    show K.mul x c :: prodList K L [c] = K.mul c x :: L.map (K.mul c)
    rw [prod_single c L, show K.mul x c = K.mul c x from by lib_ring]

variable (al be : V)

/-- Pieri at i = m + 1, with the twisted tail written as a scaled list. -/
theorem pieri_succ (m : Nat) : List.Perm (prodList K (rts K al be (m + 1) 0) [al, be])
    (rts K al be (m + 2) 0 ++ (rts K al be m 0).map (K.mul (K.mul al be))) := by
  have h := pieri_perm K al be (m + 1) 0
  rw [tw_map K al be m 0] at h
  exact h

theorem sq_perm : List.Perm (prodList K [al, be] [al, be]) (rts K al be 2 0 ++ [K.mul al be]) := by
  have h := pieri_succ K al be 0
  rw [LibEsymSym2Std.rts1_val K al be] at h
  have e : (rts K al be 0 0).map (K.mul (K.mul al be)) = [K.mul al be] := by
    show [K.mul (K.mul al be) K.one] = [K.mul al be]
    rw [show K.mul (K.mul al be) K.one = K.mul al be from by lib_ring]
  rw [e] at h
  exact h

/-- First expansion: Pieri, then Pieri on each piece. -/
theorem two_ways (m : Nat) :
    List.Perm (prodList K (prodList K (rts K al be (m + 2) 0) [al, be]) [al, be])
      ((rts K al be (m + 4) 0 ++ (rts K al be (m + 2) 0).map (K.mul (K.mul al be)))
        ++ ((rts K al be (m + 2) 0).map (K.mul (K.mul al be))
          ++ ((rts K al be m 0).map (K.mul (K.mul al be))).map (K.mul (K.mul al be)))) := by
  refine List.Perm.trans (prod_perm_left K [al, be] (pieri_succ K al be (m + 1))) ?_
  rw [prod_app_left K [al, be], prod_map_left K (K.mul al be) [al, be]]
  refine List.Perm.trans (perm_app_right' _ (pieri_succ K al be (m + 2))) ?_
  refine perm_app_left' _ ?_
  rw [← map_app' (K.mul (K.mul al be))]
  exact perm_map' _ (pieri_succ K al be m)

/-- **Sym^(m+2) tensor Sym^2 = Sym^(m+4) + det Sym^(m+2) + det^2 Sym^m on the roots, every coefficient.** -/
theorem sym2_cg (m : Nat) :
    ee K (prodList K (rts K al be (m + 2) 0) (rts K al be 2 0))
      (rts K al be (m + 4) 0 ++ ((rts K al be (m + 2) 0).map (K.mul (K.mul al be))
        ++ ((rts K al be m 0).map (K.mul (K.mul al be))).map (K.mul (K.mul al be)))) := by
  -- second expansion: associativity, then Sym^1 tensor Sym^1 = Sym^2 + det
  have h2 : ee K (prodList K (prodList K (rts K al be (m + 2) 0) [al, be]) [al, be])
      (prodList K (rts K al be (m + 2) 0) (rts K al be 2 0)
        ++ (rts K al be (m + 2) 0).map (K.mul (K.mul al be))) := by
    rw [prod_assoc K [al, be] [al, be]]
    refine ee_trans K (ee_of_perm K (prod_perm_right K (sq_perm K al be) _)) ?_
    refine ee_trans K (prod_app_right K _ _ _) ?_
    rw [prod_single K (K.mul al be)]
    exact ee_refl K _
  have h1 := ee_of_perm K (two_ways K al be m)
  have h3 := ee_trans K (ee_trans K (fun k => (h2 k).symm) h1) (ee_app_left K _ (ee_comm K _ _))
  rw [app_assoc', ← app_assoc' ((rts K al be (m + 2) 0).map (K.mul (K.mul al be))) _ _,
    ← app_assoc' (rts K al be (m + 4) 0)] at h3
  exact ee_cancel_right K _ _ _ h3
end

end LibEsymCG2

#print axioms LibEsymCG2.prod_single
#print axioms LibEsymCG2.pieri_succ
#print axioms LibEsymCG2.sq_perm
#print axioms LibEsymCG2.two_ways
#print axioms LibEsymCG2.sym2_cg

#print axioms LibEsymCG2.ee_of_perm
