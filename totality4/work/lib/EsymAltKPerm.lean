/-
  lib/EsymAltKPerm.lean — T46 shared library: the exterior power Lambda^k of a root list
    altk_perm    L ~ L'  ⇒  Lambda^k L ~ Lambda^k L'   (well defined on multisets of roots)
    paired_c     pairing constants may be rewritten
    altk_paired  paired c L L'  ⇒  paired (c^k) (Lambda^k L) (Lambda^k L')   (functional equation input)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKSum
import lib.EsymProdFE

namespace LibEsymAltKPerm
open DetChain LibRing LibEsymProdAlg LibEsymPermCG LibEsymCGAll LibEsymAltK LibEsymAltKSum LibEsymDual


section
variable {V : Type} (K : CRing V)

/-- **Lambda^k respects permutations of the root list.** -/
theorem altk_perm {L L' : List V} (h : List.Perm L L') : ∀ k : Nat, List.Perm (altk K L k) (altk K L' k) := by
  induction h with
  | nil => intro k; exact perm_refl' _
  | cons x _ ih =>
    intro k
    cases k with
    | zero => exact List.Perm.cons _ List.Perm.nil
    | succ k =>
      exact List.Perm.trans (perm_app_right' _ (perm_map' (K.mul x) (ih k))) (perm_app_left' _ (ih (k + 1)))
  | swap x y l =>
    intro k
    match k with
    | 0 => exact List.Perm.cons _ List.Perm.nil
    | 1 =>
      rw [altk_one, altk_one]
      exact List.Perm.swap _ _ _
    | m + 2 =>
      show List.Perm (((altk K l m).map (K.mul x) ++ altk K l (m + 1)).map (K.mul y)
          ++ ((altk K l (m + 1)).map (K.mul x) ++ altk K l (m + 2)))
        (((altk K l m).map (K.mul y) ++ altk K l (m + 1)).map (K.mul x)
          ++ ((altk K l (m + 1)).map (K.mul y) ++ altk K l (m + 2)))
      rw [map_app', map_app', ← map_mul_mul K, ← map_mul_mul K,
        map_c K (show K.mul y x = K.mul x y from by lib_ring)]
      exact swap_mid _ _ _ _
  | trans _ _ ih1 ih2 => intro k; exact List.Perm.trans (ih1 k) (ih2 k)

theorem paired_c {c c' : V} (e : c = c') {A B : List V} (h : paired K c A B) : paired K c' A B := by
  rw [← e]; exact h

/-- **Lambda^k preserves pairings, with constant c^k.** -/
theorem altk_paired (c : V) : ∀ (L L' : List V) (k : Nat), paired K c L L' →
    paired K (LibTlatUpPow.pw K c k) (altk K L k) (altk K L' k)
  | [], [], 0, _ => And.intro (show K.mul K.one K.one = K.one from by lib_ring) trivial
  | [], [], _ + 1, _ => trivial
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, 0, _ => And.intro (show K.mul K.one K.one = K.one from by lib_ring) trivial
  | x :: L, x' :: L', k + 1, h =>
    LibEsymProdFE.paired_append K _ _ _ _ _
      (paired_c K (show K.mul c (LibTlatUpPow.pw K c k) = LibTlatUpPow.pw K c (k + 1) from by
          show _ = K.mul (LibTlatUpPow.pw K c k) c; lib_ring)
        (LibEsymProdFE.paired_map K c (LibTlatUpPow.pw K c k) x x' h.1 _ _ (altk_paired c L L' k h.2)))
      (altk_paired c L L' (k + 1) h.2)
end

end LibEsymAltKPerm

#print axioms LibEsymAltKPerm.altk_perm
#print axioms LibEsymAltKPerm.paired_c
#print axioms LibEsymAltKPerm.altk_paired
