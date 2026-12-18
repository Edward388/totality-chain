/-
  lib/EsymCubeChar.lean — T46 shared library: power-sum characters of Lambda^3 and Sym^3.
    pj_altk0, pj_altk1, pj_symk0, pj_symk1   p_j(Lambda^0) = p_j(Sym^0) = 1, p_j(Lambda^1 L) = p_j(Sym^1 L) = p_j(L)
    key_alt3, key_sym3                       generic eliminations of the degree-2 term
    alt3_char   6 p_j(Lambda^3 L) = p_j^3 − 3 p_j p_2j + 2 p_3j
    newton_symk3  3 p_j(Sym^3 L) = p_j p_j(Sym^2 L) + p_2j p_j(L) + p_3j
    sym3_char   6 p_j(Sym^3 L) = p_j^3 + 3 p_j p_2j + 2 p_3j
    cube_diff   6 (p_j(Sym^3 L) − p_j(Lambda^3 L)) = 6 p_j p_2j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAdams3
import lib.EsymPleth22
import lib.EsymSymKNewton

namespace LibEsymCubeChar
open DetChain LibRing LibNewton LibHDual LibEsymSymPow LibEsymAltK LibEsymAltKChar LibHNewton

section
variable {V : Type} (K : CRing V)

theorem pj_one_map (L : List V) (j : Nat) : pj K (L.map (K.mul K.one)) j = pj K L j := by
  rw [LibEsymAdams3.pj_scale, LibEsymAltKPow.pw_one]; lib_ring

theorem pj_altk0 (L : List V) (j : Nat) : pj K (altk K L 0) j = K.one := by
  rw [altk_zero]; show K.add (LibTlatUpPow.pw K K.one j) K.zero = K.one; rw [LibEsymAltKPow.pw_one]; lib_ring

theorem pj_altk1 (L : List V) (j : Nat) : pj K (altk K L 1) j = pj K L j := by
  rw [altk_one, pj_one_map]

theorem pj_symk0 (L : List V) (j : Nat) : pj K (symk K L 0) j = K.one := by
  rw [symk_zero]
  show K.add (LibTlatUpPow.pw K K.one j) K.zero = K.one; rw [LibEsymAltKPow.pw_one]; lib_ring

theorem pj_symk1 (L : List V) (j : Nat) : pj K (symk K L 1) j = pj K L j := by
  rw [symk_one, pj_one_map]

theorem key_alt3 (p p2 p3 a2 a3 : V)
    (h3 : K.mul (castN K 3) a3 = K.add (K.mul p a2) (K.add (K.neg (K.mul p2 p)) (K.mul p3 K.one)))
    (h2 : K.mul p p = K.add p2 (K.add a2 a2)) :
    K.mul (castN K 6) a3 = K.add (K.add (K.mul p (K.mul p p)) (K.neg (K.mul (castN K 3) (K.mul p p2)))) (K.add p3 p3) := by
  have h2' : K.add a2 a2 = K.add (K.mul p p) (K.neg p2) := by rw [h2]; lib_ring
  rw [show K.mul (castN K 6) a3 = K.add (K.mul (castN K 3) a3) (K.mul (castN K 3) a3) from by
    show K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) a3
      = K.add (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) a3) (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) a3)
    lib_ring, h3]
  rw [show K.add (K.add (K.mul p a2) (K.add (K.neg (K.mul p2 p)) (K.mul p3 K.one)))
      (K.add (K.mul p a2) (K.add (K.neg (K.mul p2 p)) (K.mul p3 K.one)))
      = K.add (K.mul p (K.add a2 a2)) (K.add (K.neg (K.add (K.mul p2 p) (K.mul p2 p))) (K.add p3 p3)) from by lib_ring, h2']
  show _ = K.add (K.add (K.mul p (K.mul p p)) (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul p p2)))) (K.add p3 p3)
  lib_ring

theorem key_sym3 (p p2 p3 s2 s3 : V)
    (h3 : K.mul (castN K 3) s3 = K.add (K.mul p s2) (K.add (K.mul p2 p) (K.mul p3 K.one)))
    (h2 : K.add s2 s2 = K.add (K.mul p p) p2) :
    K.mul (castN K 6) s3 = K.add (K.add (K.mul p (K.mul p p)) (K.mul (castN K 3) (K.mul p p2))) (K.add p3 p3) := by
  rw [show K.mul (castN K 6) s3 = K.add (K.mul (castN K 3) s3) (K.mul (castN K 3) s3) from by
    show K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) s3
      = K.add (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) s3) (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) s3)
    lib_ring, h3]
  rw [show K.add (K.add (K.mul p s2) (K.add (K.mul p2 p) (K.mul p3 K.one)))
      (K.add (K.mul p s2) (K.add (K.mul p2 p) (K.mul p3 K.one)))
      = K.add (K.mul p (K.add s2 s2)) (K.add (K.add (K.mul p2 p) (K.mul p2 p)) (K.add p3 p3)) from by lib_ring, h2]
  show _ = K.add (K.add (K.mul p (K.mul p p)) (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul p p2))) (K.add p3 p3)
  lib_ring

theorem idx (j : Nat) : And (j * 1 = j) (And (j * 2 = j + j) (j * 3 = j + j + j)) :=
  ⟨by lib_nat, by lib_nat, by lib_nat⟩

/-- **The character of Lambda^3.** -/
theorem alt3_char (L : List V) (j : Nat) :
    K.mul (castN K 6) (pj K (altk K L 3) j)
      = K.add (K.add (K.mul (pj K L j) (K.mul (pj K L j) (pj K L j)))
          (K.neg (K.mul (castN K 3) (K.mul (pj K L j) (pj K L (j + j)))))) (K.add (pj K L (j + j + j)) (pj K L (j + j + j))) := by
  have h3 := LibEsymAltKNewton.newton_altk3 K L j
  rw [(idx j).1, (idx j).2.1, (idx j).2.2, pj_altk1, pj_altk0] at h3
  exact key_alt3 K _ _ _ _ _ h3 (pj_alt2 K L j)

theorem newton_symk3 (L : List V) (j : Nat) :
    K.mul (castN K 3) (pj K (symk K L 3) j)
      = K.add (K.mul (pj K L j) (pj K (symk K L 2) j)) (K.add (K.mul (pj K L (j + j)) (pj K L j)) (K.mul (pj K L (j + j + j)) K.one)) := by
  have h := LibEsymSymKNewton.newton_symk K L j 3
  have e : K.mul (castN K 3) (pj K (symk K L 3) j)
      = K.add (K.mul (pp K (L.map (fun x => LibTlatUpPow.pw K x j)) 0) (pj K (symk K L 3) j))
          (K.add (K.mul (pp K (L.map (fun x => LibTlatUpPow.pw K x j)) 1) (pj K (symk K L 2) j))
            (K.add (K.mul (pp K (L.map (fun x => LibTlatUpPow.pw K x j)) 2) (pj K (symk K L 1) j))
              (K.mul (pp K (L.map (fun x => LibTlatUpPow.pw K x j)) 3) (pj K (symk K L 0) j)))) := h
  rw [pj_symk1, pj_symk0] at e
  rw [e]
  show K.add (K.mul K.zero _) (K.add (K.mul (psum K _ 1) _) (K.add (K.mul (psum K _ 2) _) (K.mul (psum K _ 3) _))) = _
  rw [LibEsymAltKNewton.psum_pow, LibEsymAltKNewton.psum_pow, LibEsymAltKNewton.psum_pow, (idx j).1, (idx j).2.1, (idx j).2.2]
  lib_ring

/-- **The character of Sym^3.** -/
theorem sym3_char (L : List V) (j : Nat) :
    K.mul (castN K 6) (pj K (symk K L 3) j)
      = K.add (K.add (K.mul (pj K L j) (K.mul (pj K L j) (pj K L j)))
          (K.mul (castN K 3) (K.mul (pj K L j) (pj K L (j + j))))) (K.add (pj K L (j + j + j)) (pj K L (j + j + j))) :=
  key_sym3 K _ _ _ _ _ (newton_symk3 K L j) (pj_sym2 K L j)

theorem cube_diff (L : List V) (j : Nat) :
    K.mul (castN K 6) (pj K (symk K L 3) j)
      = K.add (K.mul (castN K 6) (pj K (altk K L 3) j)) (K.mul (castN K 6) (K.mul (pj K L j) (pj K L (j + j)))) := by
  rw [sym3_char, alt3_char]
  show _ = K.add _ (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) _)
  show K.add (K.add _ (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) _)) _
    = K.add (K.add (K.add _ (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) _))) _) _
  lib_ring
end

end LibEsymCubeChar

#print axioms LibEsymCubeChar.pj_one_map
#print axioms LibEsymCubeChar.pj_altk0
#print axioms LibEsymCubeChar.pj_altk1
#print axioms LibEsymCubeChar.pj_symk0
#print axioms LibEsymCubeChar.pj_symk1
#print axioms LibEsymCubeChar.key_alt3
#print axioms LibEsymCubeChar.key_sym3
#print axioms LibEsymCubeChar.idx
#print axioms LibEsymCubeChar.alt3_char
#print axioms LibEsymCubeChar.newton_symk3
#print axioms LibEsymCubeChar.sym3_char
#print axioms LibEsymCubeChar.cube_diff
