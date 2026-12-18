/-
  lib/EsymQuartChar.lean — T46 shared library: power-sum characters of Lambda^4 and Sym^4.
    newton_altk4  4 p_j(Lambda^4) = p_j A3 − p_2j A2 + p_3j A1 − p_4j        (A_i = p_j(Lambda^i L))
    alt4_char     24 p_j(Lambda^4 L) = p^4 − 6 p^2 p2 + 3 p2^2 + 8 p p3 − 6 p4   (p_i = p_(ij)(L))
    newton_symk4  4 p_j(Sym^4) = p_j S3 + p_2j S2 + p_3j S1 + p_4j
    sym4_char     24 p_j(Sym^4 L) = p^4 + 6 p^2 p2 + 3 p2^2 + 8 p p3 + 6 p4
    det4_rel      ln L = 4  ⇒  24 det(L)^j = p^4 − 6 p^2 p2 + 3 p2^2 + 8 p p3 − 6 p4
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymCubeChar
import lib.EsymAdamsSU2

namespace LibEsymQuartChar
open DetChain LibRing LibNewton LibHDual LibEsymSymPow LibEsymAltK LibEsymAltKChar LibHNewton LibEsymCubeChar LibEsymSymDet

section
variable {V : Type} (K : CRing V)

theorem idx4 (j : Nat) : And (j * 1 = j) (And (j * 2 = j + j) (And (j * 3 = j + j + j) (j * 4 = j + j + j + j))) :=
  ⟨by lib_nat, by lib_nat, by lib_nat, by lib_nat⟩

theorem newton_altk4 (L : List V) (j : Nat) :
    K.mul (castN K 4) (pj K (altk K L 4) j)
      = K.add (K.mul (pj K L j) (pj K (altk K L 3) j))
          (K.add (K.neg (K.mul (pj K L (j + j)) (pj K (altk K L 2) j)))
            (K.add (K.mul (pj K L (j + j + j)) (pj K L j)) (K.neg (pj K L (j + j + j + j))))) := by
  rw [← LibEsymAltKNewton.newton_altk]
  show K.add (K.mul K.zero _) (K.add (K.mul (K.mul (sg K 0) (psum K _ 1)) _)
    (K.add (K.mul (K.mul (sg K 1) (psum K _ 2)) _) (K.add (K.mul (K.mul (sg K 2) (psum K _ 3)) _)
      (K.mul (K.mul (sg K 3) (psum K _ 4)) _)))) = _
  rw [LibEsymAltKNewton.psum_pow, LibEsymAltKNewton.psum_pow, LibEsymAltKNewton.psum_pow, LibEsymAltKNewton.psum_pow,
    (idx4 j).1, (idx4 j).2.1, (idx4 j).2.2.1, (idx4 j).2.2.2]
  show K.add (K.mul K.zero (pj K (altk K L 4) j)) (K.add (K.mul (K.mul K.one (pj K L j)) (pj K (altk K L 3) j))
    (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (pj K L (j + j))) (pj K (altk K L 2) j))
      (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (pj K L (j + j + j))) (pj K (altk K L 1) j))
        (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (pj K L (j + j + j + j))) (pj K (altk K L 0) j))))) = _
  rw [pj_altk1, pj_altk0]
  lib_ring

theorem newton_symk4 (L : List V) (j : Nat) :
    K.mul (castN K 4) (pj K (symk K L 4) j)
      = K.add (K.mul (pj K L j) (pj K (symk K L 3) j))
          (K.add (K.mul (pj K L (j + j)) (pj K (symk K L 2) j))
            (K.add (K.mul (pj K L (j + j + j)) (pj K L j)) (pj K L (j + j + j + j)))) := by
  have h := LibEsymSymKNewton.newton_symk K L j 4
  have e : K.mul (castN K 4) (pj K (symk K L 4) j)
      = K.add (K.mul (pp K (L.map (fun x => LibTlatUpPow.pw K x j)) 0) (pj K (symk K L 4) j))
          (K.add (K.mul (pp K (L.map (fun x => LibTlatUpPow.pw K x j)) 1) (pj K (symk K L 3) j))
            (K.add (K.mul (pp K (L.map (fun x => LibTlatUpPow.pw K x j)) 2) (pj K (symk K L 2) j))
              (K.add (K.mul (pp K (L.map (fun x => LibTlatUpPow.pw K x j)) 3) (pj K (symk K L 1) j))
                (K.mul (pp K (L.map (fun x => LibTlatUpPow.pw K x j)) 4) (pj K (symk K L 0) j))))) := h
  rw [pj_symk1, pj_symk0] at e
  rw [e]
  show K.add (K.mul K.zero _) (K.add (K.mul (psum K _ 1) _) (K.add (K.mul (psum K _ 2) _)
    (K.add (K.mul (psum K _ 3) _) (K.mul (psum K _ 4) _)))) = _
  rw [LibEsymAltKNewton.psum_pow, LibEsymAltKNewton.psum_pow, LibEsymAltKNewton.psum_pow, LibEsymAltKNewton.psum_pow,
    (idx4 j).1, (idx4 j).2.1, (idx4 j).2.2.1, (idx4 j).2.2.2]
  lib_ring

theorem key4_alt (p p2 p3 p4 a2 a3 a4 : V)
    (h4 : K.mul (castN K 4) a4 = K.add (K.mul p a3) (K.add (K.neg (K.mul p2 a2)) (K.add (K.mul p3 p) (K.neg p4))))
    (h3 : K.mul (castN K 6) a3 = K.add (K.add (K.mul p (K.mul p p)) (K.neg (K.mul (castN K 3) (K.mul p p2)))) (K.add p3 p3))
    (h2 : K.mul p p = K.add p2 (K.add a2 a2)) :
    K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))))))))))))))))))) a4 = K.add (K.add (K.add (K.add (K.mul (K.mul p p) (K.mul p p)) (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (K.mul (K.mul p p) p2)))) (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul p2 p2))) (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))) (K.mul p p3))) (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) p4)) := by
  have h3' : (K.add (K.add (K.add (K.add (K.add a3 a3) a3) a3) a3) a3) = K.add (K.add (K.mul p (K.mul p p)) (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul p p2)))) (K.add p3 p3) := by
    rw [show (K.add (K.add (K.add (K.add (K.add a3 a3) a3) a3) a3) a3) = K.mul (castN K 6) a3 from by show _ = K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) a3; lib_ring, h3]; rfl
  have h2' : K.add a2 a2 = K.add (K.mul p p) (K.neg p2) := by rw [h2]; lib_ring
  have h4' : (K.add (K.add (K.add a4 a4) a4) a4) = K.add (K.mul p a3) (K.add (K.neg (K.mul p2 a2)) (K.add (K.mul p3 p) (K.neg p4))) := by
    rw [show (K.add (K.add (K.add a4 a4) a4) a4) = K.mul (castN K 4) a4 from by show _ = K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) a4; lib_ring, h4]
  rw [show K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))))))))))))))))))) a4 = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add a4 a4) a4) a4) (K.add (K.add (K.add a4 a4) a4) a4)) (K.add (K.add (K.add a4 a4) a4) a4)) (K.add (K.add (K.add a4 a4) a4) a4)) (K.add (K.add (K.add a4 a4) a4) a4)) (K.add (K.add (K.add a4 a4) a4) a4) from by lib_ring, h4']
  rw [show K.add (K.add (K.add (K.add (K.add (K.add (K.mul p a3) (K.add (K.neg (K.mul p2 a2)) (K.add (K.mul p3 p) (K.neg p4)))) (K.add (K.mul p a3) (K.add (K.neg (K.mul p2 a2)) (K.add (K.mul p3 p) (K.neg p4))))) (K.add (K.mul p a3) (K.add (K.neg (K.mul p2 a2)) (K.add (K.mul p3 p) (K.neg p4))))) (K.add (K.mul p a3) (K.add (K.neg (K.mul p2 a2)) (K.add (K.mul p3 p) (K.neg p4))))) (K.add (K.mul p a3) (K.add (K.neg (K.mul p2 a2)) (K.add (K.mul p3 p) (K.neg p4))))) (K.add (K.mul p a3) (K.add (K.neg (K.mul p2 a2)) (K.add (K.mul p3 p) (K.neg p4))))
      = K.add (K.mul p (K.add (K.add (K.add (K.add (K.add a3 a3) a3) a3) a3) a3)) (K.add (K.neg (K.mul (K.add (K.add p2 p2) p2) (K.add a2 a2))) (K.add (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (K.mul p3 p)) (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) p4)))) from by lib_ring, h3', h2']
  lib_ring

theorem key4_sym (p p2 p3 p4 a2 a3 a4 : V)
    (h4 : K.mul (castN K 4) a4 = K.add (K.mul p a3) (K.add (K.mul p2 a2) (K.add (K.mul p3 p) p4)))
    (h3 : K.mul (castN K 6) a3 = K.add (K.add (K.mul p (K.mul p p)) (K.mul (castN K 3) (K.mul p p2))) (K.add p3 p3))
    (h2 : K.add a2 a2 = K.add (K.mul p p) p2) :
    K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))))))))))))))))))) a4 = K.add (K.add (K.add (K.add (K.mul (K.mul p p) (K.mul p p)) (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (K.mul (K.mul p p) p2))) (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul p2 p2))) (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))) (K.mul p p3))) (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) p4) := by
  have h3' : (K.add (K.add (K.add (K.add (K.add a3 a3) a3) a3) a3) a3) = K.add (K.add (K.mul p (K.mul p p)) (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul p p2))) (K.add p3 p3) := by
    rw [show (K.add (K.add (K.add (K.add (K.add a3 a3) a3) a3) a3) a3) = K.mul (castN K 6) a3 from by show _ = K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) a3; lib_ring, h3]; rfl
  have h2' : K.add a2 a2 = K.add (K.mul p p) p2 := by exact h2
  have h4' : (K.add (K.add (K.add a4 a4) a4) a4) = K.add (K.mul p a3) (K.add (K.mul p2 a2) (K.add (K.mul p3 p) p4)) := by
    rw [show (K.add (K.add (K.add a4 a4) a4) a4) = K.mul (castN K 4) a4 from by show _ = K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) a4; lib_ring, h4]
  rw [show K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))))))))))))))))))) a4 = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add a4 a4) a4) a4) (K.add (K.add (K.add a4 a4) a4) a4)) (K.add (K.add (K.add a4 a4) a4) a4)) (K.add (K.add (K.add a4 a4) a4) a4)) (K.add (K.add (K.add a4 a4) a4) a4)) (K.add (K.add (K.add a4 a4) a4) a4) from by lib_ring, h4']
  rw [show K.add (K.add (K.add (K.add (K.add (K.add (K.mul p a3) (K.add (K.mul p2 a2) (K.add (K.mul p3 p) p4))) (K.add (K.mul p a3) (K.add (K.mul p2 a2) (K.add (K.mul p3 p) p4)))) (K.add (K.mul p a3) (K.add (K.mul p2 a2) (K.add (K.mul p3 p) p4)))) (K.add (K.mul p a3) (K.add (K.mul p2 a2) (K.add (K.mul p3 p) p4)))) (K.add (K.mul p a3) (K.add (K.mul p2 a2) (K.add (K.mul p3 p) p4)))) (K.add (K.mul p a3) (K.add (K.mul p2 a2) (K.add (K.mul p3 p) p4)))
      = K.add (K.mul p (K.add (K.add (K.add (K.add (K.add a3 a3) a3) a3) a3) a3)) (K.add (K.mul (K.add (K.add p2 p2) p2) (K.add a2 a2)) (K.add (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (K.mul p3 p)) (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) p4))) from by lib_ring, h3', h2']
  lib_ring

/-- **The character of Lambda^4.** -/
theorem alt4_char (L : List V) (j : Nat) :
    K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))))))))))))))))))) (pj K (altk K L 4) j)
      = K.add (K.add (K.add (K.add (K.mul (K.mul (pj K L j) (pj K L j)) (K.mul (pj K L j) (pj K L j)))
          (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (K.mul (K.mul (pj K L j) (pj K L j)) (pj K L (j + j))))))
          (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul (pj K L (j + j)) (pj K L (j + j)))))
          (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))) (K.mul (pj K L j) (pj K L (j + j + j)))))
          (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (pj K L (j + j + j + j)))) :=
  key4_alt K _ _ _ _ _ _ _ (newton_altk4 K L j) (alt3_char K L j) (pj_alt2 K L j)

/-- **The character of Sym^4.** -/
theorem sym4_char (L : List V) (j : Nat) :
    K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))))))))))))))))))) (pj K (symk K L 4) j)
      = K.add (K.add (K.add (K.add (K.mul (K.mul (pj K L j) (pj K L j)) (K.mul (pj K L j) (pj K L j)))
          (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (K.mul (K.mul (pj K L j) (pj K L j)) (pj K L (j + j)))))
          (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul (pj K L (j + j)) (pj K L (j + j)))))
          (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))) (K.mul (pj K L j) (pj K L (j + j + j)))))
          (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (pj K L (j + j + j + j))) :=
  key4_sym K _ _ _ _ _ _ _ (newton_symk4 K L j) (sym3_char K L j) (pj_sym2 K L j)

/-- **A relation among the power sums of four variables.** -/
theorem det4_rel (L : List V) (hL : ln L = 4) (j : Nat) :
    K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))))))))))))))))))) (LibTlatUpPow.pw K (LibEsymSymDet.prd K L) j)
      = K.add (K.add (K.add (K.add (K.mul (K.mul (pj K L j) (pj K L j)) (K.mul (pj K L j) (pj K L j)))
          (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (K.mul (K.mul (pj K L j) (pj K L j)) (pj K L (j + j))))))
          (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul (pj K L (j + j)) (pj K L (j + j)))))
          (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))) (K.mul (pj K L j) (pj K L (j + j + j)))))
          (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (pj K L (j + j + j + j)))) := by
  rw [← LibEsymAdamsSU2.pj_top, hL]
  exact alt4_char K L j
end

end LibEsymQuartChar

#print axioms LibEsymQuartChar.idx4
#print axioms LibEsymQuartChar.newton_altk4
#print axioms LibEsymQuartChar.newton_symk4
#print axioms LibEsymQuartChar.key4_alt
#print axioms LibEsymQuartChar.key4_sym
#print axioms LibEsymQuartChar.alt4_char
#print axioms LibEsymQuartChar.sym4_char
#print axioms LibEsymQuartChar.det4_rel
