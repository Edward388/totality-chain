/-
  lib/EsymAltKNewton.lean — T46 shared library: Newton's identities for the power-sum characters of exterior powers.
    pw_pw          (x^j)^i = x^(j i)
    psum_pow       p_i(L^j) = p_(j i)(L)                 (L^j = entrywise j-th powers)
    esym_pow       e_i(L^j) = p_j(Lambda^i L)
    newton_altk    k · p_j(Lambda^k L) = Σ_(i+i'=k) q_i p_j(Lambda^i' L),  q_(i+1) = (−1)^i p_(j(i+1))(L), q_0 = 0
    newton_altk3   3 p_j(Lambda^3 L) = p_j(L) p_j(Lambda^2 L) − p_(2j)(L) p_j(Lambda^1 L) + p_(3j)(L) p_j(Lambda^0 L)
    duality_pow    Σ_i (−1)^i p_j(Lambda^i L) p_j(Sym^(k−i) L) = [k = 0]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKChar
import lib.EsymAltKQBinEe
import lib.HDual
import lib.EsymAltKMisc

namespace LibEsymAltKNewton
open DetChain LibRing LibNewton LibHDual LibEsymSymPow LibEsymSymPowH LibEsymAltK LibEsymSymDet LibEsymAltKChar

section
variable {V : Type} (K : CRing V)

theorem pw_pw (x : V) (j : Nat) : ∀ i : Nat, LibTlatUpPow.pw K (LibTlatUpPow.pw K x j) i = LibTlatUpPow.pw K x (j * i)
  | 0 => rfl
  | i + 1 => by
    show K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K x j) i) (LibTlatUpPow.pw K x j) = LibTlatUpPow.pw K x (j * i + j)
    rw [pw_pw x j i, pw_add]

theorem psum_pow (L : List V) (j i : Nat) : psum K (L.map (fun x => LibTlatUpPow.pw K x j)) i = pj K L (j * i) := by
  rw [LibEsymAltKQBinEe.psum_tr]
  show tr K ((L.map (fun x => LibTlatUpPow.pw K x j)).map (fun x => LibTlatUpPow.pw K x i)) = tr K (L.map _)
  have h : ∀ M : List V, (M.map (fun x => LibTlatUpPow.pw K x j)).map (fun x => LibTlatUpPow.pw K x i)
      = M.map (fun x => LibTlatUpPow.pw K x (j * i)) := by
    intro M
    induction M with
    | nil => rfl
    | cons y M ih =>
      show LibTlatUpPow.pw K (LibTlatUpPow.pw K y j) i :: _ = LibTlatUpPow.pw K y (j * i) :: _
      rw [ih, pw_pw]
  rw [h]

theorem esym_pow (L : List V) (j i : Nat) : esym K (L.map (fun x => LibTlatUpPow.pw K x j)) i = pj K (altk K L i) j := by
  rw [← tr_altk, LibEsymAltKPow.altk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j)]
  rfl

/-- **Newton's identities for the characters of the exterior powers.** -/
theorem newton_altk (L : List V) (j k : Nat) :
    cv K (qs K (L.map (fun x => LibTlatUpPow.pw K x j))) (fun i => pj K (altk K L i) j) k
      = K.mul (castN K k) (pj K (altk K L k) j) := by
  rw [← esym_pow, ← newton K (L.map (fun x => LibTlatUpPow.pw K x j)) k]
  exact cv_ext K k _ _ _ _ (fun _ => rfl) (fun i => (esym_pow K L j i).symm)

theorem newton_altk3 (L : List V) (j : Nat) :
    K.mul (castN K 3) (pj K (altk K L 3) j)
      = K.add (K.mul (pj K L (j * 1)) (pj K (altk K L 2) j))
          (K.add (K.neg (K.mul (pj K L (j * 2)) (pj K (altk K L 1) j)))
            (K.mul (pj K L (j * 3)) (pj K (altk K L 0) j))) := by
  rw [← newton_altk]
  show K.add (K.mul K.zero _) (K.add (K.mul (K.mul (sg K 0) (psum K _ 1)) _)
    (K.add (K.mul (K.mul (sg K 1) (psum K _ 2)) _) (K.mul (K.mul (sg K 2) (psum K _ 3)) _))) = _
  rw [psum_pow, psum_pow, psum_pow]
  show K.add (K.mul K.zero (pj K (altk K L 3) j)) (K.add (K.mul (K.mul K.one (pj K L (j * 1))) (pj K (altk K L 2) j))
    (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (pj K L (j * 2))) (pj K (altk K L 1) j))
      (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (pj K L (j * 3))) (pj K (altk K L 0) j)))) = _
  lib_ring

/-- **e–h duality on power-sum characters.** -/
theorem duality_pow (L : List V) (j k : Nat) :
    cv K (fun i => K.mul (sg K i) (pj K (altk K L i) j)) (fun i => pj K (symk K L i) j) k = delta0 K k := by
  have h := LibEsymAltKMisc.duality_list K (L.map (fun x => LibTlatUpPow.pw K x j)) k
  rw [← h]
  refine cv_ext K k _ _ _ _ (fun i => ?_) (fun i => ?_)
  · show _ = K.mul (sg K i) (tr K (altk K (L.map _) i))
    rw [LibEsymAltKPow.altk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j)]; rfl
  · show _ = tr K (symk K (L.map _) i)
    rw [LibEsymAltKPow.symk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j)]; rfl
end

end LibEsymAltKNewton

#print axioms LibEsymAltKNewton.pw_pw
#print axioms LibEsymAltKNewton.psum_pow
#print axioms LibEsymAltKNewton.esym_pow
#print axioms LibEsymAltKNewton.newton_altk
#print axioms LibEsymAltKNewton.newton_altk3
#print axioms LibEsymAltKNewton.duality_pow
