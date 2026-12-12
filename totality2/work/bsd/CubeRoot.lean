/-
  bsd/CubeRoot.lean — T39 cycle 68: cubing is a bijection of F_p for p ≡ 5 (mod 6) (piece 1 of a_p = 0 for
  y² = x³ + D).

  Lean 4 core plus ESChain, QRChain (fermat1, pow_add'), bsd/Congruent2pE (mul_pow'), lib/Semi.
  p = h + h + 1, h = 3j + 2 (p = 6j + 5), e = 4j + 3 (3e = 2(p − 1) + 1):
    pow3e       x^{3e} ≡ x                 (Fermat)
    cube_inv    (x³)^e ≡ x
    cube_count  #{x < p : x³ ≡ c} = 1  for every c
-/
import ESChain
import bsd.Congruent2pE
import lib.Semi

namespace CubeRoot
open FTAChain FrobChain QRChain ESChain Congruent2pE

theorem pow3e (j x : Nat) (hp : Pr ((3 * j + 2) + (3 * j + 2) + 1)) :
    rem ((3 * j + 2) + (3 * j + 2) + 1) (x ^ (4 * j + 3) * x ^ (4 * j + 3) * x ^ (4 * j + 3))
      = rem ((3 * j + 2) + (3 * j + 2) + 1) x := by
  let h := 3 * j + 2
  have ex : x ^ (4 * j + 3) * x ^ (4 * j + 3) * x ^ (4 * j + 3) = x ^ (h + h) * x ^ (h + h) * x := by
    rw [← pow_add', ← pow_add']
    have e : 4 * j + 3 + (4 * j + 3) + (4 * j + 3) = (h + h) + (h + h) + 1 := by
      show _ = (3 * j + 2) + (3 * j + 2) + ((3 * j + 2) + (3 * j + 2)) + 1; lib_nat
    rw [e, pow_add', pow_add', Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  show rem (h + h + 1) _ = rem (h + h + 1) x
  rw [ex]
  match Nat.decEq (rem (h + h + 1) x) 0 with
  | isTrue z =>
    rw [z]
    exact rem_zero_of_dv _ _ (dv_mul_left _ _ _ (dv_of_rem_zero _ _ z))
  | isFalse nz =>
    have f := fermat1 h x hp (fun d => nz (rem_zero_of_dv _ _ d))
    have one : rem (h + h + 1) (x ^ (h + h) * x ^ (h + h)) = rem (h + h + 1) 1 := by
      rw [rem_mul_congr2 (h + h) _ 1 _ 1 (f.trans (rem_one _ (hh_pos h hp)).symm)
        (f.trans (rem_one _ (hh_pos h hp)).symm)]
    rw [rem_mul_congr (h + h) _ 1 x one, Nat.one_mul]

theorem cube_inv (j x : Nat) (hp : Pr ((3 * j + 2) + (3 * j + 2) + 1)) :
    rem ((3 * j + 2) + (3 * j + 2) + 1) ((x * x * x) ^ (4 * j + 3)) = rem ((3 * j + 2) + (3 * j + 2) + 1) x := by
  rw [mul_pow', mul_pow']; exact pow3e j x hp

theorem cube_count (j c : Nat) (hp : Pr ((3 * j + 2) + (3 * j + 2) + 1)) :
    sumTo ((3 * j + 2) + (3 * j + 2) + 1)
      (fun x => b2n (Nat.beq (rem ((3 * j + 2) + (3 * j + 2) + 1) (x * x * x)) (rem ((3 * j + 2) + (3 * j + 2) + 1) c)))
      = 1 := by
  let h := 3 * j + 2
  let y0 := rem (h + h + 1) (c ^ (4 * j + 3))
  have hy0 : y0 < h + h + 1 := rem_lt' _ _
  have r0 : rem (h + h + 1) (y0 * y0 * y0) = rem (h + h + 1) c := by
    have k := rem_mul_congr2 (h + h) _ _ _ _
      (rem_mul_congr2 (h + h) _ _ _ _ (rem_idem (h + h) (c ^ (4 * j + 3))) (rem_idem (h + h) (c ^ (4 * j + 3))))
      (rem_idem (h + h) (c ^ (4 * j + 3)))
    exact k.trans (pow3e j c hp)
  show sumTo (h + h + 1) (fun x => b2n (Nat.beq (rem (h + h + 1) (x * x * x)) (rem (h + h + 1) c))) = 1
  rw [sum_ext _ _ (fun x => eqI x y0) (fun x hx => by
    rw [b2n_beq]
    match Nat.decEq (rem (h + h + 1) (x * x * x)) (rem (h + h + 1) c) with
    | isTrue e =>
      have ex : x = y0 := by
        have a1 := cube_inv j x hp
        have a2 := cube_inv j y0 hp
        rw [rem_pow_congr (h + h) _ _ (e.trans r0.symm)] at a1
        have := a1.symm.trans a2
        rw [rem_of_lt _ _ hx, rem_of_lt _ _ hy0] at this
        exact this
      rw [ite_eq_left e, show eqI x y0 = 1 from ite_eq_left ex]
    | isFalse n =>
      rw [ite_eq_right n, show eqI x y0 = 0 from ite_eq_right (fun ex => n (by rw [ex]; exact r0))])]
  exact sum_eqI y0 _ hy0

end CubeRoot

#print axioms CubeRoot.pow3e
#print axioms CubeRoot.cube_inv
#print axioms CubeRoot.cube_count
