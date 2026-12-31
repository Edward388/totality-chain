/-
  lib/PsumPowMeanJ.lean — T46 shared library: power-mean inequality between p_j and p_(j(m+1)).

    pw_pw          (x^j)^k = x^(j·k)
    psum_map_pw    p_k(x^j) = p_(j·k)(x)
    psum_powmeanJ  x_i ≥ 0:  p_j^(m+1) ≤ n^m · p_(j(m+1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumPowMean

namespace LibPsumPowMeanJ
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow LibPsumCheb

variable {R : Type} (K : CRing R) (O : ORing K)

theorem pw_pw (x : R) (j : Nat) : ∀ k : Nat, pw K (pw K x j) k = pw K x (j * k)
  | 0 => rfl
  | k + 1 => by
    show K.mul (pw K (pw K x j) k) (pw K x j) = pw K x (j * k + j)
    rw [pw_add_ K x (j * k) j, pw_pw x j k]

theorem psum_map_pw (j k : Nat) : ∀ l : List R, psum K (l.map (fun x => pw K x j)) k = psum K l (j * k)
  | [] => rfl
  | a :: l => by
    show K.add (pw K (pw K a j) k) (psum K (l.map (fun x => pw K x j)) k) = K.add (pw K a (j * k)) (psum K l (j * k))
    rw [pw_pw K a j k, psum_map_pw j k l]

theorem length_map_ {A B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (length_map_ f l)

theorem map_pw_nn (j : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    ∀ y, List.Mem y (l.map (fun x => pw K x j)) → O.le K.zero y
  | [], _, _, h => nomatch h
  | a :: l, hx, y, h => by
    cases h with
    | head => exact pw_nonneg K O a (hx a (List.Mem.head l)) j
    | tail _ hm => exact map_pw_nn j l (fun x hm' => hx x (List.Mem.tail a hm')) y hm

theorem mul_one_ : ∀ j : Nat, j * 1 = j
  | 0 => rfl
  | j + 1 => congrArg Nat.succ (mul_one_ j)

theorem psum_powmeanJ (j m : Nat) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) :
    O.le (pw K (psum K l j) (m + 1)) (K.mul (pw K (castN K l.length) m) (psum K l (j * (m + 1)))) := by
  have h := LibPsumPowMean.psum_powmean K O (l.map (fun x => pw K x j)) (map_pw_nn K O j l hx) m
  rw [psum_map_pw K j 1, psum_map_pw K j (m + 1), length_map_, mul_one_ j] at h
  exact h

end LibPsumPowMeanJ

#print axioms LibPsumPowMeanJ.pw_pw
#print axioms LibPsumPowMeanJ.psum_map_pw
#print axioms LibPsumPowMeanJ.map_pw_nn
#print axioms LibPsumPowMeanJ.psum_powmeanJ

#print axioms LibPsumPowMeanJ.length_map_
#print axioms LibPsumPowMeanJ.mul_one_
