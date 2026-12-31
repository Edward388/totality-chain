/-
  lib/EsymSymPow.lean — T46 shared library: symmetric powers of a root list (all monomials of degree k in the
  entries, each multiset once), and the check that Sym^n of the standard pair is the Sym^n root list.
    symk L k      symk [] 0 = [1], symk [] (k+1) = [], symk (x :: L) = aux x (symk L): monomials by power of x
    symk_single   symk [b] m = [b^m]
    symk_std      symk [al, be] n = rts al be n 0          (entry by entry)
    symk_one      symk L 1 = L scaled by 1
    symk_two      symk L 2 ~ sym2L L
    symk_map      symk (L scaled by c) k = (symk L k) scaled by c^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymLBridge

namespace LibEsymSymPow
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymProdAlg LibEsymPermCG LibEsymCGAll LibEsymSym2Alt2

section
variable {V : Type} (K : CRing V)

/-- Monomials with first entry x: aux k = x^k·g 0, …, x·g (k−1), g k (in recursive order). -/
def aux (x : V) (g : Nat → List V) : Nat → List V
  | 0 => g 0
  | k + 1 => (aux x g k).map (K.mul x) ++ g (k + 1)

def symk : List V → Nat → List V
  | [], 0 => [K.one]
  | [], _ + 1 => []
  | x :: L, k => aux K x (symk L) k

theorem symk_zero : ∀ L : List V, symk K L 0 = [K.one]
  | [] => rfl
  | _ :: L => symk_zero L

theorem symk_single (b : V) : ∀ m : Nat, symk K [b] m = [LibTlatUpPow.pw K b m]
  | 0 => rfl
  | m + 1 => by
    show (symk K [b] m).map (K.mul b) ++ [] = [K.mul (LibTlatUpPow.pw K b m) b]
    rw [symk_single b m, app_nil']
    show [K.mul b (LibTlatUpPow.pw K b m)] = _
    rw [show K.mul b (LibTlatUpPow.pw K b m) = K.mul (LibTlatUpPow.pw K b m) b from by lib_ring]

variable (al be : V)

/-- **Sym^n of the standard pair is the Sym^n root list.** -/
theorem symk_std : ∀ n : Nat, symk K [al, be] n = rts K al be n 0
  | 0 => rfl
  | n + 1 => by
    show (symk K [al, be] n).map (K.mul al) ++ symk K [be] (n + 1) = _
    rw [symk_std n, symk_single K be (n + 1), LibEsymSymLBridge.rts_snoc K al be n 0]

theorem symk_one : ∀ L : List V, symk K L 1 = L.map (K.mul K.one)
  | [] => rfl
  | x :: L => by
    show (symk K L 0).map (K.mul x) ++ symk K L 1 = K.mul K.one x :: L.map (K.mul K.one)
    rw [symk_zero K L, symk_one L]
    show [K.mul x K.one] ++ L.map (K.mul K.one) = _
    rw [show K.mul x K.one = K.mul K.one x from by lib_ring]
    rfl

theorem symk_two : ∀ L : List V, List.Perm (symk K L 2) (sym2L K L)
  | [] => List.Perm.nil
  | x :: L => by
    show List.Perm (((symk K L 0).map (K.mul x) ++ symk K L 1).map (K.mul x) ++ symk K L 2)
      (K.mul x x :: (L.map (K.mul x) ++ sym2L K L))
    rw [symk_zero K L, symk_one K L]
    show List.Perm (K.mul x (K.mul x K.one) :: ((L.map (K.mul K.one)).map (K.mul x) ++ symk K L 2)) _
    rw [show K.mul x (K.mul x K.one) = K.mul x x from by lib_ring, ← map_mul_mul K,
      map_c K (show K.mul x K.one = x from by lib_ring)]
    exact List.Perm.cons _ (perm_app_left' _ (symk_two L))

theorem aux_map (c x : V) (g g' : Nat → List V)
    (h : ∀ j, g' j = (g j).map (K.mul (LibTlatUpPow.pw K c j))) :
    ∀ k, aux K (K.mul c x) g' k = (aux K x g k).map (K.mul (LibTlatUpPow.pw K c k))
  | 0 => h 0
  | k + 1 => by
    show (aux K (K.mul c x) g' k).map (K.mul (K.mul c x)) ++ g' (k + 1)
      = ((aux K x g k).map (K.mul x) ++ g (k + 1)).map (K.mul (LibTlatUpPow.pw K c (k + 1)))
    rw [aux_map c x g g' h k, h (k + 1), map_app', ← map_mul_mul K, ← map_mul_mul K,
      map_c K (show K.mul (K.mul c x) (LibTlatUpPow.pw K c k) = K.mul (LibTlatUpPow.pw K c (k + 1)) x from by
        show _ = K.mul (K.mul (LibTlatUpPow.pw K c k) c) x; lib_ring)]

theorem symk_map (c : V) : ∀ (L : List V) (k : Nat),
    symk K (L.map (K.mul c)) k = (symk K L k).map (K.mul (LibTlatUpPow.pw K c k))
  | [], 0 => by
    show [K.one] = [K.mul K.one K.one]
    rw [show K.mul K.one K.one = K.one from by lib_ring]
  | [], _ + 1 => rfl
  | x :: L, k => aux_map K c x (symk K L) (symk K (L.map (K.mul c))) (symk_map c L) k
end

end LibEsymSymPow

#print axioms LibEsymSymPow.symk_single
#print axioms LibEsymSymPow.symk_std
#print axioms LibEsymSymPow.symk_one
#print axioms LibEsymSymPow.symk_two
#print axioms LibEsymSymPow.symk_map

#print axioms LibEsymSymPow.symk_zero
#print axioms LibEsymSymPow.aux_map
