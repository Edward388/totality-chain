/-
  lib/EsymAltK.lean — T46 shared library: exterior powers of a root list (products over k-element sub-lists).
    altk L k     altk [] 0 = [1], altk [] (k+1) = [], altk (x :: L) 0 = [1],
                 altk (x :: L) (k+1) = x · altk L k ++ altk L (k+1)
    tr_altk      tr Lambda^k L = e_k(L)
    altk_one     Lambda^1 L = L scaled by 1
    altk_two     Lambda^2 L ~ alt2L L
    altk_big     Lambda^(ln L + j + 1) L = []
    altk_top     Lambda^(ln L) L = [det L]
    altk_map     Lambda^k (c · L) = c^k · Lambda^k L
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymPowTr
import lib.EsymSymDet
import lib.EsymSym2Alt2

namespace LibEsymAltK
open DetChain LibRing LibNewton LibEsymProdAlg LibEsymPermCG LibEsymCGAll LibEsymSym2Alt2 LibEsymSymPowH
  LibEsymSymDet

section
variable {V : Type} (K : CRing V)

def altk : List V → Nat → List V
  | [], 0 => [K.one]
  | [], _ + 1 => []
  | _ :: _, 0 => [K.one]
  | x :: L, k + 1 => (altk L k).map (K.mul x) ++ altk L (k + 1)

/-- **The trace of Lambda^k L is e_k(L).** -/
theorem tr_altk : ∀ (L : List V) (k : Nat), tr K (altk K L k) = esym K L k
  | [], 0 => by show K.add K.one K.zero = K.one; lib_ring
  | [], _ + 1 => rfl
  | x :: L, 0 => by show K.add K.one K.zero = K.one; lib_ring
  | x :: L, k + 1 => by
    show tr K ((altk K L k).map (K.mul x) ++ altk K L (k + 1)) = esym K (x :: L) (k + 1)
    rw [tr_app, tr_map, tr_altk L k, tr_altk L (k + 1), esym_cons]
    show _ = K.add (esym K L (k + 1)) (K.mul x (esym K L k))
    lib_ring

theorem altk_zero : ∀ L : List V, altk K L 0 = [K.one]
  | [] => rfl
  | _ :: _ => rfl

theorem altk_one : ∀ L : List V, altk K L 1 = L.map (K.mul K.one)
  | [] => rfl
  | x :: L => by
    show (altk K L 0).map (K.mul x) ++ altk K L 1 = K.mul K.one x :: L.map (K.mul K.one)
    rw [altk_zero, altk_one L]
    show [K.mul x K.one] ++ L.map (K.mul K.one) = _
    rw [show K.mul x K.one = K.mul K.one x from by lib_ring]
    rfl

theorem altk_two : ∀ L : List V, List.Perm (altk K L 2) (alt2L K L)
  | [] => List.Perm.nil
  | x :: L => by
    show List.Perm ((altk K L 1).map (K.mul x) ++ altk K L 2) (L.map (K.mul x) ++ alt2L K L)
    rw [altk_one, ← map_mul_mul K, map_c K (show K.mul x K.one = x from by lib_ring)]
    exact perm_app_left' _ (altk_two L)

theorem altk_big : ∀ (L : List V) (j : Nat), altk K L (ln L + j + 1) = []
  | [], j => by rw [show ln ([] : List V) + j + 1 = j + 1 from by show 0 + j + 1 = j + 1; lib_nat]; rfl
  | x :: L, j => by
    rw [show ln (x :: L) + j + 1 = (ln L + j + 1) + 1 from by show ln L + 1 + j + 1 = _; lib_nat]
    show (altk K L (ln L + j + 1)).map (K.mul x) ++ altk K L (ln L + j + 1 + 1) = []
    rw [altk_big L j, show ln L + j + 1 + 1 = ln L + (j + 1) + 1 from by lib_nat, altk_big L (j + 1)]
    rfl

/-- **The top exterior power is the determinant.** -/
theorem altk_top : ∀ L : List V, altk K L (ln L) = [prd K L]
  | [] => rfl
  | x :: L => by
    show (altk K L (ln L)).map (K.mul x) ++ altk K L (ln L + 1) = [K.mul x (prd K L)]
    rw [altk_top L, show ln L + 1 = ln L + 0 + 1 from rfl, altk_big K L 0]
    rfl

theorem altk_map (c : V) : ∀ (L : List V) (k : Nat),
    altk K (L.map (K.mul c)) k = (altk K L k).map (K.mul (LibTlatUpPow.pw K c k))
  | [], 0 => by show [K.one] = [K.mul K.one K.one]; rw [show K.mul K.one K.one = K.one from by lib_ring]
  | [], _ + 1 => rfl
  | x :: L, 0 => by show [K.one] = [K.mul K.one K.one]; rw [show K.mul K.one K.one = K.one from by lib_ring]
  | x :: L, k + 1 => by
    show (altk K (L.map (K.mul c)) k).map (K.mul (K.mul c x)) ++ altk K (L.map (K.mul c)) (k + 1)
      = ((altk K L k).map (K.mul x) ++ altk K L (k + 1)).map (K.mul (LibTlatUpPow.pw K c (k + 1)))
    rw [altk_map c L k, altk_map c L (k + 1), map_app', ← map_mul_mul K, ← map_mul_mul K,
      map_c K (show K.mul (K.mul c x) (LibTlatUpPow.pw K c k) = K.mul (LibTlatUpPow.pw K c (k + 1)) x from by
        show _ = K.mul (K.mul (LibTlatUpPow.pw K c k) c) x; lib_ring)]
end

end LibEsymAltK

#print axioms LibEsymAltK.tr_altk
#print axioms LibEsymAltK.altk_zero
#print axioms LibEsymAltK.altk_one
#print axioms LibEsymAltK.altk_two
#print axioms LibEsymAltK.altk_big
#print axioms LibEsymAltK.altk_top
#print axioms LibEsymAltK.altk_map
