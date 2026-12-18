/-
  lib/EsymRevAux.lean — T46 shared library: list tools for the reversal of the Sym^m root list, all stated for the
  append-defined reversal lib/EsymRevL.rv and for scaling maps, so that no core List lemma is used.
    rv_append    rv (L ++ M) = rv M ++ rv L
    rv_map       rv (L.map (c ·)) = (rv L).map (c ·)
    map_mul_mul  (L.map (b ·)).map (a ·) = L.map ((a b) ·)
    rts_shift    rts al be i j = (rts al be i 0).map (be^j ·)
    rts_snoc     rts al be (i+1) j = (rts al be i j).map (al ·) ++ [be^{i+1+j}]
  The last one gives the root list a recursion from the back, which is what makes the reversal provable.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymFE

namespace LibEsymRevAux
open DetChain LibRing LibEsymRevL LibTlatSymEsym LibTlatUpPowMix

section
variable {V : Type} (K : CRing V)

theorem rv_append : ∀ (L M : List V), rv (L ++ M) = rv M ++ rv L
  | [], M => by
    show rv M = rv M ++ ([] : List V)
    induction rv M with
    | nil => rfl
    | cons x L ih => show x :: L = x :: (L ++ ([] : List V)); rw [← ih]
  | x :: L, M => by
    show rv (L ++ M) ++ [x] = rv M ++ (rv L ++ [x])
    rw [rv_append L M]
    induction rv M with
    | nil => rfl
    | cons y A ih =>
      show y :: (A ++ rv L) ++ [x] = y :: (A ++ (rv L ++ [x]))
      show y :: ((A ++ rv L) ++ [x]) = y :: (A ++ (rv L ++ [x]))
      rw [ih]

theorem rv_map (c : V) : ∀ L : List V, rv (L.map (K.mul c)) = (rv L).map (K.mul c)
  | [] => rfl
  | x :: L => by
    show rv ((L.map (K.mul c))) ++ [K.mul c x] = (rv L ++ [x]).map (K.mul c)
    rw [rv_map c L]
    induction rv L with
    | nil => rfl
    | cons y A ih =>
      show K.mul c y :: (A.map (K.mul c) ++ [K.mul c x])
        = K.mul c y :: ((A ++ [x]).map (K.mul c))
      rw [ih]

theorem map_mul_mul (a b : V) : ∀ L : List V,
    (L.map (K.mul b)).map (K.mul a) = L.map (K.mul (K.mul a b))
  | [] => rfl
  | x :: L => by
    show K.mul a (K.mul b x) :: (L.map (K.mul b)).map (K.mul a)
      = K.mul (K.mul a b) x :: L.map (K.mul (K.mul a b))
    rw [map_mul_mul a b L, show K.mul a (K.mul b x) = K.mul (K.mul a b) x from by lib_ring]

/-- **The root list is the j = 0 list scaled by be^j.** -/
theorem rts_shift (al be : V) : ∀ (i j : Nat),
    rts K al be i j = (rts K al be i 0).map (K.mul (LibTlatUpPow.pw K be j))
  | 0, j => by
    show [LibTlatUpPow.pw K be j] = [K.mul (LibTlatUpPow.pw K be j) (LibTlatUpPow.pw K be 0)]
    rw [show K.mul (LibTlatUpPow.pw K be j) (LibTlatUpPow.pw K be 0)
      = LibTlatUpPow.pw K be j from by show K.mul (LibTlatUpPow.pw K be j) K.one = _; lib_ring]
  | i + 1, j => by
    show K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j) :: rts K al be i (j + 1)
      = K.mul (LibTlatUpPow.pw K be j)
          (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be 0))
        :: (rts K al be i 1).map (K.mul (LibTlatUpPow.pw K be j))
    rw [rts_shift al be i (j + 1), rts_shift al be i 1,
      map_mul_mul K (LibTlatUpPow.pw K be j) (LibTlatUpPow.pw K be 1) (rts K al be i 0),
      show K.mul (LibTlatUpPow.pw K be j) (LibTlatUpPow.pw K be 1)
        = LibTlatUpPow.pw K be (j + 1) from (pw_add K be j 1).symm,
      show K.mul (LibTlatUpPow.pw K be j)
            (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be 0))
          = K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j) from by
        show K.mul (LibTlatUpPow.pw K be j) (K.mul (LibTlatUpPow.pw K al (i + 1)) K.one) = _
        lib_ring]

/-- **A recursion for the root list from the back.** -/
theorem rts_snoc (al be : V) : ∀ (i j : Nat),
    rts K al be (i + 1) j
      = (rts K al be i j).map (K.mul al) ++ [LibTlatUpPow.pw K be (i + 1 + j)]
  | 0, j => by
    show [K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be j), LibTlatUpPow.pw K be (j + 1)]
      = [K.mul al (LibTlatUpPow.pw K be j), LibTlatUpPow.pw K be (0 + 1 + j)]
    rw [show (0 : Nat) + 1 + j = j + 1 from by lib_nat,
      show K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be j)
        = K.mul al (LibTlatUpPow.pw K be j) from by
          show K.mul (K.mul K.one al) (LibTlatUpPow.pw K be j) = _; lib_ring]
  | i + 1, j => by
    rw [show i + 1 + 1 + j = i + 1 + (j + 1) from by lib_nat]
    show K.mul (LibTlatUpPow.pw K al (i + 2)) (LibTlatUpPow.pw K be j) :: rts K al be (i + 1) (j + 1)
      = K.mul al (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j))
        :: ((rts K al be i (j + 1)).map (K.mul al) ++ [LibTlatUpPow.pw K be (i + 1 + (j + 1))])
    rw [rts_snoc al be i (j + 1),
      show K.mul al (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j))
        = K.mul (LibTlatUpPow.pw K al (i + 2)) (LibTlatUpPow.pw K be j) from by
          show _ = K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) al) (LibTlatUpPow.pw K be j)
          lib_ring,
      show K.mul (LibTlatUpPow.pw K al (i + 2)) (LibTlatUpPow.pw K be j)
        = K.mul (LibTlatUpPow.pw K al (i + 2)) (LibTlatUpPow.pw K be j) from rfl]
end

end LibEsymRevAux

#print axioms LibEsymRevAux.rv_append
#print axioms LibEsymRevAux.rv_map
#print axioms LibEsymRevAux.map_mul_mul
#print axioms LibEsymRevAux.rts_shift
#print axioms LibEsymRevAux.rts_snoc
