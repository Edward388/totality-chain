/-
  lib/EsymPieri.lean — T46 shared library: at the level of root lists, Sym^(m+1) tensor std is
  Sym^(m+2) plus Sym^m twisted by the determinant, for every m and every coefficient
  (the general list form of lib/EsymSym2Det and lib/EsymSym2Std).
    ee                 two lists have the same elementary symmetric sums
    ee_app_left        ee is preserved by putting the same list in front
    ee_middle          moving one entry into the middle of a list keeps ee
    pieri_shift        prodList (rts i j) [al, be] ~ rts (i+1) j ++ tw i j
    tw_map             tw (i+1) j = (rts i j) scaled by al be
    sym_std_all        e_k(prodList (rts (m+1) 0) (rts 1 0)) = e_k(rts (m+2) 0 ++ (rts m 0) scaled by al be)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSym2Std
import lib.NewtonRevZ

namespace LibEsymPieri
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibNewtonRevZ

section
variable {V : Type} (K : CRing V)

/-- Same elementary symmetric sums in every degree. -/
def ee (l l' : List V) : Prop := ∀ k, esym K l k = esym K l' k

theorem ee_refl (l : List V) : ee K l l := fun _ => rfl

theorem ee_trans {a b c : List V} (h1 : ee K a b) (h2 : ee K b c) : ee K a c :=
  fun k => (h1 k).trans (h2 k)

theorem ee_cons (x : V) {l l' : List V} (h : ee K l l') : ee K (x :: l) (x :: l') :=
  esym_cong K x l l' h

theorem ee_app_left : ∀ (A : List V) {B B' : List V}, ee K B B' → ee K (A ++ B) (A ++ B')
  | [], _, _, h => h
  | x :: A, _, _, h => ee_cons K x (ee_app_left A h)

theorem ee_middle (a : V) (r : List V) : ∀ l : List V, ee K (a :: (l ++ r)) (l ++ a :: r)
  | [] => ee_refl K _
  | b :: l => ee_trans K (esym_swap K a b (l ++ r)) (ee_cons K b (ee_middle a r l))

variable (al be : V)

/-- The twisted part: entries al^(i-t) be^(j+t) times be, written so that the step is literal. -/
def tw : Nat → Nat → List V
  | 0, _ => []
  | i + 1, j => K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) be :: tw i (j + 1)

theorem pieri_shift : ∀ i j : Nat,
    ee K (prodList K (rts K al be i j) [al, be]) (rts K al be (i + 1) j ++ tw K al be i j)
  | 0, j => by
    show ee K [K.mul (LibTlatUpPow.pw K be j) al, K.mul (LibTlatUpPow.pw K be j) be]
      [K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be j), LibTlatUpPow.pw K be (j + 1)]
    rw [show K.mul (LibTlatUpPow.pw K be j) al = K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be j) from by
      show _ = K.mul (K.mul K.one al) _; lib_ring]
    exact ee_refl K _
  | i + 1, j => by
    show ee K ([K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) al,
        K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) be]
        ++ prodList K (rts K al be i (j + 1)) [al, be])
      (K.mul (LibTlatUpPow.pw K al (i + 2)) (LibTlatUpPow.pw K be j) :: rts K al be (i + 1) (j + 1)
        ++ (K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) be :: tw K al be i (j + 1)))
    rw [show K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) al
        = K.mul (LibTlatUpPow.pw K al (i + 2)) (LibTlatUpPow.pw K be j) from by
      show _ = K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) al) _; lib_ring]
    refine ee_cons K _ ?_
    refine ee_trans K (ee_cons K _ (pieri_shift i (j + 1))) ?_
    exact ee_middle K _ (tw K al be i (j + 1)) (rts K al be (i + 1) (j + 1))

theorem tw_map : ∀ i j : Nat, tw K al be (i + 1) j = (rts K al be i j).map (K.mul (K.mul al be))
  | 0, j => by
    show [K.mul (K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be j)) be]
      = [K.mul (K.mul al be) (LibTlatUpPow.pw K be j)]
    rw [show K.mul (K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be j)) be
        = K.mul (K.mul al be) (LibTlatUpPow.pw K be j) from by
      show K.mul (K.mul (K.mul K.one al) _) be = _; lib_ring]
  | i + 1, j => by
    show K.mul (K.mul (LibTlatUpPow.pw K al (i + 2)) (LibTlatUpPow.pw K be j)) be :: tw K al be (i + 1) (j + 1)
      = K.mul (K.mul al be) (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j))
        :: (rts K al be i (j + 1)).map (K.mul (K.mul al be))
    rw [tw_map i (j + 1), show K.mul (K.mul (LibTlatUpPow.pw K al (i + 2)) (LibTlatUpPow.pw K be j)) be
        = K.mul (K.mul al be) (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) from by
      show K.mul (K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) al) _) be = _; lib_ring]

/-- **Sym^(m+1) tensor std = Sym^(m+2) plus det times Sym^m, coefficient by coefficient.** -/
theorem sym_std_all (m k : Nat) :
    esym K (prodList K (rts K al be (m + 1) 0) (rts K al be 1 0)) k
      = esym K (rts K al be (m + 2) 0 ++ (rts K al be m 0).map (K.mul (K.mul al be))) k := by
  rw [LibEsymSym2Std.rts1_val K al be, ← tw_map K al be m 0]
  exact pieri_shift K al be (m + 1) 0 k

/-- **Sym^0 tensor std = std.** -/
theorem sym0_std (k : Nat) :
    esym K (prodList K (rts K al be 0 0) (rts K al be 1 0)) k = esym K (rts K al be 1 0) k := by
  calc esym K (prodList K (rts K al be 0 0) (rts K al be 1 0)) k
      = esym K (prodList K (rts K al be 0 0) [al, be]) k := by rw [LibEsymSym2Std.rts1_val K al be]
    _ = esym K (rts K al be 1 0 ++ tw K al be 0 0) k := pieri_shift K al be 0 0 k
    _ = esym K (rts K al be 1 0) k := rfl
end

end LibEsymPieri

#print axioms LibEsymPieri.ee_app_left
#print axioms LibEsymPieri.ee_middle
#print axioms LibEsymPieri.pieri_shift
#print axioms LibEsymPieri.tw_map
#print axioms LibEsymPieri.sym_std_all
#print axioms LibEsymPieri.sym0_std

#print axioms LibEsymPieri.ee_refl
#print axioms LibEsymPieri.ee_trans
#print axioms LibEsymPieri.ee_cons
